/- Per-command heartbeat meter running Lean's frontend one command at a time.
   Must be executed inside `inbox --isolated` when metering candidate files. -/
import Lean
import Verifier.Common

namespace Verifier.PerDecl
open Lean Elab Verifier

private def userName (n : Name) : String :=
  ((privateToUserName? n).getD n).toString

private def parseOptionValue (v : String) : DataValue :=
  if v == "true" then .ofBool true
  else if v == "false" then .ofBool false
  else match v.toNat? with
    | some n => .ofNat n
    | none => .ofString v

private partial def loop
    (seen : IO.Ref NameSet)
    (rows : IO.Ref (Array Json))
    (allErrors : IO.Ref (Array String))
    (index : Nat) :
    Frontend.FrontendM Unit := do
  let before ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let done ← Frontend.processCommand
  let after ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  let st ← get
  if st.commandState.scopes.any (fun sc => sc.opts.getBool `Elab.async true) then
    allErrors.modify (·.push "forbidden option override: Elab.async enabled during per-decl measurement")
    modify fun s =>
      { s with
        commandState :=
          { s.commandState with
            scopes := s.commandState.scopes.map (fun sc =>
              { sc with opts := sc.opts.setBool `Elab.async false }) } }
  -- Lean 4.28+ resets `commandState.messages` on each command; accumulate errors here.
  for m in st.commandState.messages.toList do
    if m.severity == .error then
      let msg ← m.toString
      allErrors.modify (·.push msg)
  let cmd := st.commands.back!
  let env := st.commandState.env
  let old ← seen.get
  let (fresh, now) :=
    env.constants.map₂.foldl (init := (#[], old)) fun (acc, s) n _ =>
      if s.contains n then (acc, s) else (acc.push n, s.insert n)
  if !fresh.isEmpty then
    seen.set now
  let mut declared : Array String := #[]
  for n in fresh do
    if !((privateToUserName? n).getD n).isInternalDetail &&
        (declRangeExt.find? (level := .server) env n).isSome then
      declared := declared.push (userName n)
  let ictx ← Frontend.getInputContext
  let line := (cmd.getPos?.map fun p => (ictx.fileMap.toPosition p).line).getD 0
  rows.modify fun r => r.push <| Json.mkObj [
    ("index", toJson index), ("kind", toJson cmd.getKind.toString), ("line", toJson line),
    ("heartbeats_raw", toJson (after - before)), ("nanoseconds", toJson (t1 - t0)),
    ("declarations", toJson (declared.qsort (· < ·))), ("new_constants", toJson fresh.size)]
  unless done do loop seen rows allErrors (index + 1)

unsafe def run (args : List String) : IO UInt32 := do
  let file :: modName :: out :: optionArgs := args
    | throw <| IO.userError "usage: lean-eval-verifier per-decl SOURCE MODULE OUTPUT [key=value ...]"
  initSearchPath (← findSysroot)
  appendEnvSearchPaths
  enableInitializersExecution
  let input ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext input file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- Disable async proof elaboration so Lean 4.35+ meters proof heartbeats and reports
  -- proof errors synchronously within each command's `after - before` window.
  let mut raw : Options := ({} : Options).setBool `Elab.async false
  for item in optionArgs do
    match item.splitOn "=" with
    | [k, v] =>
      if k != "Elab.async" then
        raw := raw.insert k.toName (parseOptionValue v)
    | _ => throw <| IO.userError s!"bad option {item}"
  let (env, messages) ← processHeader header raw messages inputCtx (mainModule := modName.toName)
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    return 1
  let opts := (← Language.Lean.reparseOptions raw).setBool `Elab.async false
  let seen ← IO.mkRef ({} : NameSet)
  let rows ← IO.mkRef (#[] : Array Json)
  let allErrors ← IO.mkRef (#[] : Array String)
  let state : Frontend.State :=
    { commandState := Command.mkState env messages opts, parserState, cmdPos := parserState.pos }
  let start ← IO.getNumHeartbeats
  let (_, _) ← ((loop seen rows allErrors 0).run { inputCtx }).run state
  let stop ← IO.getNumHeartbeats
  let errors ← allErrors.get
  IO.FS.writeFile out <| toString <| Json.mkObj [
    ("schema", toJson (1 : Nat)), ("module", toJson modName),
    ("total_heartbeats_raw", toJson (stop - start)),
    ("errors", toJson errors), ("commands", .arr (← rows.get))]
  return if errors.isEmpty then 0 else 1

end Verifier.PerDecl
