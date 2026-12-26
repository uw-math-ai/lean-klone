/- Core-only kernel environment exporter, axiom auditor, and kernel replayer. -/
import Lean
import Verifier.Common

namespace Verifier.Inspect
open Lean Verifier

private partial def levelJson : Level → J
  | .zero => arr [str "zero"]
  | .succ l => arr [str "succ", levelJson l]
  | .max a b => arr [str "max", levelJson a, levelJson b]
  | .imax a b => arr [str "imax", levelJson a, levelJson b]
  | .param n => arr [str "param", str n.toString]
  | .mvar _ => arr [str "invalid-level-mvar"]

private structure ExportState where
  seen : Std.HashMap Expr Nat := {}
  nodes : Array J := #[]

private abbrev ExportM := StateM ExportState

private partial def exprJson (e : Expr) : ExportM Nat := do
  if let .mdata _ e := e then return ← exprJson e
  if let some i := (← get).seen[e]? then return i
  let node ← match e with
    | .bvar i => pure <| arr [str "bvar", num i]
    | .fvar n => pure <| arr [str "invalid-fvar", str n.name.toString]
    | .mvar n => pure <| arr [str "invalid-mvar", str n.name.toString]
    | .sort l => pure <| arr [str "sort", levelJson l]
    | .const n ls => pure <| arr [str "const", str n.toString, toJson (ls.map levelJson)]
    | .app f a => do let f ← exprJson f; let a ← exprJson a; pure <| arr [str "app", num f, num a]
    | .lam _ t b bi => do
      let t ← exprJson t; let b ← exprJson b
      pure <| arr [str "lam", str (repr bi).pretty, num t, num b]
    | .forallE _ t b bi => do
      let t ← exprJson t; let b ← exprJson b
      pure <| arr [str "forall", str (repr bi).pretty, num t, num b]
    | .letE _ t v b nondep => do
      let t ← exprJson t; let v ← exprJson v; let b ← exprJson b
      pure <| arr [str "let", num t, num v, num b, toJson nondep]
    | .lit (.natVal n) => pure <| arr [str "nat", str (toString n)]
    | .lit (.strVal s) => pure <| arr [str "string", str s]
    | .proj n i e => do let e ← exprJson e; pure <| arr [str "proj", str n.toString, num i, num e]
    | .mdata _ _ => unreachable!
  let i := (← get).nodes.size
  modify fun s => { seen := s.seen.insert e i, nodes := s.nodes.push node }
  return i

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def declarationOrigin (env : Environment) (n : Name) : CoreM J := do
  let userName := privateToUserName n
  let ranges ← findDeclarationRanges? n
  let equation := (← Lean.Meta.isEqnThm? n).isSome
  let generated := userName.isInternalDetail || userName.isInternal ||
    isAuxRecursor env n || isNoConfusion env n || (← isRec n) ||
    Lean.Meta.isMatcherCore env n || equation || isReservedName env n
  let projections := (getStructureInfo? env n).map (fun info => info.fieldInfo.map (·.projFn.toString)) |>.getD #[]
  let rangeJson := match ranges with
    | some r => Json.mkObj [
        ("start_line", num r.range.pos.line),
        ("end_line", num r.range.endPos.line)
      ]
    | none => Json.null
  return Json.mkObj [
    ("meta", toJson (isMarkedMeta env n)),
    ("structure_projections", toJson projections),
    ("has_declaration_ranges", toJson ranges.isSome),
    ("range", rangeJson),
    ("generated", toJson generated),
    ("user_written", toJson (ranges.isSome && !generated))
  ]

private def declarationOrigins (env : Environment) (owned : List (Name × ConstantInfo)) : IO (Std.HashMap Name J) := do
  let action : CoreM (Std.HashMap Name J) := do
    let mut result := {}
    for (n, _) in owned do result := result.insert n (← declarationOrigin env n)
    return result
  let (result, _) ← action.toIO { fileName := "<trusted-inspector>", fileMap := default } { env := env }
  return result

private unsafe def exportedPartsForModules (mods : List String) : IO (Std.HashMap String Bool) := do
  let mut out : Std.HashMap String Bool := {}
  for m in mods do
    let olean ← findOLean m.toName
    let parts ← readModuleDataParts #[olean]
    if let some (md, _) := parts[0]? then
      for ci in md.constants do
        let isDef := match ci with
          | .defnInfo _ => true
          | _ => false
        out := out.insert ci.name.toString isDef
  return out

private def declarationJson (env : Environment) (exportedDefs : Std.HashMap String Bool) (origins : Std.HashMap Name J) (ci : ConstantInfo) : ExportM J := do
  let t ← exprJson ci.type
  let v ← match ci with
    | .thmInfo _ => pure Json.null
    | _ => match allValue? ci with
      | some e => do pure <| num (← exprJson e)
      | none => pure Json.null
  let extra ← match ci with
    | .inductInfo x => pure <| Json.mkObj [
        ("constructors", toJson (x.ctors.map Name.toString)),
        ("numParams", num x.numParams), ("numIndices", num x.numIndices)]
    | .recInfo x => do
      let rules ← x.rules.toArray.mapM fun r => do
        return Json.mkObj [("ctor", str r.ctor.toString), ("nfields", num r.nfields), ("rhs", num (← exprJson r.rhs))]
      pure <| Json.mkObj [("rules", .arr rules)]
    | _ => pure Json.null
  let implementedBy := match Lean.Compiler.getImplementedBy? env ci.name with
    | some target => toJson target.toString
    | none => Json.null
  let expEntry? := exportedDefs[ci.name.toString]?
  let exported := expEntry?.isSome
  let exposed := expEntry?.getD false
  return Json.mkObj [
    ("name", str ci.name.toString), ("module", str (ownedModule env ci.name)),
    ("kind", str (kind ci)), ("levels", toJson (ci.levelParams.map Name.toString)),
    ("type", num t), ("value", v), ("unsafe", toJson ci.isUnsafe),
    ("partial", toJson ci.isPartial),
    ("noncomputable", toJson (Lean.isNoncomputable env ci.name)),
    ("implemented_by", implementedBy),
    ("exported", toJson exported),
    ("exposed", toJson exposed),
    ("extra", extra),
    ("origin", origins[ci.name]!)
  ]

private def renameProofExpr (names : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names[n]?).map fun nn => .const nn us
    | _ => none

private def renameProofInfo (names : Std.HashMap Name Name) (ci : ConstantInfo) : ConstantInfo :=
  let f := renameProofExpr names
  match ci with
  | .axiomInfo v => .axiomInfo { v with type := f v.type }
  | .defnInfo v => .defnInfo { v with type := f v.type, value := f v.value }
  | .thmInfo v => .thmInfo { v with name := names[v.name]?.getD v.name, type := f v.type, value := f v.value }
  | .opaqueInfo v => .opaqueInfo { v with type := f v.type, value := f v.value }
  | .inductInfo v => .inductInfo { v with type := f v.type }
  | .ctorInfo v => .ctorInfo { v with type := f v.type }
  | .recInfo v => .recInfo { v with type := f v.type, rules := v.rules.map fun r => { r with rhs := f r.rhs } }
  | .quotInfo v => .quotInfo { v with type := f v.type }

private def originalReplayConstants (base : Environment) (owned : List (Name × ConstantInfo)) : IO (Std.HashMap Name ConstantInfo × Array Json) := do
  let mut names : Std.HashMap Name Name := {}
  let mut notes := #[]
  for (n, ci) in owned do
    if let some prior := base.find? n then
      match ci, prior with
      | .thmInfo a, .thmInfo b =>
        if a.type != b.type || a.levelParams != b.levelParams then
          throw <| IO.userError s!"Original theorem collision has a different type: {n}"
        let fresh := `_eval_original_replay ++ n
        if base.contains fresh || owned.any (fun p => p.1 == fresh) then
          throw <| IO.userError "Original replay name is not fresh"
        names := names.insert n fresh
        notes := notes.push <| Json.mkObj [("name", str n.toString), ("fresh", str fresh.toString)]
      | _, _ => throw <| IO.userError s!"Non-theorem original collision cannot be renamed: {n}"
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in owned do
    constants := constants.insert (names[n]?.getD n) (renameProofInfo names ci)
  return (constants, notes)

unsafe def runWithEnv
    (env : Environment)
    (mode : String)
    (outfile : String)
    (mods : List String)
    (skipReplay : Bool := false) : IO Unit := do
  let effectiveMode := if mode == "export_no_replay" then "export" else mode
  let doSkipReplay := skipReplay || mode == "export_no_replay"
  if effectiveMode == "aliases" || effectiveMode == "alias_inventory" then
    let mut aliases := #[]
    let mut allNames := #[]
    let collectAll := effectiveMode == "alias_inventory"
    for idx in [:env.header.moduleData.size] do
      let mdata := env.header.moduleData[idx]!
      for n in mdata.constNames do
        if collectAll then allNames := allNames.push (str n.toString)
        if let some nn := Lean.Linter.getDeprecatedNewName env n then
          aliases := aliases.push (arr [str n.toString, str nn.toString])
    let output := if collectAll then
      Json.mkObj [("aliases", .arr aliases), ("constants", .arr allNames)]
      else Json.arr aliases
    IO.FS.writeFile outfile output.compress
    return
  let ownedArr := ownedConstantsForModules env mods
  let owned := ownedArr.toList
  if effectiveMode == "spans" then
    let origins ← declarationOrigins env owned
    let rows := ownedArr.map fun (n, ci) =>
      Json.mkObj [
        ("name", str n.toString),
        ("module", str (ownedModule env n)),
        ("kind", str (kind ci)),
        ("origin", origins[n]!)
      ]
    IO.FS.writeFile outfile <| (Json.mkObj [("schema", num 1), ("declarations", .arr rows)]).compress
    return
  if owned.isEmpty then throw <| IO.userError "No owned declarations found"
  let origins ← declarationOrigins env owned
  if effectiveMode == "classify" then
    IO.FS.writeFile outfile <| (Json.mkObj [("schema", num 1), ("declarations", .arr (ownedArr.map fun (n, _) =>
      Json.mkObj [("name", str n.toString), ("origin", origins[n]!)]))]).compress
    return
  let (axioms, missing) := auditAxioms env (ownedArr.map fun p => p.1)
  let exportedDefs ← exportedPartsForModules mods
  let exportAction : ExportM (Array Json) := ownedArr.mapM (fun p => declarationJson env exportedDefs origins p.2)
  let (decls, state) := exportAction.run {}
  let replay ← if doSkipReplay then
    pure <| Json.mkObj [("ok", toJson true), ("wall_ms", toJson (0 : Nat)), ("skipped", toJson true)]
  else
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for (n, ci) in ownedArr do constants := constants.insert n ci
    let upstreamImports := directUpstreamImports env mods
    let base ← importModules upstreamImports {} 0 (loadExts := false) (level := .private)
    let start ← IO.monoMsNow
    try
      let (replayConsts, notes) ← if effectiveMode == "original_component" then originalReplayConstants base owned else pure (constants, #[])
      discard <| base.replay replayConsts
      pure <| Json.mkObj [("ok", toJson true), ("wall_ms", toJson ((← IO.monoMsNow) - start)),
                         ("original_proofs_rechecked_under_fresh_names", .arr notes)]
    catch e => pure <| Json.mkObj [("ok", toJson false), ("error", str e.toString), ("wall_ms", toJson ((← IO.monoMsNow) - start))]
  let output := Json.mkObj [
    ("schema", num 2), ("modules", toJson mods), ("declarations", .arr decls),
    ("nodes", .arr state.nodes), ("axioms", toJson axioms), ("missing_constants", toJson missing),
    ("kernel_replay", replay)
  ]
  IO.FS.writeFile outfile output.compress

unsafe def run (args : List String) : IO UInt32 := do
  let mode :: outfile :: mods := args
    | throw <| IO.userError "usage: lean-eval-verifier inspect export|export_no_replay|aliases|alias_inventory|classify|spans|original_component OUTPUT MODULE..."
  initSearchPath (← findSysroot)
  appendEnvSearchPaths
  let env ← importModulesSafe mods (importAll := true) (preferServer := true)
  runWithEnv env mode outfile mods (skipReplay := mode == "export_no_replay")
  if mode == "export" || mode == "export_no_replay" || mode == "original_component" then
    IO.println "EVAL_INSPECTOR_OK"
  return 0

end Verifier.Inspect
