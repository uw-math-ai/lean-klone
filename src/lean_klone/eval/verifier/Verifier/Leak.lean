/- Core-only held-out theorem alpha-equality leak matcher & Pollack-consistency guard.

   Supports two modes:
     1. Trusted-baseline split mode (default, prevents candidate notation/macro
        hijacking of hidden theorem elaboration):
          `leak --split OUTPUT REQUEST BASELINE_PATH BASELINE_TARGET_MOD CAND_PATH CAND_TARGET_MOD [CAND_MOD...]`
        - Loads `BASELINE_TARGET_MOD` strictly from `BASELINE_PATH` (`loadExts := false`)
          to establish the true intended kernel types `T_intended`.
        - Loads `CAND_TARGET_MOD` + `CAND_MOD...` from `CAND_PATH` (`loadExts := false`) and:
          (a) Verifies `alphaExpr(T_cand_elab) == alphaExpr(T_intended)` for every target
              (catches candidate notation/macro hijacking of hidden statements!).
          (b) Checks whether any declaration in the candidate library matches any `T_intended`
              up to binder names, binder kinds, metadata, and universe parameter order.
     2. Single-environment legacy mode:
          `leak OUTPUT REQUEST TARGET_MOD` -/
import Lean
import Verifier.Common

namespace Verifier.Leak
open Lean Verifier

private def setSearchPaths (sysroot : System.FilePath) (colonPaths : String) : IO Unit := do
  -- Explicitly override searchPathRef so ambient LEAN_PATH never leaks baseline .oleans
  -- into the candidate environment (or vice versa).
  let extra := ((colonPaths.splitOn ":").filter (fun s => !s.isEmpty)).map System.FilePath.mk
  searchPathRef.set (extra ++ [sysroot / "lib" / "lean"])

unsafe def runSplit (args : List String) : IO UInt32 := do
  let out :: requestPath :: basePath :: baseTargetMod :: candPath :: candTargetMod :: candMods := args
    | throw <| IO.userError "usage: lean-eval-verifier leak --split OUTPUT REQUEST BASE_PATH BASE_TARGET CAND_PATH CAND_TARGET [CAND_MOD...]"
  let sysroot ← findSysroot
  let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile requestPath)
  let targets ← IO.ofExcept <| request.getArr?

  -- 1. Establish intended kernel types strictly from the TRUSTED BASELINE environment.
  setSearchPaths sysroot basePath
  let baseEnv ← importModules #[{ module := baseTargetMod.toName }] {} 0 (loadExts := false) (level := .private)
  let mut wanted : ExprStructMap (Array String) := {}
  let mut wantedHeads : Std.HashSet TypeHeadKey := {}
  let mut intendedByTarget : Std.HashMap String (String × Expr) := {}
  for target in targets do
    let name ← IO.ofExcept <| target.getObjValAs? String "target"
    let id ← IO.ofExcept <| target.getObjValAs? String "id"
    let some ci := baseEnv.find? name.toName | throw <| IO.userError s!"Missing baseline target {name}"
    let alpha := alphaExpr `_eval_leak_u ci.type
    let key : ExprStructEq := ⟨alpha⟩
    wanted := wanted.insert key ((wanted[key]?).getD #[] |>.push id)
    wantedHeads := wantedHeads.insert (typeHeadKey ci.type)
    intendedByTarget := intendedByTarget.insert name (id, alpha)

  -- 2. Inspect CANDIDATE environment strictly as data (`loadExts := false`).
  setSearchPaths sysroot candPath
  let mut loadMods : Array Import := #[]
  if candTargetMod != "-" then
    loadMods := loadMods.push { module := candTargetMod.toName, importAll := true }
  for m in candMods do
    loadMods := loadMods.push { module := m.toName, importAll := true }
  if loadMods.isEmpty then
    throw <| IO.userError "No candidate modules supplied to leak --split"
  let candEnv ← importModules loadMods {} 0 (loadExts := false) (level := .private)

  -- 2a. Pollack-consistency check: verify candidate elaboration did not alter hidden statement meaning.
  let mut hijacked := #[]
  if candTargetMod != "-" then
    for target in targets do
      let name ← IO.ofExcept <| target.getObjValAs? String "target"
      let (id, intendedAlpha) := intendedByTarget[name]!
      match candEnv.find? name.toName with
      | none =>
        hijacked := hijacked.push <| Json.mkObj [
          ("hidden_id", toJson id), ("target", toJson name), ("reason", toJson "missing_in_candidate_elaboration")
        ]
      | some ci =>
        let candAlpha := alphaExpr `_eval_leak_u ci.type
        if candAlpha != intendedAlpha then
          hijacked := hijacked.push <| Json.mkObj [
            ("hidden_id", toJson id), ("target", toJson name), ("reason", toJson "candidate_altered_hidden_statement_meaning")
          ]

  -- 2b. Check candidate library declarations (via `moduleData` + O(1) `typeHeadKey` filter)
  --     against trusted baseline intended kernel types.
  let mut hits := #[]
  let mut checked := 0
  let candOwned := ownedConstantsForModules candEnv candMods
  for (name, ci) in candOwned do
    let mod := ownedModule candEnv name
    if mod == candTargetMod || mod == baseTargetMod then continue
    checked := checked + 1
    if wantedHeads.contains (typeHeadKey ci.type) then
      let key : ExprStructEq := ⟨alphaExpr `_eval_leak_u ci.type⟩
      if let some ids := wanted[key]? then
        for id in ids do
          hits := hits.push <| Json.mkObj [
            ("hidden_id", toJson id),
            ("declaration", toJson name.toString),
            ("module", toJson mod)
          ]

  IO.FS.writeFile out (Json.mkObj [
    ("ok", toJson (hits.isEmpty && hijacked.isEmpty)),
    ("declarations_checked", toJson checked),
    ("targets", toJson targets.size),
    ("matches", toJson hits),
    ("hijacked_targets", toJson hijacked),
    ("baseline_controlled", toJson true)
  ]).compress
  IO.println s!"EVAL_GATE_LEAK_CHECK {checked} declarations, {hits.size} matches, {hijacked.size} hijacked"
  return 0

unsafe def run (args : List String) : IO UInt32 := do
  match args with
  | "--split" :: rest => runSplit rest
  | [out, request, targetModule] =>
    initSearchPath (← findSysroot)
    appendEnvSearchPaths
    let env ← importModules #[{ module := targetModule.toName, importAll := true }] {} 0 (loadExts := false) (level := .private)
    let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile request)
    let targets ← IO.ofExcept <| request.getArr?
    let mut wanted : ExprStructMap (Array String) := {}
    for target in targets do
      let name ← IO.ofExcept <| target.getObjValAs? String "target"
      let id ← IO.ofExcept <| target.getObjValAs? String "id"
      let some ci := env.find? name.toName | throw <| IO.userError s!"Missing target {name}"
      let key : ExprStructEq := ⟨alphaExpr `_eval_leak_u ci.type⟩
      wanted := wanted.insert key ((wanted[key]?).getD #[] |>.push id)
    let mut hits := #[]
    let mut checked := 0
    for (name, ci) in env.constants.toList do
      let some idx := env.getModuleIdxFor? name | continue
      let mod := env.header.moduleNames[idx.toNat]!.toString
      if mod == targetModule then continue
      checked := checked + 1
      let key : ExprStructEq := ⟨alphaExpr `_eval_leak_u ci.type⟩
      if let some ids := wanted[key]? then
        for id in ids do
          hits := hits.push <| Json.mkObj [
            ("hidden_id", toJson id),
            ("declaration", toJson name.toString),
            ("module", toJson mod)
          ]
    IO.FS.writeFile out (Json.mkObj [
      ("ok", toJson hits.isEmpty),
      ("declarations_checked", toJson checked),
      ("targets", toJson targets.size),
      ("matches", toJson hits),
      ("hijacked_targets", toJson (#[] : Array Json)),
      ("baseline_controlled", toJson false)
    ]).compress
    IO.println s!"EVAL_GATE_LEAK_CHECK {checked} declarations, {hits.size} matches"
    return 0
  | _ => throw <| IO.userError "usage: lean-eval-verifier leak [--split ...] | OUTPUT REQUEST TARGETMODULE"

end Verifier.Leak
