/- Core-only definitional-equality checker (`Kernel.isDefEq`) with generated support restoration. -/
import Lean
import Verifier.Common

namespace Verifier.DefEq
open Lean Verifier

private def hasBad (bad : NameSet) (e : Expr) : Bool :=
  (e.find? fun s => s.isConst && bad.contains s.constName!).isSome

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

private def binderAppFn : Expr → Expr
  | .mdata _ e => binderAppFn e
  | .app f _ => binderAppFn f
  | e => e

private def binderWrapperTag (e : Expr) : Option Name :=
  match binderAppFn e with
  | .const n _ =>
    if n == ``optParam || n == ``autoParam || n == ``outParam || n == ``semiOutParam then
      some n
    else
      none
  | _ => none

private partial def binderMetadataCompatible (old cur : Expr) : Bool :=
  match stripMData old, stripMData cur with
  | .forallE _ d1 b1 bi1, .forallE _ d2 b2 bi2 =>
    bi1 == bi2 &&
    binderWrapperTag d1 == binderWrapperTag d2 &&
    binderMetadataCompatible d1 d2 &&
    binderMetadataCompatible b1 b2
  | o, c => binderWrapperTag o == binderWrapperTag c

private partial def restateProofs (bad : NameSet) (ax : Name) (e : Expr) (expected? : Option Expr) : MetaM Expr := do
  if !hasBad bad e then return e
  let fn := e.getAppFn
  if fn.isConst && bad.contains fn.constName! then
    let some t := expected? | throwError "no expected statement for reference proof helper {fn.constName!}"
    return mkApp (mkConst ax) t
  match e with
  | .app .. =>
    let fn' ← restateProofs bad ax fn none
    let mut fType ← Meta.inferType fn'
    let mut out := fn'
    for a in e.getAppArgs do
      fType ← Meta.whnf fType
      match fType with
      | .forallE _ d b _ =>
        let a' ← restateProofs bad ax a (some d)
        out := mkApp out a'
        fType := b.instantiate1 a'
      | _ => throwError "unexpected function type while rebuilding the reference term"
    return out
  | .lam n d b bi =>
    let d' ← restateProofs bad ax d none
    let eb? ← match expected? with
      | some t => do
        let t ← Meta.whnf t
        pure (if t.isForall then some t.bindingBody! else none)
      | none => pure none
    Meta.withLocalDecl n bi d' fun x => do
      let b' ← restateProofs bad ax (b.instantiate1 x) (eb?.map (·.instantiate1 x))
      Meta.mkLambdaFVars #[x] b'
  | .forallE n d b bi =>
    let d' ← restateProofs bad ax d none
    Meta.withLocalDecl n bi d' fun x => do
      let b' ← restateProofs bad ax (b.instantiate1 x) none
      Meta.mkForallFVars #[x] b'
  | .letE n t v b _ =>
    let t' ← restateProofs bad ax t none
    let v' ← restateProofs bad ax v (some t')
    Meta.withLetDecl n t' v' fun x => do
      let b' ← restateProofs bad ax (b.instantiate1 x) expected?
      Meta.mkLetFVars #[x] b'
  | .proj s i b => return .proj s i (← restateProofs bad ax b none)
  | .mdata d b => return .mdata d (← restateProofs bad ax b expected?)
  | _ => return e

unsafe def runWithEnv (env0 : Environment) (requestFile outputFile : String) : IO Unit := do
  let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile requestFile)
  let restored ← decodeAndRestoreSupport env0 request `_eval_fixed_support
  let mut env := restored.env
  let overrides := restored.overrides
  let freshNames := restored.freshNames
  let nodes := restored.nodes
  let mut pending := restored.pending
  let mut supportErrors := restored.errors

  let proofAxBase := `_eval_fixed_support._proof_of_expected_statement
  let mut proofAx := proofAxBase
  let mut proofAxIdx : Nat := 0
  while env.contains proofAx do
    proofAx := Name.num proofAxBase proofAxIdx
    proofAxIdx := proofAxIdx + 1
  let mut bad : NameSet := {}
  if !pending.isEmpty then
    match env.addDeclCore 0 4000 (Declaration.axiomDecl {
      name := proofAx, levelParams := [], type := .forallE `p (.sort .zero) (.bvar 0) .default, isUnsafe := false
    }) none with
    | .ok updated => env := updated
    | .error ex => throw <| IO.userError s!"Cannot add the evaluator proof placeholder: {← ex.toMessageData {} |>.toString}"
    let mut rest := #[]
    for row in pending do
      if (← IO.ofExcept (textField row "kind")) == "theorem" then
        bad := bad.insert freshNames[(← IO.ofExcept (textField row "name"))]!
      else rest := rest.push row
    pending := rest
    for _ in [:64] do
      supportErrors := #[]
      let mut next := #[]
      let mut progress := false
      for row in pending do
        let name ← IO.ofExcept (textField row "name")
        let n := freshNames[name]!
        let levels ← IO.ofExcept ((← IO.ofExcept (field row "levels")).getArr?)
        let levels ← levels.toList.mapM fun j => return (← IO.ofExcept j.getStr?).toName
        let unsafeFlag ← IO.ofExcept ((← IO.ofExcept (field row "unsafe")).getBool?)
        let typ0 := nodes[(← IO.ofExcept (natField row "type"))]!
        let val0 := nodes[(← IO.ofExcept (natField row "value"))]!
        let envNow := env
        let attempt : IO (Except String Environment) := do
          try
            let typ ← runCoreMeta "<eval-defeq>" envNow (restateProofs bad proofAx typ0 none)
            let val ← runCoreMeta "<eval-defeq>" envNow (restateProofs bad proofAx val0 (some typ))
            match envNow.addDeclCore 0 4000 (Declaration.defnDecl {
              name := n, levelParams := levels, type := typ, value := val,
              hints := .abbrev, safety := if unsafeFlag then .unsafe else .safe
            }) none with
            | .ok updated => return .ok updated
            | .error ex => return .error (← ex.toMessageData {} |>.toString)
          catch ex => return .error (toString ex)
        match ← attempt with
        | .ok updated => env := updated; progress := true
        | .error msg =>
          next := next.push row
          supportErrors := supportErrors.push (name ++ ": " ++ msg)
      pending := next
      if !progress then break

  let supportNote := if pending.isEmpty then "" else
    s!" [fixed generated support not kernel-checkable in the candidate environment: {pending.size} declarations; {supportErrors.toList.take 4}]"

  let mut results := #[]
  for check in ← IO.ofExcept ((← IO.ofExcept (field request "checks")).getArr?) do
    let name ← IO.ofExcept (textField check "name")
    let originalName ← IO.ofExcept (textField check "original_name")
    let realName := resolveEnvName env overrides name
    let some ci := env.find? realName | throw <| IO.userError s!"Missing comparison declaration {name}"
    let levels ← IO.ofExcept ((← IO.ofExcept (field check "levels")).getArr?)
    let oldParams ← levels.toList.mapM fun j => return (← IO.ofExcept j.getStr?).toName
    let instantiate := fun e => e.instantiateLevelParams oldParams (ci.levelParams.map Level.param)
    let mut fields := #[]
    for f in ← IO.ofExcept ((← IO.ofExcept (field check "fields")).getArr?) do
      let f ← IO.ofExcept f.getStr?
      let idx ← IO.ofExcept (natField check f)
      let mut old := instantiate nodes[idx]!
      let current := if f == "type" then some ci.type else computationalValue? ci
      let mut equal := false
      let mut error := ""
      let mut restated := false
      if hasBad bad old then
        restated := true
        let envNow := env
        let refType := instantiate nodes[(← IO.ofExcept (natField check "type"))]!
        try
          if f == "type" then
            old ← runCoreMeta "<eval-defeq>" envNow (restateProofs bad proofAx old none)
          else
            let t ← runCoreMeta "<eval-defeq>" envNow (restateProofs bad proofAx refType none)
            old ← runCoreMeta "<eval-defeq>" envNow (restateProofs bad proofAx old (some t))
        catch ex => error := s!"Reference proof helpers could not be restated in the candidate environment: {ex}"
      if error != "" then pure ()
      else if let some current := current then
        match Kernel.check env {} old with
        | .error ex => error := (← ex.toMessageData {} |>.toString) ++ supportNote
        | .ok _ =>
          if f == "type" && !binderMetadataCompatible old current then
            equal := false
          else
            match Kernel.isDefEq env {} old current with
            | .ok yes => equal := yes
            | .error ex => error ← ex.toMessageData {} |>.toString
      fields := fields.push <| Json.mkObj [
        ("field", toJson f), ("equal", toJson equal),
        ("error", toJson error), ("proof_helpers_restated", toJson restated)
      ]
    results := results.push <| Json.mkObj [
      ("original_name", toJson originalName), ("name", toJson name), ("fields", .arr fields)
    ]
  IO.FS.writeFile outputFile (Json.arr results).compress

unsafe def run (args : List String) : IO UInt32 := do
  let requestFile :: outputFile :: mods := args
    | throw <| IO.userError "usage: lean-eval-verifier defeq REQUEST OUTPUT MODULE..."
  initSearchPath (← findSysroot)
  appendEnvSearchPaths
  let env0 ← importModulesSafe mods (importAll := true) (preferServer := true)
  runWithEnv env0 requestFile outputFile
  IO.println "EVAL_DEFEQ_OK"
  return 0

end Verifier.DefEq
