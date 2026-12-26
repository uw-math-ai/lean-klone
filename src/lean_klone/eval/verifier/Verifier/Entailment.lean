/- Core-only kernel entailment and verified-deduplication checker.
   Discharges theorem changes via compat_proof, environment-wide alpha duplicate
   (pre-filtered in O(1) by `typeHeadKey` so 300k-constant Mathlib environments
   index in milliseconds), or kernel-certified hypothesis weakening (`T_new -> T_old`). -/
import Lean
import Verifier.Common

namespace Verifier.Entailment
open Lean Verifier

private def countForalls : Expr → Nat
  | .forallE _ _ b _ => 1 + countForalls b
  | .mdata _ e => countForalls e
  | _ => 0

private def axiomsAllowed (allowed : Std.HashSet String) (used : Array String) : Bool :=
  used.all fun a => a != "sorryAx" && allowed.contains a

private def freshWitnessName (env : Environment) (base : Name := `_eval_entailment_witness) : Name := Id.run do
  let mut wName := base
  let mut idx : Nat := 0
  while env.contains wName do
    wName := Name.num base idx
    idx := idx + 1
  return wName

private def certifyThmWitness
    (env : Environment) (oldLevels : List Name) (oldType : Expr) (value : Expr) : IO (Except String Unit) := do
  let decl := Declaration.thmDecl {
    name := freshWitnessName env
    levelParams := oldLevels
    type := oldType
    value := value
  }
  match env.addDeclCore 0 4000 decl none with
  | .ok _ => return .ok ()
  | .error ex => return .error (← ex.toMessageData {} |>.toString)

private def tryStrengthenAttempt
    (env : Environment) (oldLevels : List Name) (oldType : Expr) (candName : Name) (reduceTelescope : Bool) : MetaM Bool := do
  let checkWith (xs : Array Expr) (target : Expr) : MetaM Bool := do
    let info ← getConstInfo candName
    let lvls ← info.levelParams.mapM fun _ => Meta.mkFreshLevelMVar
    let fn := mkConst candName lvls
    let fnType := info.type.instantiateLevelParams info.levelParams lvls
    let (mvars, bInfos, body) ←
      if reduceTelescope then Meta.forallMetaTelescopeReducing fnType
      else Meta.forallMetaTelescope fnType
    if !(← Meta.isDefEq body target) then
      return false
    for (mv, bi) in mvars.zip bInfos do
      if !(← mv.mvarId!.isAssigned) then
        let mvType ← Meta.inferType mv
        if bi == .instImplicit && (← Meta.isClass? mvType).isSome then
          match ← Meta.trySynthInstance mvType with
          | .some inst => discard <| Meta.isDefEq mv inst
          | _ => pure ()
        if !(← mv.mvarId!.isAssigned) then
          for x in xs do
            if ← Meta.isDefEq mv x then
              break
    for mv in mvars do
      if !(← mv.mvarId!.isAssigned) then
        let mvType ← Meta.inferType mv
        if (← Meta.isClass? mvType).isSome then
          match ← Meta.trySynthInstance mvType with
          | .some inst => discard <| Meta.isDefEq mv inst
          | _ => pure ()
    if !(← mvars.allM fun mv => mv.mvarId!.isAssigned) then
      return false
    let proof ← instantiateMVars (mkAppN fn mvars)
    let fullProof ← Meta.mkLambdaFVars xs proof
    if fullProof.hasMVar || fullProof.hasLevelMVar then
      return false
    let decl := Declaration.thmDecl {
      name := freshWitnessName env
      levelParams := oldLevels
      type := oldType
      value := fullProof
    }
    match env.addDeclCore 0 4000 decl none with
    | .ok _ => return true
    | .error _ => return false
  if reduceTelescope then
    Meta.forallTelescopeReducing oldType checkWith
  else
    Meta.forallTelescope oldType checkWith

private def tryStrengthen (env : Environment) (oldLevels : List Name) (oldType : Expr) (candName : Name) : IO (Except String Bool) := do
  try
    let ok ← runCoreMeta "<eval-entailment>" env do
      -- First try non-reducing telescopes so `@[expose] def P := ∀ ...` return types stay
      -- matched symmetrically; fall back to symmetric reducing telescopes if one side unfolded `P`.
      if ← tryStrengthenAttempt env oldLevels oldType candName false then
        return true
      tryStrengthenAttempt env oldLevels oldType candName true
    return .ok ok
  catch ex =>
    return .error (toString ex)

unsafe def runWithEnv (env0 : Environment) (requestFile outputFile : String) : IO Unit := do
  let request ← IO.ofExcept <| Json.parse (← IO.FS.readFile requestFile)

  let allowedArr := (request.getObjVal? "allowed_axioms" >>= Json.getArr?).toOption.getD #[]
  let mut allowedAxioms : Std.HashSet String := Std.HashSet.ofList ["propext", "Quot.sound", "Classical.choice"]
  for item in allowedArr do
    if let .ok s := item.getStr? then
      if s != "sorryAx" then allowedAxioms := allowedAxioms.insert s

  let restored ← decodeAndRestoreSupport env0 request `_eval_entail_support
  let env := restored.env
  let overrides := restored.overrides
  let nodes := restored.nodes
  let checks ← IO.ofExcept ((← IO.ofExcept (field request "checks")).getArr?)

  -- Build a targeted alpha-index ONLY for the `typeHeadKey` shapes present in `checks`.
  -- Avoids running `alphaExpr` over 300k+ unrelated Mathlib constants while remaining
  -- 100% sound (alpha-equal expressions always share `typeHeadKey`).
  let mut wantedKeys : Std.HashSet TypeHeadKey := {}
  for chk in checks do
    let oldType := nodes[(← IO.ofExcept (natField chk "type"))]!
    wantedKeys := wantedKeys.insert (typeHeadKey oldType)

  let expEnv := env0.setExporting true
  let mut alphaIndex : ExprStructMap (Array Name) := {}
  if !wantedKeys.isEmpty then
    for idx in [:env0.header.moduleData.size] do
      let mdata := env0.header.moduleData[idx]!
      for n in mdata.constNames do
        if isPrivateName n then continue
        if (expEnv.find? n).isNone then continue
        if let some ci := env0.find? n then
          if ci.isUnsafe then continue
          let isSafeProof := match ci with
            | .thmInfo _ => true
            | .defnInfo { safety := .safe, .. } => true
            | _ => false
          if isSafeProof && wantedKeys.contains (typeHeadKey ci.type) then
            let key : ExprStructEq := ⟨alphaExpr `_eval_entail_u ci.type⟩
            alphaIndex := alphaIndex.insert key ((alphaIndex[key]?).getD #[] |>.push n)

  let mut results := #[]
  for chk in checks do
    let origName ← IO.ofExcept (textField chk "original_name")
    let candName? := (chk.getObjVal? "candidate_name" >>= Json.getStr?).toOption
    let compatName? := (chk.getObjVal? "compat_name" >>= Json.getStr?).toOption
    let levels ← IO.ofExcept ((← IO.ofExcept (field chk "levels")).getArr?)
    let oldParams ← levels.toList.mapM fun j => return (← IO.ofExcept j.getStr?).toName
    let oldType := nodes[(← IO.ofExcept (natField chk "type"))]!
    let oldBinders := countForalls oldType
    let mut discharged := false
    let mut method := "none"
    let mut witness := ""
    let mut newBinders : Option Nat := none
    let mut error := ""

    match Kernel.check env {} oldType with
    | .error ex =>
      error ← ex.toMessageData {} |>.toString
    | .ok _ =>
      -- 1. Candidate-supplied compatibility proof witness.
      if !discharged then
        if let some cnameStr := compatName? then
          let cname := resolveEnvName env overrides cnameStr
          if let some ci := env.find? cname then
            if ci.isUnsafe then
              error := s!"compat witness {cname} is unsafe"
            else if oldParams.length != ci.levelParams.length then
              error := s!"compat witness {cname} universe arity mismatch: expected {oldParams.length}, got {ci.levelParams.length}"
            else
              let instantiated := oldType.instantiateLevelParams oldParams (ci.levelParams.map Level.param)
              match Kernel.isDefEq env {} instantiated ci.type with
              | .ok true =>
                let used := axiomsOf env cname
                if axiomsAllowed allowedAxioms used then
                  let witnessVal := mkConst cname (oldParams.map Level.param)
                  match ← certifyThmWitness env oldParams oldType witnessVal with
                  | .ok () =>
                    discharged := true
                    method := "compat_proof"
                    witness := cname.toString
                  | .error msg =>
                    error := s!"compat witness {cname} failed kernel thmDecl certification: {msg}"
                else
                  error := s!"compat witness {cname} uses forbidden axioms: {used}"
              | .ok false => pure ()
              | .error ex => error ← ex.toMessageData {} |>.toString

      -- 2. Verified alpha-duplicate in candidate environment (including upstream libraries).
      if !discharged then
        let key : ExprStructEq := ⟨alphaExpr `_eval_entail_u oldType⟩
        if let some cands := alphaIndex[key]? then
          for c in cands do
            if c.toString.startsWith "_eval_entail_support" then continue
            if isPrivateName c then continue
            if (expEnv.find? c).isNone then continue
            let some ci := env.find? c | continue
            if ci.isUnsafe then continue
            if oldParams.length != ci.levelParams.length then continue
            let used := axiomsOf env c
            if !axiomsAllowed allowedAxioms used then continue
            let witnessVal := mkConst c (oldParams.map Level.param)
            match ← certifyThmWitness env oldParams oldType witnessVal with
            | .ok () =>
              discharged := true
              method := "duplicate"
              witness := c.toString
              break
            | .error _ =>
              if oldParams.length > 1 then
                let oldUsed := (collectLevelParams {} (eraseBinders oldType)).params
                let candUsed := (collectLevelParams {} (eraseBinders ci.type)).params
                if oldUsed.size == candUsed.size then
                  let mut lvlMap : Std.HashMap Name Name := {}
                  for i in [:candUsed.size] do
                    lvlMap := lvlMap.insert candUsed[i]! oldUsed[i]!
                  let fallbackParam := match oldParams with | p0 :: _ => p0 | [] => .anonymous
                  let mappedLvls := ci.levelParams.map fun p =>
                    Level.param (lvlMap.getD p fallbackParam)
                  match ← certifyThmWitness env oldParams oldType (mkConst c mappedLvls) with
                  | .ok () =>
                    discharged := true
                    method := "duplicate"
                    witness := c.toString
                    break
                  | .error _ => pure ()

      -- 3. Automatic hypothesis-weakening / strengthening discharge (T_new -> T_old).
      if !discharged then
        if let some candStr := candName? then
          let candReal := resolveEnvName env overrides candStr
          if let some ci := env.find? candReal then
            newBinders := some (countForalls ci.type)
            let used := axiomsOf env candReal
            if !ci.isUnsafe && axiomsAllowed allowedAxioms used then
              match ← tryStrengthen env oldParams oldType candReal with
              | .ok true =>
                discharged := true
                method := "strengthened"
                witness := candReal.toString
              | .ok false => pure ()
              | .error msg => error := msg

    results := results.push <| Json.mkObj [
      ("original_name", toJson origName),
      ("discharged", toJson discharged),
      ("method", toJson method),
      ("witness", toJson witness),
      ("old_binders", toJson oldBinders),
      ("new_binders", match newBinders with | some n => toJson n | none => Json.null),
      ("error", toJson error)
    ]

  IO.FS.writeFile outputFile (Json.arr results).compress

unsafe def run (args : List String) : IO UInt32 := do
  let requestFile :: outputFile :: mods := args
    | throw <| IO.userError "usage: lean-eval-verifier entail REQUEST OUTPUT MODULE..."
  initSearchPath (← findSysroot)
  appendEnvSearchPaths
  let env0 ← importModulesSafe mods (importAll := true) (preferServer := true)
  runWithEnv env0 requestFile outputFile
  IO.println "EVAL_ENTAILMENT_OK"
  return 0

end Verifier.Entailment
