/- Shared core utilities for the compiled `lean-eval-verifier` executable.
   Only Lean core is imported; candidate modules are loaded at runtime as data
   (`loadExts := false`, no candidate initializers or macros executed). -/
import Lean

namespace Verifier
open Lean

abbrev J := Json

def arr (xs : List J) : J := .arr xs.toArray
def str (s : String) : J := .str s
def num (n : Nat) : J := toJson n

def field (j : Json) (s : String) : Except String Json := j.getObjVal? s
def textField (j : Json) (s : String) : Except String String := do (← field j s).getStr?
def natField (j : Json) (s : String) : Except String Nat := do (← field j s).getNat?

def appendEnvSearchPaths : IO Unit := do
  for var in ["LEAN_EVAL_PATH", "LEAN_KLONE_EVAL_PATH", "PORTENV_PATH"] do
    if let some paths ← IO.getEnv var then
      let extra := ((paths.splitOn ":").filter (fun s => !s.isEmpty)).map System.FilePath.mk
      searchPathRef.modify (fun sp => sp ++ extra)

def importModulesSafe (mods : List String) (importAll : Bool := true) (preferServer : Bool := true) : IO Environment := do
  let imports := mods.toArray.map fun m => ({ module := m.toName, importAll } : Import)
  if preferServer then
    try importModules imports {} 0 (loadExts := false) (level := .server)
    catch _ => importModules imports {} 0 (loadExts := false) (level := .private)
  else
    importModules imports {} 0 (loadExts := false) (level := .private)

/-- Resolve a serialized Lean constant name directly against `env` in O(|name|) time
    without scanning all constants in large upstream environments (e.g. Mathlib). -/
def resolveEnvName (env : Environment) (overrides : Std.HashMap String Name) (s : String) : Name :=
  if let some n := overrides[s]? then n
  else
    let direct := s.toName
    if env.contains direct then direct
    else
      let parsed := (s.splitOn ".").foldl (init := Name.anonymous) fun acc part =>
        match part.toNat? with
        | some k => Name.num acc k
        | none => Name.str acc part
      if env.contains parsed then parsed else direct

/-- Collect constants owned by `mods` directly via `env.header.moduleData` in O(|owned|) time. -/
def ownedConstantsForModules (env : Environment) (mods : List String) : Array (Name × ConstantInfo) := Id.run do
  let mut out : Array (Name × ConstantInfo) := #[]
  let mut seen : NameSet := {}
  for m in mods do
    if let some idx := env.getModuleIdx? m.toName then
      if h : idx.toNat < env.header.moduleData.size then
        let mdata := env.header.moduleData[idx.toNat]
        for n in mdata.constNames do
          if !seen.contains n then
            seen := seen.insert n
            if let some ci := env.find? n then
              out := out.push (n, ci)
  return out

/-- Collect direct upstream imports of `mods` (excluding `mods` themselves) via `moduleData`. -/
def directUpstreamImports (env : Environment) (mods : List String) : Array Import := Id.run do
  let modSet : Std.HashSet String := Std.HashSet.ofList mods
  let mut seen : NameSet := {}
  let mut out : Array Import := #[]
  for m in mods do
    if let some idx := env.getModuleIdx? m.toName then
      if h : idx.toNat < env.header.moduleData.size then
        let mdata := env.header.moduleData[idx.toNat]
        for imp in mdata.imports do
          if !modSet.contains imp.module.toString && !seen.contains imp.module then
            seen := seen.insert imp.module
            out := out.push imp
  return out

partial def decodeLevel (j : Json) : Except String Level := do
  let a ← j.getArr?
  let t ← a[0]!.getStr?
  match t with
  | "zero" => return .zero
  | "succ" => return .succ (← decodeLevel a[1]!)
  | "max" => return .max (← decodeLevel a[1]!) (← decodeLevel a[2]!)
  | "imax" => return .imax (← decodeLevel a[1]!) (← decodeLevel a[2]!)
  | "param" => return .param (← a[1]!.getStr?).toName
  | _ => throw "Invalid universe in reference"

def binder (s : String) : BinderInfo :=
  if s.endsWith "strictImplicit" then .strictImplicit
  else if s.endsWith "instImplicit" then .instImplicit
  else if s.endsWith "implicit" then .implicit else .default

def decodeNodes (env : Environment) (request : Json) (overrides : Std.HashMap String Name) : Except String (Array Expr) := do
  let ns ← (← field request "renamings").getArr?
  let mut renamings : Std.HashMap String String := {}
  for pair in ns do
    let pair ← pair.getArr?
    renamings := renamings.insert (← pair[0]!.getStr?) (← pair[1]!.getStr?)
  let resolve := fun s => let s := renamings.getD s s; resolveEnvName env overrides s
  let mut nodes : Array Expr := #[]
  for j in ← (← field request "nodes").getArr? do
    let a ← j.getArr?
    let nodeAt (i : Nat) : Except String Expr := do
      let idx ← a[i]!.getNat?
      if idx >= nodes.size then throw "Non-topological reference expression"
      return nodes[idx]!
    let t ← a[0]!.getStr?
    let e ← match t with
      | "bvar" => pure <| Expr.bvar (← a[1]!.getNat?)
      | "sort" => pure <| Expr.sort (← decodeLevel a[1]!)
      | "const" => pure <| Expr.const (resolve (← a[1]!.getStr?)) ((← (← a[2]!.getArr?).mapM decodeLevel).toList)
      | "app" => pure <| Expr.app (← nodeAt 1) (← nodeAt 2)
      | "lam" => pure <| Expr.lam .anonymous (← nodeAt 2) (← nodeAt 3) (binder (← a[1]!.getStr?))
      | "forall" => pure <| Expr.forallE .anonymous (← nodeAt 2) (← nodeAt 3) (binder (← a[1]!.getStr?))
      | "let" => pure <| Expr.letE .anonymous (← nodeAt 1) (← nodeAt 2) (← nodeAt 3) false
      | "proj" => pure <| Expr.proj (resolve (← a[1]!.getStr?)) (← a[2]!.getNat?) (← nodeAt 3)
      | "nat" =>
        let some n := (← a[1]!.getStr?).toNat? | throw "Invalid natural literal"
        pure <| Expr.lit (.natVal n)
      | "string" => pure <| Expr.lit (.strVal (← a[1]!.getStr?))
      | _ => throw "Invalid expression in reference"
    nodes := nodes.push e
  return nodes

partial def eraseBinders : Expr → Expr
  | .forallE _ t b _ => .forallE .anonymous (eraseBinders t) (eraseBinders b) .default
  | .lam _ t b _ => .lam .anonymous (eraseBinders t) (eraseBinders b) .default
  | .letE _ t v b _ => .letE .anonymous (eraseBinders t) (eraseBinders v) (eraseBinders b) false
  | .app f a => .app (eraseBinders f) (eraseBinders a)
  | .proj n i e => .proj n i (eraseBinders e)
  | .mdata _ e => eraseBinders e
  | e => e

def alphaExpr (uPrefix : Name) (e : Expr) : Expr :=
  let clean := eraseBinders e
  let used := (collectLevelParams {} clean).params
  let fresh := (List.range used.size).map fun i => Level.param (.num uPrefix i)
  clean.instantiateLevelParams used.toList fresh

/-- Zero-allocation O(1) structural pre-filter invariant under `alphaExpr`.
    Guarantees: `alphaExpr p e1 == alphaExpr p e2 -> typeHeadKey e1 == typeHeadKey e2`. -/
structure TypeHeadKey where
  forallDepth : Nat
  headTag : Name
  numArgs : Nat
  arg0Tag : Name
  deriving BEq, Hashable

private def exprHeadTag : Expr → Name
  | .mdata _ e => exprHeadTag e
  | .const n _ => n
  | .bvar i => Name.num `_bvar i
  | .sort _ => `_sort
  | .lit (.natVal _) => `_nat
  | .lit (.strVal _) => `_str
  | .proj n i _ => Name.num (Name.str `_proj n.toString) i
  | .forallE .. => `_forall
  | .lam .. => `_lam
  | .letE .. => `_let
  | _ => `_other

private def getAppFnIgnoringMData : Expr → Expr
  | .mdata _ e => getAppFnIgnoringMData e
  | .app f _ => getAppFnIgnoringMData f
  | e => e

private def appHeadAndArg0 (e : Expr) (nArgs : Nat) (lastArg : Option Expr) : Name × Nat × Name :=
  match e with
  | .mdata _ inner => appHeadAndArg0 inner nArgs lastArg
  | .app f a => appHeadAndArg0 f (nArgs + 1) (some a)
  | fn =>
    let arg0Tag := match lastArg with
      | some a => exprHeadTag (getAppFnIgnoringMData a)
      | none => `_none
    (exprHeadTag fn, nArgs, arg0Tag)

def typeHeadKey : Expr → TypeHeadKey
  | .forallE _ _ b _ =>
    let k := typeHeadKey b
    { k with forallDepth := k.forallDepth + 1 }
  | .mdata _ e => typeHeadKey e
  | e =>
    let (h, n, a0) := appHeadAndArg0 e 0 none
    { forallDepth := 0, headTag := h, numArgs := n, arg0Tag := a0 }

def allValue? : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def computationalValue? : ConstantInfo → Option Expr
  | .defnInfo x => some x.value
  | .opaqueInfo x => some x.value
  | _ => none

def ownedModule (env : Environment) (n : Name) : String := Id.run do
  if let some i := env.getModuleIdxFor? n then return env.header.moduleNames[i.toNat]!.toString
  return ""

private def pushUnseenConsts (seen : NameSet) (e : Expr) (todo : Array Name) : Array Name :=
  e.foldConsts todo fun c acc => if seen.contains c then acc else acc.push c

/-- Explicit recursive graph walk across types, values, constructors, and recursor rules.
    Never relies on `collectAxioms` or cached extension state. -/
def auditAxioms (env : Environment) (roots : Array Name) : Array String × Array String := Id.run do
  let mut todo := roots
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | missing := missing.insert n; continue
    if ci.isAxiom then axioms := axioms.insert n
    todo := pushUnseenConsts seen ci.type todo
    if let some v := allValue? ci then
      todo := pushUnseenConsts seen v todo
    match ci with
    | .inductInfo v =>
      for c in v.ctors do
        if !seen.contains c then todo := todo.push c
    | .recInfo v =>
      for rule in v.rules do
        todo := pushUnseenConsts seen rule.rhs todo
    | _ => pure ()
  return (axioms.toArray.map Name.toString, missing.toArray.map Name.toString)

def axiomsOf (env : Environment) (root : Name) : Array String :=
  (auditAxioms env #[root]).1

def runCoreMeta (fileName : String) (env : Environment) (x : MetaM α) : IO α := do
  let ((a, _), _) ← (x.run {} {}).toIO { fileName, fileMap := default, maxHeartbeats := 0 } { env := env }
  return a

structure RestoredSupport where
  env : Environment
  overrides : Std.HashMap String Name
  freshNames : Std.HashMap String Name
  nodes : Array Expr
  pending : Array Json
  errors : Array String

/-- Decode expression DAG and restore fixed evaluator-exported generated support
    constants under fresh names via `Environment.addDeclCore`. O(|request|) time. -/
def decodeAndRestoreSupport
    (env0 : Environment)
    (request : Json)
    (freshPrefix : Name) : IO RestoredSupport := do
  let mut env := env0
  let mut overrides : Std.HashMap String Name := {}
  let support := (request.getObjVal? "support" >>= Json.getArr?).toOption.getD #[]
  let mut renamings ← IO.ofExcept ((← IO.ofExcept (field request "renamings")).getArr?)
  let mut freshNames : Std.HashMap String Name := {}
  for row in support do
    let name ← IO.ofExcept (textField row "name")
    let mut fresh := freshPrefix ++ name.toName
    while env.contains fresh || (freshNames.toList.any fun p => p.2 == fresh) do
      fresh := .num fresh 0
    freshNames := freshNames.insert name fresh
    overrides := overrides.insert fresh.toString fresh
    renamings := renamings.push (Json.arr #[toJson name, toJson fresh.toString])
  let decodeRequest := Json.mkObj [("nodes", ← IO.ofExcept (field request "nodes")), ("renamings", Json.arr renamings)]
  let nodes ← IO.ofExcept <| decodeNodes env decodeRequest overrides

  let mut pending := support
  let mut errors : Array String := #[]
  for _ in [:64] do
    errors := #[]
    let mut next := #[]
    let mut progress := false
    for row in pending do
      let name ← IO.ofExcept (textField row "name")
      let n := freshNames[name]!
      let levels ← IO.ofExcept ((← IO.ofExcept (field row "levels")).getArr?)
      let levels ← levels.toList.mapM fun j => return (← IO.ofExcept j.getStr?).toName
      let typ := nodes[(← IO.ofExcept (natField row "type"))]!
      let kind ← IO.ofExcept (textField row "kind")
      let unsafeFlag ← IO.ofExcept ((← IO.ofExcept (field row "unsafe")).getBool?)
      let decl ← if kind == "theorem" then
        pure <| Declaration.axiomDecl { name := n, levelParams := levels, type := typ, isUnsafe := unsafeFlag }
      else do
        let val := nodes[(← IO.ofExcept (natField row "value"))]!
        pure <| Declaration.defnDecl {
          name := n, levelParams := levels, type := typ, value := val,
          hints := .abbrev, safety := if unsafeFlag then .unsafe else .safe
        }
      match env.addDeclCore 0 4000 decl none with
      | .ok updated => env := updated; progress := true
      | .error ex =>
        next := next.push row
        errors := errors.push (name ++ ": " ++ (← ex.toMessageData {} |>.toString))
    pending := next
    if !progress then break
  return { env, overrides, freshNames, nodes, pending, errors }

end Verifier
