/- Core-only persisted extension & compiled macro structural equality checker. -/
import Lean

namespace Verifier.EnvCheck
open Lean

private def getAppFnNoMData : Expr → Expr
  | .mdata _ e => getAppFnNoMData e
  | .app f _ => getAppFnNoMData f
  | e => e

private def resultHeadName : Expr → Name
  | .mdata _ e => resultHeadName e
  | .forallE _ _ b _ => resultHeadName b
  | e => match getAppFnNoMData e with
    | .const n _ => n
    | _ => .anonymous

private def isMacroOrElabConstant (ci : ConstantInfo) : Bool :=
  [
    ``Lean.Macro,
    ``Lean.ParserDescr,
    ``Lean.TrailingParserDescr,
    ``Lean.PrettyPrinter.Unexpander,
    ``Lean.Elab.Term.TermElab,
    ``Lean.Elab.Command.CommandElab,
    ``Lean.Elab.Tactic.Tactic
  ].contains (resultHeadName ci.type)

private unsafe def modulePartsAt (root : System.FilePath) (mod : String) : IO (Array (String × ModuleData) × Array CompactedRegion) := do
  let file := root / (mod.replace "." "/" ++ ".olean")
  let mut files := #[file]
  let mut labels := #["exported"]
  for (level, label) in [(OLeanLevel.server, "server"), (OLeanLevel.private, "private")] do
    let f := level.adjustFileName file
    if ← f.pathExists then
      files := files.push f
      labels := labels.push label
  let parts ← readModuleDataParts files
  let some (firstPart, _) := parts[0]? | throw <| IO.userError s!"No module data for {mod}"
  let mut selected : Array (String × ModuleData) := #[(labels.getD 0 "exported", firstPart)]
  if parts.size > 1 then
    if let some (lastPart, _) := parts.back? then
      selected := selected.push (labels.getD (parts.size - 1) "private", lastPart)
  return (selected, parts.map Prod.snd)

private unsafe def compareModulePart {α : Type}
    (mod partLabel : String)
    (aEntries bEntries : Array (Name × Array α))
    (aConsts bConsts : Array ConstantInfo)
    (isAdded : Bool)
    (changes inventory : Array Json) : Array Json × Array Json := Id.run do
  let mut changes := changes
  let mut inventory := inventory
  let ac := aConsts.filter isMacroOrElabConstant
  let bc := bConsts.filter isMacroOrElabConstant
  let cnames := (ac.map (fun c => privateToUserName c.name) ++ bc.map (fun c => privateToUserName c.name)).toList.eraseDups
  for n in cnames do
    let old := ac.find? (fun c => privateToUserName c.name == n)
    let new := bc.find? (fun c => privateToUserName c.name == n)
    let eq := match old, new with
      | some (.defnInfo x), some (.defnInfo y) => x.type == y.type && x.value == y.value
      | none, none => true
      | _, _ => false
    if !eq then changes := changes.push <| Json.mkObj [
      ("module", toJson mod),
      ("part", toJson partLabel),
      ("added_module", toJson isAdded),
      ("extension", toJson "compiled_macro_definitions"),
      ("declaration", toJson n.toString),
      ("equal", toJson false),
      ("reason", toJson (if isAdded then "compiled parser, macro, or elaborator in newly added module" else "compiled local/global parser or macro declaration changed"))
    ]

  let names := (aEntries.map Prod.fst ++ bEntries.map Prod.fst).toList.eraseDups
  for name in names do
    let av := (aEntries.find? (·.1 == name)).map Prod.snd |>.getD #[]
    let bv := (bEntries.find? (·.1 == name)).map Prod.snd |>.getD #[]
    let pair := Lean.ShareCommon.shareCommon (av, bv)
    let equal := ptrEq pair.1 pair.2
    let row := Json.mkObj [
      ("module", toJson mod),
      ("part", toJson partLabel),
      ("added_module", toJson isAdded),
      ("extension", toJson name.toString),
      ("reference_entries", toJson av.size),
      ("candidate_entries", toJson bv.size),
      ("equal", toJson equal)
    ]
    inventory := inventory.push row
    if !equal then changes := changes.push row
  return (changes, inventory)

unsafe def runWithPaths
    (ref cand : System.FilePath)
    (output : String)
    (mods : List String)
    (addedMods : List String := []) : IO UInt32 := do
  let mut changes := #[]
  let mut inventory := #[]
  let mut regions : Array CompactedRegion := #[]
  for mod in mods do
    let (refParts, ar) ← modulePartsAt ref mod
    let (candParts, br) ← modulePartsAt cand mod
    regions := regions ++ ar ++ br
    let labels := (refParts.map Prod.fst ++ candParts.map Prod.fst).toList.eraseDups
    for label in labels do
      let ra? := (refParts.find? (·.1 == label)).map Prod.snd
      let rb? := (candParts.find? (·.1 == label)).map Prod.snd
      let aEntries := (ra?.map (·.entries)).getD #[]
      let bEntries := (rb?.map (·.entries)).getD #[]
      let aConsts := (ra?.map (·.constants)).getD #[]
      let bConsts := (rb?.map (·.constants)).getD #[]
      let (c', i') := compareModulePart mod label aEntries bEntries aConsts bConsts false changes inventory
      changes := c'
      inventory := i'
  for mod in addedMods do
    let (candParts, br) ← modulePartsAt cand mod
    regions := regions ++ br
    for (label, rb) in candParts do
      let (c', i') := compareModulePart mod label #[] rb.entries #[] rb.constants true changes inventory
      changes := c'
      inventory := i'
  IO.FS.writeFile output <| (Json.mkObj [
    ("schema", toJson (1 : Nat)),
    ("comparison", toJson "Lean persisted extension structural equality; no candidate initialization"),
    ("changes", .arr changes), ("inventory", .arr inventory)
  ]).compress
  Runtime.forget regions
  return 0

private def splitAddedMods (args : List String) : List String × List String :=
  let rec go (xs : List String) (common added : List String) (inAdded : Bool) : List String × List String :=
    match xs with
    | [] => (common.reverse, added.reverse)
    | "--added" :: tail => go tail common added true
    | x :: tail =>
      if inAdded then go tail common (x :: added) true
      else go tail (x :: common) added false
  go args [] [] false

unsafe def run (args : List String) : IO UInt32 := do
  let ref :: cand :: output :: rest := args
    | throw <| IO.userError "usage: lean-eval-verifier env-check REF_LIB CAND_LIB OUTPUT MODULE... [--added MOD...]"
  let (mods, addedMods) := splitAddedMods rest
  runWithPaths ref cand output mods addedMods

end Verifier.EnvCheck
