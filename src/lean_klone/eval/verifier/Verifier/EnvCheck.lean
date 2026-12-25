/- Core-only persisted extension & compiled macro structural equality checker. -/
import Lean

namespace Verifier.EnvCheck
open Lean

private unsafe def moduleAt (root : System.FilePath) (mod : String) : IO (ModuleData × Array CompactedRegion) := do
  let file := root / (mod.replace "." "/" ++ ".olean")
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName file
    if ← f.pathExists then files := files.push f
  let parts ← readModuleDataParts files
  let some (part, _) := parts.back? | throw <| IO.userError s!"No module data for {mod}"
  return (part, parts.map Prod.snd)

unsafe def run (args : List String) : IO UInt32 := do
  let ref :: cand :: output :: mods := args
    | throw <| IO.userError "usage: lean-klone-verifier env-check REF_LIB CAND_LIB OUTPUT MODULE..."
  let mut changes := #[]
  let mut inventory := #[]
  let mut regions : Array CompactedRegion := #[]
  for mod in mods do
    let (ra, ar) ← moduleAt ref mod
    let (rb, br) ← moduleAt cand mod
    regions := regions ++ ar ++ br
    let a := ra.entries
    let b := rb.entries
    let relevant := fun (ci : ConstantInfo) =>
      [``Lean.Macro, ``Lean.ParserDescr, ``Lean.PrettyPrinter.Unexpander].contains
        (match ci.type.getAppFn with | .const n _ => n | _ => .anonymous)
    let ac := ra.constants.filter relevant
    let bc := rb.constants.filter relevant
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
        ("extension", toJson "compiled_macro_definitions"),
        ("declaration", toJson n.toString),
        ("equal", toJson false),
        ("reason", toJson "compiled local/global parser or macro declaration changed")
      ]

    let names := (a.map Prod.fst ++ b.map Prod.fst).toList.eraseDups
    for name in names do
      let av := (a.find? (·.1 == name)).map Prod.snd |>.getD #[]
      let bv := (b.find? (·.1 == name)).map Prod.snd |>.getD #[]
      let pair := Lean.ShareCommon.shareCommon (av, bv)
      let equal := ptrEq pair.1 pair.2
      let row := Json.mkObj [
        ("module", toJson mod), ("extension", toJson name.toString),
        ("reference_entries", toJson av.size), ("candidate_entries", toJson bv.size),
        ("equal", toJson equal)
      ]
      inventory := inventory.push row
      if !equal then changes := changes.push row
  IO.FS.writeFile output <| (Json.mkObj [
    ("schema", toJson (1 : Nat)),
    ("comparison", toJson "Lean persisted extension structural equality; no candidate initialization"),
    ("changes", .arr changes), ("inventory", .arr inventory)
  ]).compress
  Runtime.forget regions
  return 0

end Verifier.EnvCheck
