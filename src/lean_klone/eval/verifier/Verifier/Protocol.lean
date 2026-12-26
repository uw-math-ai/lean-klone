/- Typed JSON-lines RPC protocol for persistent `lean-eval-verifier serve` sessions.
   Single source of truth for request/response schemas (mirrored in `verifier_client.py`). -/
import Lean

namespace Verifier.Protocol
open Lean

structure EnvLoadParams where
  modules : List String
  leanPaths : List String := []
  importAll : Bool := true
  preferServer : Bool := true

structure EnvUnloadParams where
  envId : Nat

structure InspectParams where
  envId : Nat
  mode : String := "export"
  outputFile : String
  modules : List String := []
  skipReplay : Bool := false

structure DefEqParams where
  envId : Nat
  requestFile : String
  outputFile : String

structure EntailParams where
  envId : Nat
  requestFile : String
  outputFile : String

structure EnvCheckParams where
  refLib : String
  candLib : String
  outputFile : String
  modules : List String
  addedModules : List String := []

structure RpcRequest where
  id : Option Nat := none
  cmd : String
  params : Json := Json.mkObj []

structure RpcError where
  code : String
  message : String

structure RpcResponse where
  id : Option Nat := none
  ok : Bool
  result : Option Json := none
  error : Option RpcError := none

private def getOptBool (j : Json) (key : String) (defaultVal : Bool) : Except String Bool := do
  match j.getObjVal? key with
  | .error _ => return defaultVal
  | .ok .null => return defaultVal
  | .ok v => fromJson? v

private def getOptString (j : Json) (key : String) (defaultVal : String) : Except String String := do
  match j.getObjVal? key with
  | .error _ => return defaultVal
  | .ok .null => return defaultVal
  | .ok v => fromJson? v

private def getOptStringList (j : Json) (key : String) : Except String (List String) := do
  match j.getObjVal? key with
  | .error _ => return []
  | .ok .null => return []
  | .ok v => fromJson? v

instance : FromJson EnvLoadParams where
  fromJson? j := do
    let modules : List String ← j.getObjValAs? (List String) "modules"
    let leanPaths ← getOptStringList j "lean_paths"
    let importAll ← getOptBool j "import_all" true
    let preferServer ← getOptBool j "prefer_server" true
    return { modules, leanPaths, importAll, preferServer }

instance : FromJson EnvUnloadParams where
  fromJson? j := do
    let envId : Nat ← j.getObjValAs? Nat "env_id"
    return { envId }

instance : FromJson InspectParams where
  fromJson? j := do
    let envId : Nat ← j.getObjValAs? Nat "env_id"
    let outputFile : String ← j.getObjValAs? String "output_file"
    let modules ← getOptStringList j "modules"
    let mode ← getOptString j "mode" "export"
    let skipReplay ← getOptBool j "skip_replay" false
    return { envId, mode, outputFile, modules, skipReplay }

instance : FromJson DefEqParams where
  fromJson? j := do
    let envId : Nat ← j.getObjValAs? Nat "env_id"
    let requestFile : String ← j.getObjValAs? String "request_file"
    let outputFile : String ← j.getObjValAs? String "output_file"
    return { envId, requestFile, outputFile }

instance : FromJson EntailParams where
  fromJson? j := do
    let envId : Nat ← j.getObjValAs? Nat "env_id"
    let requestFile : String ← j.getObjValAs? String "request_file"
    let outputFile : String ← j.getObjValAs? String "output_file"
    return { envId, requestFile, outputFile }

instance : FromJson EnvCheckParams where
  fromJson? j := do
    let refLib : String ← j.getObjValAs? String "ref_lib"
    let candLib : String ← j.getObjValAs? String "cand_lib"
    let outputFile : String ← j.getObjValAs? String "output_file"
    let modules : List String ← j.getObjValAs? (List String) "modules"
    let addedModules ← getOptStringList j "added_modules"
    return { refLib, candLib, outputFile, modules, addedModules }

instance : FromJson RpcRequest where
  fromJson? j := do
    let cmd : String ← j.getObjValAs? String "cmd"
    let id : Option Nat := (j.getObjValAs? Nat "id").toOption
    let params : Json := (j.getObjVal? "params").toOption.getD (Json.mkObj [])
    return { id, cmd, params }

instance : ToJson RpcError where
  toJson e := Json.mkObj [("code", toJson e.code), ("message", toJson e.message)]

instance : ToJson RpcResponse where
  toJson r :=
    let base : List (String × Json) := [
      ("id", match r.id with | some n => toJson n | none => Json.null),
      ("ok", toJson r.ok)
    ]
    let withRes := match r.result with
      | some v => base ++ [("result", v)]
      | none => base
    let withErr := match r.error with
      | some e => withRes ++ [("error", toJson e)]
      | none => withRes
    Json.mkObj withErr

def okResponse (id : Option Nat) (result : Json) : RpcResponse :=
  { id, ok := true, result := some result }

def errResponse (id : Option Nat) (code message : String) : RpcResponse :=
  { id, ok := false, error := some { code, message } }

end Verifier.Protocol
