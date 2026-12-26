/- Persistent JSON-lines RPC worker for `lean-eval-verifier serve`.
   Keeps imported `Environment`s behind explicit `env_id` handles with `env.unload`
   so one process serves inspect -> defeq -> entail -> env.check without repeated
   `.olean` mmaps or holding multiple Mathlib environments simultaneously. -/
import Lean
import Verifier.Common
import Verifier.Protocol
import Verifier.Inspect
import Verifier.DefEq
import Verifier.Entailment
import Verifier.EnvCheck

namespace Verifier.Serve
open Lean Verifier Verifier.Protocol

private structure CachedEnv where
  env : Environment
  modules : List String
  leanPaths : List System.FilePath

private structure ServerState where
  nextId : Nat := 1
  envs : Std.HashMap Nat CachedEnv := {}

private def setSearchPaths (sysroot : System.FilePath) (paths : List System.FilePath) : IO Unit := do
  searchPathRef.set (paths ++ [sysroot / "lib" / "lean"])

private unsafe def handleRequest
    (sysroot : System.FilePath)
    (state : ServerState)
    (req : RpcRequest) : IO (ServerState × RpcResponse × Bool) := do
  let t0 ← IO.monoMsNow
  match req.cmd with
  | "ping" =>
    return (state, okResponse req.id (Json.mkObj [
      ("pong", toJson true),
      ("loaded_envs", toJson state.envs.size)
    ]), false)

  | "quit" =>
    return ({ nextId := state.nextId, envs := {} }, okResponse req.id (Json.mkObj [
      ("bye", toJson true)
    ]), true)

  | "env.load" =>
    match fromJson? (α := EnvLoadParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      let paths := p.leanPaths.map System.FilePath.mk
      setSearchPaths sysroot paths
      let env ← importModulesSafe p.modules (importAll := p.importAll) (preferServer := p.preferServer)
      let envId := state.nextId
      let nextState : ServerState := {
        nextId := envId + 1
        envs := state.envs.insert envId { env, modules := p.modules, leanPaths := paths }
      }
      let dt := (← IO.monoMsNow) - t0
      return (nextState, okResponse req.id (Json.mkObj [
        ("env_id", toJson envId),
        ("module_count", toJson p.modules.length),
        ("wall_ms", toJson dt)
      ]), false)

  | "env.unload" =>
    match fromJson? (α := EnvUnloadParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      let existed := state.envs.contains p.envId
      let nextState : ServerState := { state with envs := state.envs.erase p.envId }
      return (nextState, okResponse req.id (Json.mkObj [
        ("unloaded", toJson p.envId),
        ("existed", toJson existed),
        ("remaining_envs", toJson nextState.envs.size)
      ]), false)

  | "inspect" =>
    match fromJson? (α := InspectParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      match state.envs[p.envId]? with
      | none => return (state, errResponse req.id "unknown_env" s!"unknown env_id: {p.envId}", false)
      | some cached =>
        setSearchPaths sysroot cached.leanPaths
        let mods := if p.modules.isEmpty then cached.modules else p.modules
        Verifier.Inspect.runWithEnv cached.env p.mode p.outputFile mods (skipReplay := p.skipReplay)
        let dt := (← IO.monoMsNow) - t0
        return (state, okResponse req.id (Json.mkObj [
          ("output_file", toJson p.outputFile),
          ("wall_ms", toJson dt)
        ]), false)

  | "defeq" =>
    match fromJson? (α := DefEqParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      match state.envs[p.envId]? with
      | none => return (state, errResponse req.id "unknown_env" s!"unknown env_id: {p.envId}", false)
      | some cached =>
        Verifier.DefEq.runWithEnv cached.env p.requestFile p.outputFile
        let dt := (← IO.monoMsNow) - t0
        return (state, okResponse req.id (Json.mkObj [
          ("output_file", toJson p.outputFile),
          ("wall_ms", toJson dt)
        ]), false)

  | "entail" =>
    match fromJson? (α := EntailParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      match state.envs[p.envId]? with
      | none => return (state, errResponse req.id "unknown_env" s!"unknown env_id: {p.envId}", false)
      | some cached =>
        Verifier.Entailment.runWithEnv cached.env p.requestFile p.outputFile
        let dt := (← IO.monoMsNow) - t0
        return (state, okResponse req.id (Json.mkObj [
          ("output_file", toJson p.outputFile),
          ("wall_ms", toJson dt)
        ]), false)

  | "env.check" =>
    match fromJson? (α := EnvCheckParams) req.params with
    | .error msg => return (state, errResponse req.id "invalid_params" msg, false)
    | .ok p =>
      discard <| Verifier.EnvCheck.runWithPaths p.refLib p.candLib p.outputFile p.modules p.addedModules
      let dt := (← IO.monoMsNow) - t0
      return (state, okResponse req.id (Json.mkObj [
        ("output_file", toJson p.outputFile),
        ("wall_ms", toJson dt)
      ]), false)

  | other =>
    return (state, errResponse req.id "unknown_cmd" s!"unknown verifier command: {other}", false)

unsafe def run (_args : List String) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state : ServerState := {}
  while true do
    let line ← stdin.getLine
    if line.isEmpty then
      break
    if line.toList.all Char.isWhitespace then
      continue
    let resp ← match Json.parse line with
      | .error msg =>
        pure (errResponse none "parse_error" msg, false)
      | .ok j =>
        match fromJson? (α := RpcRequest) j with
        | .error msg =>
          let id? := (j.getObjValAs? Nat "id").toOption
          pure (errResponse id? "invalid_request" msg, false)
        | .ok req =>
          try
            let (nextState, response, shouldQuit) ← handleRequest sysroot state req
            state := nextState
            pure (response, shouldQuit)
          catch ex =>
            pure (errResponse req.id "internal_error" (toString ex), false)
    stdout.putStrLn (toJson resp.1).compress
    stdout.flush
    if resp.2 then
      break
  return 0

end Verifier.Serve
