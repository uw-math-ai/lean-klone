/- Unified compiled CLI entrypoint for `lean-klone-verifier`. -/
import Verifier.Inspect
import Verifier.DefEq
import Verifier.Entailment
import Verifier.EnvCheck
import Verifier.Serve

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "inspect" :: rest => Verifier.Inspect.run rest
  | "defeq" :: rest => Verifier.DefEq.run rest
  | "entail" :: rest => Verifier.Entailment.run rest
  | "env-check" :: rest => Verifier.EnvCheck.run rest
  | "serve" :: rest => Verifier.Serve.run rest
  | _ =>
    IO.eprintln "usage: lean-klone-verifier <inspect|defeq|entail|env-check|serve> [ARGS...]"
    return 2
