/- Unified compiled CLI entrypoint for `lean-eval-verifier`. -/
import Verifier.Inspect
import Verifier.DefEq
import Verifier.Entailment
import Verifier.EnvCheck
import Verifier.Leak
import Verifier.PerDecl
import Verifier.Serve

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "inspect" :: rest => Verifier.Inspect.run rest
  | "defeq" :: rest => Verifier.DefEq.run rest
  | "entail" :: rest => Verifier.Entailment.run rest
  | "env-check" :: rest => Verifier.EnvCheck.run rest
  | "leak" :: rest => Verifier.Leak.run rest
  | "per-decl" :: rest => Verifier.PerDecl.run rest
  | "serve" :: rest => Verifier.Serve.run rest
  | _ =>
    IO.eprintln "usage: lean-eval-verifier <inspect|defeq|entail|env-check|leak|per-decl|serve> [ARGS...]"
    return 2
