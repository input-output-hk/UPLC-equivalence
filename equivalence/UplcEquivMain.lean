import Equivalence.Cli

open Equivalence.Cli

def main (args : List String) : IO UInt32 := do
  let started ← IO.monoMsNow
  let parsed := parse {} args
  if args.isEmpty || parsed.toOption.any (·.help) then
    IO.println usage
    return 0
  else
    let config := parsed.toOption.getD { json := args.contains "--json" }
    let result ← try
      match parsed with
      | .error error => pure (.ok (Equivalence.Checker.report "error" error))
      | .ok c => if c.worker then Except.ok <$> run c else supervise args c
    catch error => pure (.ok (Equivalence.Checker.report "error" error.toString))
    match result with
    | .error code => return code
    | .ok report =>
      printReport config.json report config.verbose ((← IO.monoMsNow) - started)
      return exitCode report
