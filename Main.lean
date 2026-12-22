import CoreCpp

/-!
# Core C++ CLI

Supports:
* `bare <file | ->` — lex, parse, transform into Bare Core C++ (`B`), and print concrete syntax.
* `check <file | ->` — lex, parse, and type check via `CoreCpp.Check.check`.
* `run <file | ->` — lex, parse, type check, and evaluate via `CoreCpp.Eval.eval`.
* `trace <file | ->` — lex, parse, type check, evaluate, and print the board-style
  derivation in surface Core C++ source form via `CoreCpp.Trace.trace`.

Exit codes:
* `bare` / `check`: 0 on success, 1 on any lex, parse, transformation, or static error.
* `run` / `trace`: `(Int.emod v 256).toNat.toUInt32` on normal integer return `v`,
  134 on trapped runtime error (`err ε`), 1 on static/lex/parse/transform error,
  2 on out-of-fuel exhaustion.
-/

def readInput (path : String) : IO String := do
  if path == "-" then
    let stdin ← IO.getStdin
    stdin.readToEnd
  else
    IO.FS.readFile path

def usage : String :=
  "usage: corecpp [bare|check|run|trace] <file | ->"

def readAndParse (path : String) : IO (Option CoreCpp.Program) := do
  let src ←
    try readInput path
    catch e =>
      IO.eprintln s!"error: {e}"
      return none
  match CoreCpp.parse src with
  | .error err =>
    IO.eprintln err
    return none
  | .ok prog =>
    return some prog

def outcomeExitCode (o : CoreCpp.Bare.Dynamic.Outcome) : IO UInt32 := do
  match o with
  | .res (.val (.int v)) =>
    return (Int.emod v 256).toNat.toUInt32
  | .res _ =>
    IO.eprintln "internal error: main() returned a non-integer result"
    return 1
  | .err ε =>
    IO.eprintln (CoreCpp.Bare.Eval.ErrKind.describe ε)
    return 134

def main (args : List String) : IO UInt32 := do
  match args with
  | ["bare", path] =>
    match ← readAndParse path with
    | none => return 1
    | some prog =>
      match CoreCpp.Transform.transform prog with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok bareProg =>
        IO.println (CoreCpp.Bare.Pretty.print bareProg)
        return 0
  | ["check", path] =>
    match ← readAndParse path with
    | none => return 1
    | some prog =>
      match CoreCpp.Check.check prog with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok _ =>
        IO.println "well typed"
        return 0
  | ["run", path] =>
    match ← readAndParse path with
    | none => return 1
    | some prog =>
      match CoreCpp.Eval.eval CoreCpp.Bare.Eval.defaultFuel prog with
      | .ok o => outcomeExitCode o
      | .staticError err =>
        IO.eprintln err
        return 1
      | .outOfFuel =>
        IO.eprintln s!"runtime error: execution exceeded fuel limit ({CoreCpp.Bare.Eval.defaultFuel} steps)"
        return 2
      | .stuck msg =>
        IO.eprintln s!"internal error (stuck): {msg}"
        return 1
  | ["trace", path] =>
    match ← readAndParse path with
    | none => return 1
    | some prog =>
      match CoreCpp.Trace.trace CoreCpp.Bare.Eval.defaultFuel prog with
      | .ok o tree =>
        IO.println (CoreCpp.Trace.render tree)
        outcomeExitCode o
      | .staticError err =>
        IO.eprintln err
        return 1
      | .outOfFuel =>
        IO.eprintln s!"runtime error: execution exceeded fuel limit ({CoreCpp.Bare.Eval.defaultFuel} steps)"
        return 2
      | .stuck msg =>
        IO.eprintln s!"internal error (stuck): {msg}"
        return 1
  | _ =>
    IO.eprintln usage
    return 1
