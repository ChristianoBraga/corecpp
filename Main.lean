import CoreCpp

/-!
# Core C++ CLI

Supports:
* `bare <file | ->` — lex, parse, transform into Bare Core C++ (`B`), and print concrete syntax.
* `check <file | ->` — lex, parse, transform into `B`, and type check via `CoreCpp.Bare.Check.check`.

Exits with code 0 on success and 1 on any lex, parse, transformation or static error.
-/

def readInput (path : String) : IO String := do
  if path == "-" then
    let stdin ← IO.getStdin
    stdin.readToEnd
  else
    IO.FS.readFile path

def usage : String :=
  "usage: corecpp [bare|check] <file | ->"

def parseAndTransform (path : String) : IO (Option CoreCpp.Bare.Program) := do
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
    match CoreCpp.Transform.transform prog with
    | .error err =>
      IO.eprintln err
      return none
    | .ok bareProg =>
      return some bareProg

def main (args : List String) : IO UInt32 := do
  match args with
  | ["bare", path] =>
    match ← parseAndTransform path with
    | none => return 1
    | some bareProg =>
      IO.println (CoreCpp.Bare.Pretty.print bareProg)
      return 0
  | ["check", path] =>
    match ← parseAndTransform path with
    | none => return 1
    | some bareProg =>
      match CoreCpp.Bare.Check.check bareProg with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok _ =>
        IO.println "well typed"
        return 0
  | _ =>
    IO.eprintln usage
    return 1
