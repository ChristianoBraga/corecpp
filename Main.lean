import CoreCpp

/-!
# Core C++ CLI

Supports `bare <file | ->`, which lexes, parses, transforms a Core C++ program
into Bare Core C++ (`B`), and prints the resulting concrete syntax to stdout.
Exits with code 0 on success and 1 on any lex, parse or transformation error.
-/

def readInput (path : String) : IO String := do
  if path == "-" then
    let stdin ← IO.getStdin
    stdin.readToEnd
  else
    IO.FS.readFile path

def usage : String :=
  "usage: corecpp bare <file | ->"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["bare", path] =>
    let src ←
      try readInput path
      catch e =>
        IO.eprintln s!"error: {e}"
        return 1
    match CoreCpp.parse src with
    | .error err =>
      IO.eprintln err
      return 1
    | .ok prog =>
      match CoreCpp.Transform.transform prog with
      | .error err =>
        IO.eprintln err
        return 1
      | .ok bareProg =>
        IO.println (CoreCpp.Bare.Pretty.print bareProg)
        return 0
  | _ =>
    IO.eprintln usage
    return 1
