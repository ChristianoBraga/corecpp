import CoreCpp

/-!
# Core C++ CLI

Supports:
* `bare <file | ->` — lex, parse, transform into Bare Core C++ (`B`), and print
  concrete syntax (optionally syntax-highlighted on TTY / `--color`; plain valid
  C++17 when piped or under `--no-color` / `--plain` / `NO_COLOR`).
* `check <file | ->` — lex, parse, and type check via `CoreCpp.Check.check`
  (or print the surface-level static derivation tree when `--trace` is passed).
* `check-trace <file | ->` (aliases `type-trace`, `ttrace`) — type check and
  print the board-style static semantics derivation in surface Core C++ source
  form (including partial derivations on static type errors).
* `run <file | ->` — lex, parse, type check, and evaluate via `CoreCpp.Eval.eval`
  (or print the dynamic derivation tree when `--trace` is passed).
* `trace <file | ->` (aliases `eval-trace`, `dtrace`) — evaluate and print the
  board-style dynamic semantics derivation in surface Core C++ source form
  (including derivations leading to trapped runtime errors / UB).

Exit codes:
* `bare` / `check` / `check-trace`: 0 on success, 1 on any lex, parse,
  transformation, or static error.
* `run` / `trace`: `(Int.emod v 256).toNat.toUInt32` on normal integer return `v`,
  134 on trapped runtime error (`err`), 1 on static/lex/parse/transform error,
  2 on out-of-fuel exhaustion.
-/

open CoreCpp.Bare.DerivRender

private inductive Command where
  | bare
  | check
  | checkTrace
  | run
  | trace
  deriving BEq

private inductive ColorMode where
  | auto
  | always
  | never
  deriving BEq

private structure CliConfig where
  cmd       : Option Command := none
  path      : Option String := none
  colorMode : ColorMode := .auto
  width     : Nat := 100
  fuel      : Nat := CoreCpp.Bare.Eval.defaultFuel
  fnFilter  : Option String := none
  wantTrace : Bool := false
  showHelp  : Bool := false

private def usageText : String :=
  String.intercalate "\n"
    [ "Core C++ — Formal Semantics Compiler, Type Checker & Tracer"
    , ""
    , "Usage:"
    , "  corecpp <command> [options] <file | ->"
    , ""
    , "Commands:"
    , "  bare          Transform to Bare Core C++ (B) and print concrete syntax"
    , "  check         Type check a Core C++ program (use --trace for derivation)"
    , "  check-trace   Type check and print the Core C++ static derivation tree"
    , "  run           Type check and evaluate a Core C++ program (use --trace for derivation)"
    , "  trace         Evaluate and print the Core C++ dynamic derivation tree"
    , ""
    , "Aliases:"
    , "  type-trace, ttrace   Alias for check-trace"
    , "  eval-trace, dtrace   Alias for trace"
    , ""
    , "Options:"
    , "  --color              Force ANSI color output"
    , "  --no-color, --plain  Disable ANSI color output (plain UTF-8)"
    , "  -w, --width <N>      Max derivation width in columns (default: 100)"
    , "  --fuel <N>           Evaluation step budget for run/trace (default: 10000000)"
    , "  --fn <name>          Filter check-trace output to bodies matching <name>"
    , "  --trace              Print derivation tree (modifier for check / run)"
    , "  -h, --help           Show this help message"
    , ""
    , "Color defaults:"
    , "  Enabled automatically on interactive terminals (TTY); disabled when piped"
    , "  or when the NO_COLOR environment variable is set."
    , ""
    , "Exit codes:"
    , "  bare, check, check-trace:"
    , "    0      Success"
    , "    1      Lex, parse, transformation, or static type error"
    , "  run, trace:"
    , "    0-255  Normal termination (main() return value mod 256)"
    , "    1      Lex, parse, transformation, or static type error"
    , "    2      Evaluation fuel exhausted"
    , "    134    Trapped runtime error / undefined behavior (err)"
    ]

private def parseCommand : String → Option Command
  | "bare" => some .bare
  | "check" => some .check
  | "check-trace" | "type-trace" | "ttrace" => some .checkTrace
  | "run" => some .run
  | "trace" | "eval-trace" | "dtrace" => some .trace
  | _ => none

private def parseNatArg (flag val : String) : Except String Nat :=
  match val.toNat? with
  | some n => .ok n
  | none => .error s!"invalid integer argument for {flag}: '{val}'"

private def parseArgs (args : List String) : Except String CliConfig :=
  go args {} false
where
  go : List String → CliConfig → Bool → Except String CliConfig
    | [], cfg, _ => .ok cfg
    | arg :: rest, cfg, afterDash =>
      if !afterDash then
        match arg with
        | "-h" | "--help" => .ok { cfg with showHelp := true }
        | "--" => go rest cfg true
        | "--color" => go rest { cfg with colorMode := .always } false
        | "--no-color" | "--plain" => go rest { cfg with colorMode := .never } false
        | "--trace" => go rest { cfg with wantTrace := true } false
        | "-w" | "--width" =>
          match rest with
          | v :: tl => do
            let n ← parseNatArg arg v
            if n < 20 then throw s!"{arg} must be at least 20 columns"
            go tl { cfg with width := n } false
          | [] => throw s!"missing value for {arg}"
        | "--fuel" =>
          match rest with
          | v :: tl => do
            let n ← parseNatArg arg v
            go tl { cfg with fuel := n } false
          | [] => throw s!"missing value for {arg}"
        | "--fn" =>
          match rest with
          | v :: tl => go tl { cfg with fnFilter := some v } false
          | [] => throw s!"missing value for {arg}"
        | _ =>
          if arg.startsWith "-" && arg != "-" then
            throw s!"unknown option '{arg}' (run 'corecpp --help' for usage)"
          else if cfg.cmd.isNone then
            match parseCommand arg with
            | some c => go rest { cfg with cmd := some c } false
            | none => throw s!"unknown command '{arg}' (run 'corecpp --help' for usage)"
          else if cfg.path.isNone then
            go rest { cfg with path := some arg } false
          else
            throw s!"unexpected extra argument '{arg}'"
      else
        if cfg.path.isNone then
          go rest { cfg with path := some arg } true
        else
          throw s!"unexpected extra argument '{arg}'"

private def resolveColor (mode : ColorMode) (stream : IO.FS.Stream) : IO Bool := do
  match mode with
  | .always => return true
  | .never => return false
  | .auto =>
    match ← IO.getEnv "NO_COLOR" with
    | some v => if !v.isEmpty then return false
    | none => pure ()
    match ← IO.getEnv "TERM" with
    | some "dumb" => return false
    | _ => pure ()
    match ← IO.getEnv "CLICOLOR_FORCE" with
    | some v => if !v.isEmpty && v != "0" then return true
    | none => pure ()
    stream.isTty

private def readInput (path : String) : IO String := do
  if path == "-" then
    let stdin ← IO.getStdin
    stdin.readToEnd
  else
    IO.FS.readFile path

private def readAndParse (path : String) (errOpts : RenderOpts) : IO (Option CoreCpp.Program) := do
  let src ←
    try readInput path
    catch e =>
      IO.eprintln (renderDiagnosticPanel "I/O error" [("path", path), ("reason", toString e)] errOpts)
      return none
  match CoreCpp.parse src with
  | .error err =>
    IO.eprintln (renderDiagnosticPanel "Syntax error" [("reason", err)] errOpts)
    return none
  | .ok prog =>
    return some prog

private def outcomeExitCode (o : CoreCpp.Bare.Dynamic.Outcome) (errOpts : RenderOpts)
    (structured : Bool := true) : IO UInt32 := do
  match o with
  | .res (.val (.int v)) =>
    return (Int.emod v 256).toNat.toUInt32
  | .res _ =>
    IO.eprintln (renderDiagnosticPanel "Internal error"
      [("reason", "main() returned a non-integer result")] errOpts)
    return 1
  | .err ε =>
    if structured then
      IO.eprintln (CoreCpp.Trace.renderRuntimeError ε errOpts)
    else
      IO.eprintln (CoreCpp.Bare.Eval.ErrKind.describe ε)
    return 134

private def runCheckTrace (prog : CoreCpp.Program) (fnFilter? : Option String)
    (outOpts errOpts : RenderOpts) : IO UInt32 := do
  match CoreCpp.StaticTrace.trace prog with
  | .ok _ tree smeta =>
    match fnFilter? with
    | none =>
      IO.println (CoreCpp.StaticTrace.renderWith tree smeta outOpts)
      return 0
    | some pat =>
      let matched := CoreCpp.Bare.StaticTrace.filterBodies tree pat
      if matched.isEmpty then
        let avail := ", ".intercalate (CoreCpp.Bare.StaticTrace.bodyHeaders tree)
        IO.eprintln (renderDiagnosticPanel "Filter matched no functions or methods"
          [("filter", pat), ("available", avail)] errOpts)
        return 1
      else
        IO.println (CoreCpp.Bare.StaticTrace.renderFilteredBodies matched smeta outOpts)
        return 0
  | .staticError fail tree? smeta =>
    let roots := match tree? with
      | none => []
      | some tree =>
        match fnFilter? with
        | none => [tree]
        | some pat =>
          let matched := CoreCpp.Bare.StaticTrace.filterBodies tree pat
          if matched.isEmpty then [tree] else matched
    if !roots.isEmpty then
      IO.println (CoreCpp.Bare.StaticTrace.renderFilteredBodies roots smeta outOpts)
      (← IO.getStdout).flush
      IO.eprintln ""
    IO.eprintln (CoreCpp.StaticTrace.renderError fail roots errOpts)
    return 1

def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error msg =>
      let errColor ← resolveColor .auto stderr
      IO.eprintln (renderDiagnosticPanel "CLI error" [("reason", msg)] { color := errColor })
      return 1
  if cfg.showHelp then
    IO.println usageText
    return 0
  let outColor ← resolveColor cfg.colorMode stdout
  let errColor ← resolveColor cfg.colorMode stderr
  let outOpts : RenderOpts := { maxWidth := cfg.width, color := outColor }
  let errOpts : RenderOpts := { maxWidth := cfg.width, color := errColor }
  let some rawCmd := cfg.cmd
    | IO.eprintln usageText; return 1
  let cmd := match rawCmd, cfg.wantTrace with
    | .check, true => Command.checkTrace
    | .run, true => Command.trace
    | c, _ => c
  let some path := cfg.path
    | IO.eprintln (renderDiagnosticPanel "CLI error"
        [("reason", "missing input file path (pass a file path or '-' for stdin)")] errOpts)
      return 1
  match ← readAndParse path errOpts with
  | none => return 1
  | some prog =>
    match cmd with
    | .bare =>
      match CoreCpp.Transform.transform prog with
      | .error err =>
        IO.eprintln (renderDiagnosticPanel "Transformation error" [("reason", err)] errOpts)
        return 1
      | .ok bareProg =>
        let rendered := CoreCpp.Bare.Pretty.print bareProg
        IO.println (highlightBare rendered outColor)
        return 0
    | .check =>
      match CoreCpp.Check.check prog with
      | .error err =>
        IO.eprintln (renderDiagnosticPanel "Static type error" [("reason", err)] errOpts)
        return 1
      | .ok _ =>
        let okMsg := StyledLine.render outColor [Span.result "well typed"]
        IO.println okMsg
        return 0
    | .checkTrace =>
      runCheckTrace prog cfg.fnFilter outOpts errOpts
    | .run =>
      match CoreCpp.Eval.eval cfg.fuel prog with
      | .ok o => outcomeExitCode o errOpts (structured := false)
      | .staticError err =>
        IO.eprintln (renderDiagnosticPanel "Static type error" [("reason", err)] errOpts)
        return 1
      | .outOfFuel =>
        IO.eprintln (renderDiagnosticPanel "Fuel exhausted"
          [("reason", s!"execution exceeded fuel limit ({cfg.fuel} steps)")] errOpts)
        return 2
      | .stuck msg =>
        IO.eprintln (renderDiagnosticPanel "Internal error (stuck)" [("reason", msg)] errOpts)
        return 1
    | .trace =>
      match CoreCpp.Trace.trace cfg.fuel prog with
      | .ok o tree =>
        IO.println (CoreCpp.Trace.renderWith tree outOpts)
        stdout.flush
        if match o with | .err _ => true | _ => false then
          IO.eprintln ""
        outcomeExitCode o errOpts (structured := true)
      | .staticError _ =>
        -- Show the failing static context clearly when tracing an ill-typed program
        runCheckTrace prog cfg.fnFilter outOpts errOpts
      | .outOfFuel =>
        IO.eprintln (renderDiagnosticPanel "Fuel exhausted"
          [("reason", s!"execution exceeded fuel limit ({cfg.fuel} steps)")] errOpts)
        return 2
      | .stuck msg =>
        IO.eprintln (renderDiagnosticPanel "Internal error (stuck)" [("reason", msg)] errOpts)
        return 1
