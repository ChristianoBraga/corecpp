import CoreCpp.Parser
import CoreCpp.Transform
import CoreCpp.Bare.Check

set_option doc.verso true

/-!
# Executable type checker for Core C++

Algorithmic interpreter of the Core C++ relational static semantics
({lit}`CoreCpp.Static.ProgCheck`). Transforms a surface Core C++ abstract
syntax tree into Bare Core C++ via {name}`CoreCpp.Transform.transform` and runs
{name}`CoreCpp.Bare.Check.check`, synthesizing the static resolution map
$`\Delta` directly.

Soundness and completeness with respect to {lit}`CoreCpp.Static.ProgCheck` are
proved in {lit}`CoreCpp.CheckSound` and {lit}`CoreCpp.CheckComplete`.
-/

namespace CoreCpp.Check

open CoreCpp

/-- Type check a parsed Core C++ program {lean}`p`, transforming it into Bare
Core C++ and returning its static resolution map $`\Delta` on success. -/
def check (p : Program) : Except String Bare.Delta := do
  let bareProg ← Transform.transform p
  Bare.Check.check bareProg

/-- Lex, parse and type check a Core C++ source string {lean}`src`, returning
its static resolution map $`\Delta` on success. -/
def checkSource (src : String) : Except String Bare.Delta := do
  let prog ← CoreCpp.parse src
  check prog

end CoreCpp.Check
