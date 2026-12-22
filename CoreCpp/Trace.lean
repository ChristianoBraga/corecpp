import CoreCpp.Parser
import CoreCpp.Transform
import CoreCpp.Bare.Trace

/-!
# Source-form tracing for surface Core C++

Wires `CoreCpp.parse`, `CoreCpp.Transform.transformWithOrigins`, and
`CoreCpp.Bare.Trace.traceProgram` / `renderTrace` to trace surface Core C++
programs in source form.
-/

namespace CoreCpp.Trace

open CoreCpp

/-- Trace a parsed surface Core C++ program `p` under step budget `fuel`,
returning the outcome and board-style derivation tree. -/
def trace (fuel : Nat) (p : Program) : Bare.Trace.TraceProgRes :=
  match Transform.transformWithOrigins p with
  | .error msg => .staticError msg
  | .ok (bareProg, origins) => Bare.Trace.traceProgram fuel bareProg origins

/-- Lex, parse, transform with origins, type-check, and trace a surface Core C++
source string `src` under step budget `fuel`. -/
def traceSource (fuel : Nat) (src : String) : Bare.Trace.TraceProgRes :=
  match CoreCpp.parse src with
  | .error msg => .staticError msg
  | .ok prog => trace fuel prog

/-- Render a derivation tree in board style. -/
def render (root : Bare.Trace.TraceNode) (maxWidth : Nat := 100) : String :=
  Bare.Trace.renderTrace root maxWidth

end CoreCpp.Trace
