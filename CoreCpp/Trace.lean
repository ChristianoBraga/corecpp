import CoreCpp.Parser
import CoreCpp.Transform
import CoreCpp.Bare.Trace

/-!
# Source-form dynamic derivation tracing for surface Core C++

Wires `CoreCpp.parse`, `CoreCpp.Transform.transformWithOrigins`, and
`CoreCpp.Bare.Trace.traceProgram` / `renderTraceWith` to trace surface Core C++
programs in source form.
-/

namespace CoreCpp.Trace

open CoreCpp
open CoreCpp.Bare.DerivRender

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

/-- Render a dynamic derivation tree in plain UTF-8 board style. -/
def render (root : Bare.Trace.TraceNode) (maxWidth : Nat := 100) : String :=
  Bare.Trace.renderTrace root maxWidth

/-- Render a dynamic derivation tree with explicit `RenderOpts` (width & color). -/
def renderWith (root : Bare.Trace.TraceNode) (opts : RenderOpts := {}) : String :=
  Bare.Trace.renderTraceWith root opts

/-- Render a structured runtime error / UB diagnostic panel. -/
def renderRuntimeError (ε : Bare.Dynamic.ErrKind) (opts : RenderOpts := {}) : String :=
  Bare.Trace.renderRuntimeErrorPanel ε opts

end CoreCpp.Trace
