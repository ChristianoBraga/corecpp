import CoreCpp.Parser
import CoreCpp.Transform
import CoreCpp.Bare.StaticTrace

/-!
# Source-form static derivation tracing for surface Core C++

Wires `CoreCpp.parse`, `CoreCpp.Transform.transformWithOrigins`, and
`CoreCpp.Bare.StaticTrace` to produce board-style static semantics derivation
trees in surface Core C++ source form.
-/

namespace CoreCpp.StaticTrace

open CoreCpp
open CoreCpp.Bare.StaticTrace
open CoreCpp.Bare.DerivRender

/-- Trace static type checking of a parsed surface Core C++ program `p`,
returning a source-form static derivation tree (or a partial derivation tree
up to the exact failing judgment on static type error). -/
def trace (p : Program) : StaticTraceRes :=
  match Transform.transformWithOrigins p with
  | .error msg =>
    .staticError
      { whereIn := "transformation", rule := "Tr-Err", message := msg }
      none {}
  | .ok (bareProg, origins) =>
    Bare.StaticTrace.traceProgram bareProg origins

/-- Lex, parse, transform with origins, and trace static type checking of a
surface Core C++ source string `src`. -/
def traceSource (src : String) : StaticTraceRes :=
  match CoreCpp.parse src with
  | .error msg =>
    .staticError
      { whereIn := "parser", rule := "Parse-Err", message := msg }
      none {}
  | .ok prog => trace prog

/-- Render a static derivation tree in board style (plain UTF-8 by default). -/
def render (root : StaticNode) (smeta : StaticMeta := {}) (maxWidth : Nat := 100) : String :=
  renderStaticTrace root smeta { maxWidth, color := false }

/-- Render a static derivation tree with explicit `RenderOpts` (width & color). -/
def renderWith (root : StaticNode) (smeta : StaticMeta := {}) (opts : RenderOpts := {}) : String :=
  renderStaticTrace root smeta opts

/-- Render a structured static error diagnostic panel. -/
def renderError (fail : StaticFailInfo) (roots : List StaticNode := [])
    (opts : RenderOpts := {}) : String :=
  renderFailPanel fail roots opts

end CoreCpp.StaticTrace
