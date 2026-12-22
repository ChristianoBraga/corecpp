import CoreCpp

/-!
# Tests for Core C++ surface-level static/dynamic derivations, B highlighting,
and ANSI/plain rendering

Covers:
1. B representation output (`Bare.Pretty.print` + `DerivRender.highlightBare`)
   and exact `stripAnsi` character preservation.
2. Core C++ surface-level static derivations collapsing all desugared forms
   via `StaticTraceAdmissible` (`T-If`, `T-For`, `T-Arrow`, `T-ArrowCall`,
   `T-ArrowCall-Virtual`, `T-MemberField`, `T-MemberCall`, `writtenTy`,
   templates, operator overloading, zero synthetic `::`).
3. 100% agreement between `CoreCpp.StaticTrace.traceSource` and
   `CoreCpp.Check.checkSource` across all 40 `examples/*.cpp`.
4. Partial static derivations and C++17 diagnostics on static type errors
   (`type_error.cpp`, `overload_ambiguous.cpp`, `for`-condition error,
   private arrow access, declaration well-formedness error).
5. Dynamic trace UI/UX polish: clean `err(divByZero)` without Lean internal
   module prefixes, clean `main()` without `()()`, virtual arrow dispatch
   `(ArrowCall-Virtual)`, and structured runtime error panels.
6. ANSI/plain rendering invariant (`stripAnsi colored == plain` and zero `\x1b`
   in plain output) across static traces, dynamic traces, error panels, and
   highlighted B code.
7. Body filtering (`StaticTrace.filterBodies`) for `--fn`.

Run from the repository root with `lake env lean tests/StaticTraceTest.lean`.
-/

namespace StaticTraceTest

open CoreCpp
open CoreCpp.Bare.DerivRender
open CoreCpp.Bare.StaticTrace

def contains (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def assertContains (tag text needle : String) : IO Unit := do
  if !contains text needle then
    throw (IO.userError s!"FAIL [{tag}]: expected '{needle}' in output:\n{text}")

def assertNotContains (tag text needle : String) : IO Unit := do
  if contains text needle then
    throw (IO.userError s!"FAIL [{tag}]: unexpected artifact '{needle}' in output:\n{text}")

def assertEq (tag actual expected : String) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"FAIL [{tag}]: mismatch\n--- ACTUAL ---\n{actual}\n--- EXPECTED ---\n{expected}")

def staticTracePlain (tag src : String) (maxWidth : Nat := 100) : IO (StaticNode × StaticMeta × String) := do
  match CoreCpp.StaticTrace.traceSource src with
  | .ok _ tree smeta =>
    return (tree, smeta, CoreCpp.StaticTrace.renderWith tree smeta { maxWidth, color := false })
  | .staticError fail _ _ =>
    throw (IO.userError s!"FAIL [{tag}]: unexpected static error: {fail.message}")

def staticTraceErrPlain (tag src : String) : IO (StaticFailInfo × String × String) := do
  match CoreCpp.StaticTrace.traceSource src with
  | .ok .. =>
    throw (IO.userError s!"FAIL [{tag}]: expected static error, got ok")
  | .staticError fail tree? smeta =>
    let roots := match tree? with | some t => [t] | none => []
    let deriv := match tree? with
      | some t => CoreCpp.StaticTrace.renderWith t smeta { color := false }
      | none => ""
    let panel := CoreCpp.StaticTrace.renderError fail roots { color := false }
    return (fail, deriv, panel)

def allExamples : List String :=
  [ "examples/assignment_order.cpp"
  , "examples/auto_instantiation.cpp"
  , "examples/call_order.cpp"
  , "examples/class_counter.cpp"
  , "examples/default_fields.cpp"
  , "examples/delete_nonvirtual.cpp"
  , "examples/destructor_order.cpp"
  , "examples/division_by_zero.cpp"
  , "examples/double_delete.cpp"
  , "examples/factorial.cpp"
  , "examples/fib.cpp"
  , "examples/linked_list.cpp"
  , "examples/namespace_template.cpp"
  , "examples/null_dereference.cpp"
  , "examples/operator_index.cpp"
  , "examples/operator_plus.cpp"
  , "examples/out_of_bounds.cpp"
  , "examples/overflow.cpp"
  , "examples/overload_ambiguous.cpp"
  , "examples/overload_functions.cpp"
  , "examples/override_chain.cpp"
  , "examples/pointer_equality.cpp"
  , "examples/primes.cpp"
  , "examples/reference_field.cpp"
  , "examples/reference_local.cpp"
  , "examples/reference_param_field.cpp"
  , "examples/reference_pointer.cpp"
  , "examples/reference_scope.cpp"
  , "examples/return_in_loop.cpp"
  , "examples/scope.cpp"
  , "examples/shapes_dispatch.cpp"
  , "examples/short_circuit.cpp"
  , "examples/stack_adt.cpp"
  , "examples/static_dispatch.cpp"
  , "examples/swap_reference.cpp"
  , "examples/template_stack.cpp"
  , "examples/truncation.cpp"
  , "examples/type_error.cpp"
  , "examples/vector_sum.cpp"
  , "examples/void_function.cpp"
  ]

def runAll : IO Unit := do
  -- 1. Bare Core C++ (`B`) pretty printing & character-preserving highlighting
  for path in ["examples/factorial.cpp", "examples/shapes_dispatch.cpp", "examples/template_stack.cpp"] do
    let src ← IO.FS.readFile path
    let prog ← match CoreCpp.parse src with
      | .ok p => pure p
      | .error e => throw (IO.userError s!"FAIL [bare {path}]: parse error {e}")
    let bare ← match CoreCpp.Transform.transform prog with
      | .ok b => pure b
      | .error e => throw (IO.userError s!"FAIL [bare {path}]: transform error {e}")
    let plain := CoreCpp.Bare.Pretty.print bare
    let colored := highlightBare plain true
    assertNotContains s!"bare-plain {path}" plain "\x1b"
    assertContains s!"bare-colored {path}" colored "\x1b["
    assertEq s!"bare-stripAnsi {path}" (stripAnsi colored) plain

  -- 2a. Static trace: `if` without `else` collapses to `(T-If)` without `else { }`
  let (_, _, sIf) ← staticTracePlain "static_if_no_else"
    "int main() {
       int x = 1;
       if (x == 1) { x = 7; }
       return x;
     }"
  assertContains "static_if_no_else" sIf "(T-If)"
  assertNotContains "static_if_no_else" sIf "else { }"
  assertNotContains "static_if_no_else" sIf "(T-Seq-Nil)"

  -- 2b. Static trace: `for` loop collapses to `(T-For)` with no `while` or synthetic `T-Block`
  let (_, _, sFor) ← staticTracePlain "static_for"
    "int main() {
       int s = 0;
       for (int i = 0; i < 3; i = i + 1) {
         s = s + i;
       }
       return s;
     }"
  assertContains "static_for" sFor "(T-For)"
  assertNotContains "static_for" sFor "(T-While)"
  assertNotContains "static_for" sFor "while ("
  assertNotContains "static_for" sFor "(T-Block)"

  -- 2c. Static trace: arrow field, arrow call, implicit member field & call
  let (_, _, sMem) ← staticTracePlain "static_arrow_member"
    "class Counter {
     public:
       int n;
       void bump() { n = n + 1; }
       int next() { bump(); return n; }
     };
     int main() {
       Counter* c = new Counter();
       c->n = 10;
       int r = c->next();
       delete c;
       return r;
     }"
  assertContains "static_arrow_member" sMem "(T-Arrow)"
  assertContains "static_arrow_member" sMem "(T-ArrowCall)"
  assertContains "static_arrow_member" sMem "(T-MemberField)"
  assertContains "static_arrow_member" sMem "(T-MemberCall)"
  assertContains "static_arrow_member" sMem "c->n"
  assertContains "static_arrow_member" sMem "c->next()"
  assertNotContains "static_arrow_member" sMem "(*this)"
  assertNotContains "static_arrow_member" sMem "(*c)"
  assertNotContains "static_arrow_member" sMem "(T-Deref)"
  assertNotContains "static_arrow_member" sMem "(T-This)"
  assertNotContains "static_arrow_member" sMem " ::Counter"
  assertNotContains "static_arrow_member" sMem ": ::Counter"

  -- 2d. Static trace: virtual dispatch, namespace, `this->side`, `writtenTy`
  let srcShapes ← IO.FS.readFile "examples/shapes_dispatch.cpp"
  let (shapesTree, shapesMeta, sShapes) ← staticTracePlain "static_shapes" srcShapes
  assertContains "static_shapes" sShapes "(T-ArrowCall-Virtual)"
  assertContains "static_shapes" sShapes "(T-Arrow)"
  assertContains "static_shapes" sShapes "(T-MemberField)"
  assertContains "static_shapes" sShapes "Geometry::Shape* f = new Geometry::Square(4);"
  assertContains "static_shapes" sShapes "this->side"
  assertNotContains "static_shapes" sShapes "(*this)"
  assertNotContains "static_shapes" sShapes "(*f)"
  assertNotContains "static_shapes" sShapes "::Geometry"
  assertNotContains "static_shapes" sShapes "(T-Deref)"

  -- 2e. Static trace: templates (`examples/template_stack.cpp`) & `--fn` filtering
  let srcTmpl ← IO.FS.readFile "examples/template_stack.cpp"
  let (tmplTree, tmplMeta, sTmpl) ← staticTracePlain "static_template_stack" srcTmpl
  assertContains "static_template_stack" sTmpl "Inst = {Stack<int>, Stack<Point*>}"
  assertContains "static_template_stack" sTmpl "Stack<int>::push"
  assertContains "static_template_stack" sTmpl "Stack<Point*>::push"
  assertContains "static_template_stack" sTmpl "(T-ArrowCall)"
  assertContains "static_template_stack" sTmpl "(T-MemberField)"
  assertNotContains "static_template_stack" sTmpl "(*this)"
  assertNotContains "static_template_stack" sTmpl "(*p)"
  assertNotContains "static_template_stack" sTmpl "(*q)"
  assertNotContains "static_template_stack" sTmpl " ::Stack"
  assertNotContains "static_template_stack" sTmpl " ::Point"
  assertNotContains "static_template_stack" sTmpl "<::Point"

  let filtered := filterBodies tmplTree "Stack<int>"
  if filtered.isEmpty then
    throw (IO.userError "FAIL [filterBodies]: expected matches for 'Stack<int>'")
  let sFiltered := renderFilteredBodies filtered tmplMeta { color := false }
  assertContains "filterBodies" sFiltered "Stack<int>::push"
  assertNotContains "filterBodies" sFiltered "⊢ int main()"
  assertNotContains "filterBodies" sFiltered "⊢ void Stack<Point*>::push"

  -- 2f. Static trace: operator members (`operator+` and `operator[]`)
  let srcOpPlus ← IO.FS.readFile "examples/operator_plus.cpp"
  let (_, _, sOpPlus) ← staticTracePlain "static_op_plus" srcOpPlus
  assertContains "static_op_plus" sOpPlus "(T-OpMember)"
  let srcOpIdx ← IO.FS.readFile "examples/operator_index.cpp"
  let (_, _, sOpIdx) ← staticTracePlain "static_op_index" srcOpIdx
  assertContains "static_op_index" sOpIdx "(T-IndexMember)"

  -- 3. 100% agreement with `CoreCpp.Check.checkSource` across all 40 examples
  for path in allExamples do
    let src ← IO.FS.readFile path
    match CoreCpp.Check.checkSource src, CoreCpp.StaticTrace.traceSource src with
    | .ok _, .ok _ tree smeta =>
      let plain := CoreCpp.StaticTrace.renderWith tree smeta { color := false }
      let colored := CoreCpp.StaticTrace.renderWith tree smeta { color := true }
      assertContains s!"agree-ok {path}" plain "⊢ P ⇒ Δ"
      assertNotContains s!"agree-plain-no-ansi {path}" plain "\x1b"
      assertEq s!"agree-stripAnsi {path}" (stripAnsi colored) plain
    | .error _, .staticError fail tree? smeta =>
      let roots := match tree? with | some t => [t] | none => []
      let panelPlain := CoreCpp.StaticTrace.renderError fail roots { color := false }
      let panelColored := CoreCpp.StaticTrace.renderError fail roots { color := true }
      assertContains s!"agree-err-panel {path}" panelPlain "✗ Static type error"
      assertEq s!"agree-err-stripAnsi {path}" (stripAnsi panelColored) panelPlain
      if let some t := tree? then
        let plain := CoreCpp.StaticTrace.renderWith t smeta { color := false }
        let colored := CoreCpp.StaticTrace.renderWith t smeta { color := true }
        assertContains s!"agree-err-deriv {path}" plain "⊢ P ⇒ ✗"
        assertEq s!"agree-err-deriv-stripAnsi {path}" (stripAnsi colored) plain
    | .ok _, .staticError fail _ _ =>
      throw (IO.userError s!"FAIL [agreement {path}]: Check accepted but StaticTrace rejected: {fail.message}")
    | .error e, .ok .. =>
      throw (IO.userError s!"FAIL [agreement {path}]: Check rejected ({e}) but StaticTrace accepted")

  -- 4. Detailed static error partial derivations
  let srcTypeErr ← IO.FS.readFile "examples/type_error.cpp"
  let (_, dTypeErr, pTypeErr) ← staticTraceErrPlain "err_type_error" srcTypeErr
  assertContains "err_type_error" dTypeErr "(T-Decl)"
  assertContains "err_type_error" dTypeErr "(T-BinOp-Err)"
  assertContains "err_type_error" dTypeErr "Γ₁ ⊢ b + 1 : ✗"
  assertContains "err_type_error" pTypeErr "Γ₁ ⊢ b + 1 : ✗"
  assertContains "err_type_error" pTypeErr "C++17"

  let srcAmb ← IO.FS.readFile "examples/overload_ambiguous.cpp"
  let (_, dAmb, pAmb) ← staticTraceErrPlain "err_ambiguous" srcAmb
  assertContains "err_ambiguous" dAmb "(T-Call-Err)"
  assertContains "err_ambiguous" dAmb "f(z) : ✗"
  assertContains "err_ambiguous" pAmb "ambiguous"
  assertContains "err_ambiguous" pAmb "C++17"

  let (_, dForErr, pForErr) ← staticTraceErrPlain "err_for_cond"
    "int main() { for (int i = 0; i; i = i + 1) { } return 0; }"
  assertContains "err_for_cond" dForErr "(T-For-Err)"
  assertNotContains "err_for_cond" dForErr "while ("
  assertContains "err_for_cond" pForErr "'for' condition requires 'bool'"

  let (_, dPriv, pPriv) ← staticTraceErrPlain "err_private_arrow"
    "class Box { int secret; };
     int main() { Box* b = new Box(); int x = b->secret; delete b; return x; }"
  assertContains "err_private_arrow" dPriv "(T-Arrow-Err)"
  assertNotContains "err_private_arrow" dPriv "(*b)"
  assertContains "err_private_arrow" pPriv "private and inaccessible"

  let (_, dWf, pWf) ← staticTraceErrPlain "err_wf_no_main"
    "int helper() { return 1; }"
  assertContains "err_wf_no_main" dWf "(T-WF-Err)"
  assertContains "err_wf_no_main" pWf "main()"

  -- 5. Dynamic trace UI/UX polish & ANSI/plain invariance
  match CoreCpp.Trace.traceSource 10000 srcShapes with
  | .ok _ dTree =>
    let plain := CoreCpp.Trace.renderWith dTree { color := false }
    let colored := CoreCpp.Trace.renderWith dTree { color := true }
    assertContains "dyn_shapes" plain "(ArrowCall-Virtual)"
    assertContains "dyn_shapes" plain "σ₀ ⊢ main() ⇒ 16, σ₀"
    assertNotContains "dyn_shapes" plain "main()()"
    assertNotContains "dyn_shapes" plain "area()(ℓ"
    assertNotContains "dyn_shapes" plain "\x1b"
    assertContains "dyn_shapes_color" colored "\x1b["
    assertEq "dyn_shapes_stripAnsi" (stripAnsi colored) plain
  | _ =>
    throw (IO.userError "FAIL [dyn_shapes]: expected ok, got unexpected result")

  for (path, errLabel) in
      [ ("examples/division_by_zero.cpp", "err(divByZero)")
      , ("examples/out_of_bounds.cpp", "err(outOfBounds)")
      , ("examples/null_dereference.cpp", "err(nullDeref)")
      , ("examples/delete_nonvirtual.cpp", "err(nonVirtualDelete)") ] do
    let src ← IO.FS.readFile path
    match CoreCpp.Trace.traceSource 10000 src with
    | .ok (.err ε) dTree =>
      let plain := CoreCpp.Trace.renderWith dTree { color := false }
      let colored := CoreCpp.Trace.renderWith dTree { color := true }
      assertContains s!"dyn_err {path}" plain errLabel
      assertNotContains s!"dyn_err_no_internal {path}" plain "CoreCpp.Bare.Dynamic"
      assertEq s!"dyn_err_stripAnsi {path}" (stripAnsi colored) plain
      let panelPlain := CoreCpp.Trace.renderRuntimeError ε { color := false }
      let panelColored := CoreCpp.Trace.renderRuntimeError ε { color := true }
      assertContains s!"dyn_err_panel {path}" panelPlain errLabel
      assertContains s!"dyn_err_panel_cpp17 {path}" panelPlain "C++17"
      assertEq s!"dyn_err_panel_stripAnsi {path}" (stripAnsi panelColored) panelPlain
    | _ =>
      throw (IO.userError s!"FAIL [dyn_err {path}]: expected runtime err")

  -- 6. Static shapes ANSI/plain invariance check
  let sShapesColored := CoreCpp.StaticTrace.renderWith shapesTree shapesMeta { color := true }
  assertContains "static_shapes_color" sShapesColored "\x1b["
  assertEq "static_shapes_stripAnsi" (stripAnsi sShapesColored) sShapes

  IO.println "StaticTraceTest: all 6 test groups (including 40-example agreement & ANSI invariance) passed."

end StaticTraceTest

#eval StaticTraceTest.runAll
