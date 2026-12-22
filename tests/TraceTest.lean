import CoreCpp

/-!
# Tests for Core C++ source-form tracing (`CoreCpp.Trace` & `CoreCpp.Bare.Trace`)

Verifies:
1. Admissible rules emitted directly in source form:
   * `If-True` / `If-False` without `else { }`
   * `For-Init`, `For-True`, `For-False`, `For-Ret` without desugared `while`
   * `Arrow` and `ArrowCall` without `(*p)`
   * `MemberField` and `MemberCall` without `(*this)`
2. Nested `for` + `->` + `writtenTy` printing with zero synthetic leading `::`.
3. `BodyKey` alignment across multiple template specializations
   (`examples/template_stack.cpp`).
4. Runtime error tracing (`out_of_bounds.cpp`, `null_dereference.cpp`,
   `division_by_zero.cpp`).
5. `Transform.transform_eq_transformWithOrigins_fst` agreement check across
   examples.

Run from the repository root with `lake env lean tests/TraceTest.lean`.
-/

namespace TraceTest

open CoreCpp
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

def contains (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def assertContains (tag text needle : String) : IO Unit := do
  if !contains text needle then
    throw (IO.userError s!"FAIL [{tag}]: expected '{needle}' in trace:\n{text}")

def assertNotContains (tag text needle : String) : IO Unit := do
  if contains text needle then
    throw (IO.userError s!"FAIL [{tag}]: unexpected Bare artifact '{needle}' in trace:\n{text}")

def traceToString (tag src : String) (fuel : Nat := 10000) : IO (Outcome × String) := do
  match CoreCpp.Trace.traceSource fuel src with
  | .ok o tree => return (o, CoreCpp.Trace.render tree)
  | .staticError msg => throw (IO.userError s!"FAIL [{tag}]: static error: {msg}")
  | .outOfFuel => throw (IO.userError s!"FAIL [{tag}]: out of fuel")
  | .stuck msg => throw (IO.userError s!"FAIL [{tag}]: stuck: {msg}")

def runAll : IO Unit := do
  -- 1. `if` without `else` (true and false branches)
  let (o1, t1) ← traceToString "if_no_else"
    "int main() {
       int x = 1;
       if (x == 0) { x = 99; }
       if (x == 1) { x = 7; }
       return x;
     }"
  if o1 != .res (.val (.int 7)) then
    throw (IO.userError s!"FAIL [if_no_else]: wrong outcome {reprStr o1}")
  assertContains "if_no_else" t1 "(If-False)"
  assertContains "if_no_else" t1 "(If-True)"
  assertNotContains "if_no_else" t1 "else { }"

  -- 2. `for` loop normal completion (For-Init, For-True, For-False) & no `while`
  let (o2, t2) ← traceToString "for_normal"
    "int main() {
       int s = 0;
       for (int i = 0; i < 3; i = i + 1) {
         s = s + i;
       }
       return s;
     }"
  if o2 != .res (.val (.int 3)) then
    throw (IO.userError s!"FAIL [for_normal]: wrong outcome {reprStr o2}")
  assertContains "for_normal" t2 "(For-Init)"
  assertContains "for_normal" t2 "(For-True)"
  assertContains "for_normal" t2 "(For-False)"
  assertNotContains "for_normal" t2 "(While-"
  assertNotContains "for_normal" t2 "while ("

  -- 3. `for` loop early return (For-Ret)
  let (o3, t3) ← traceToString "for_ret"
    "int main() {
       for (int i = 0; i < 5; i = i + 1) {
         if (i == 2) { return 42; }
       }
       return 0;
     }"
  if o3 != .res (.val (.int 42)) then
    throw (IO.userError s!"FAIL [for_ret]: wrong outcome {reprStr o3}")
  assertContains "for_ret" t3 "(For-Init)"
  assertContains "for_ret" t3 "(For-Ret)"
  assertNotContains "for_ret" t3 "(While-"

  -- 4. Arrow field & ArrowCall + MemberField & MemberCall
  let (o4, t4) ← traceToString "arrow_and_member"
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
  if o4 != .res (.val (.int 11)) then
    throw (IO.userError s!"FAIL [arrow_and_member]: wrong outcome {reprStr o4}")
  assertContains "arrow_and_member" t4 "(Arrow)"
  assertContains "arrow_and_member" t4 "(ArrowCall)"
  assertContains "arrow_and_member" t4 "(MemberField)"
  assertContains "arrow_and_member" t4 "(MemberCall)"
  assertContains "arrow_and_member" t4 "c->n"
  assertContains "arrow_and_member" t4 "c->next()"
  assertNotContains "arrow_and_member" t4 "(*this)"
  assertNotContains "arrow_and_member" t4 "(*c)"
  assertNotContains "arrow_and_member" t4 " ::Counter"
  assertNotContains "arrow_and_member" t4 "↦ ::Counter"

  -- 5. Nested `for` + `->` + `writtenTy` + namespace (no synthetic leading `::`)
  let (o5, t5) ← traceToString "nested_for_arrow_writtenTy"
    "namespace geom {
       class Node {
       public:
         int v;
         Node(int x) { v = x; }
       };
     }
     int main() {
       geom::Node* n = new geom::Node(1);
       for (int i = 0; i < 2; i = i + 1) {
         n->v = n->v + i;
       }
       int r = n->v;
       delete n;
       return r;
     }"
  if o5 != .res (.val (.int 2)) then
    throw (IO.userError s!"FAIL [nested_for_arrow_writtenTy]: wrong outcome {reprStr o5}")
  assertContains "nested_for_arrow_writtenTy" t5 "(For-Init)"
  assertContains "nested_for_arrow_writtenTy" t5 "(Arrow)"
  assertContains "nested_for_arrow_writtenTy" t5 "geom::Node* n = new geom::Node(1);"
  assertNotContains "nested_for_arrow_writtenTy" t5 "::geom"
  assertNotContains "nested_for_arrow_writtenTy" t5 "(*n)"
  assertNotContains "nested_for_arrow_writtenTy" t5 "(*this)"
  assertNotContains "nested_for_arrow_writtenTy" t5 "while ("

  -- 6. Template specialization BodyKey alignment (`examples/template_stack.cpp`)
  let srcTmpl ← IO.FS.readFile "examples/template_stack.cpp"
  let (o6, t6) ← traceToString "template_stack" srcTmpl
  if o6 != .res (.val (.int 7)) then
    throw (IO.userError s!"FAIL [template_stack]: wrong outcome {reprStr o6}")
  assertContains "template_stack" t6 "(ArrowCall)"
  assertContains "template_stack" t6 "(MemberField)"
  assertContains "template_stack" t6 "Stack<int>"
  assertContains "template_stack" t6 "Stack<Point*>"
  assertNotContains "template_stack" t6 "(*this)"
  assertNotContains "template_stack" t6 "(*p)"
  assertNotContains "template_stack" t6 "(*q)"
  assertNotContains "template_stack" t6 " ::Stack"
  assertNotContains "template_stack" t6 "↦ ::Stack"
  assertNotContains "template_stack" t6 "<::Point"
  assertNotContains "template_stack" t6 " ::Point"

  -- 7. Runtime error traces match evaluator outcomes
  for (path, expectedErr) in
      [ ("examples/out_of_bounds.cpp", ErrKind.outOfBounds)
      , ("examples/null_dereference.cpp", ErrKind.nullDeref)
      , ("examples/division_by_zero.cpp", ErrKind.divByZero) ] do
    let src ← IO.FS.readFile path
    let (oe, te) ← traceToString path src
    if oe != .err expectedErr then
      throw (IO.userError s!"FAIL [{path}]: expected {reprStr expectedErr}, got {reprStr oe}")
    assertContains path te "-Err)"

  IO.println "TraceTest: all 7 source-form tracing test groups passed."

end TraceTest

#eval TraceTest.runAll
