import CoreCpp

/-!
# Tests for the Core C++ type checker (`CoreCpp.Check`)

Covers:
1. All 40 examples under `examples/*.cpp` (38 accepted, 2 expected rejections
   with C++17 comparison diagnostics).
2. Positive Core C++ programs exercising surface desugarings (`for`, `->`,
   `if` without `else`, namespaces, implicit `this`) and every typing rule
   (arrays, constant array sizes, templates, virtual/override, operators,
   references, `auto`, conditionals, forward declarations).
3. Negative Core C++ programs exercising transformation errors, declaration
   well-formedness errors and expression/command static errors.
4. Kernel-checked derivation of `CoreCpp.Static.ProgCheck` via
   `CoreCpp.CheckSound.check_sound`.

Run from the repository root with `lake env lean tests/CheckTest.lean`.
-/

namespace CheckTest

open CoreCpp

def expectOk (tag : String) (src : String) : IO Unit := do
  match CoreCpp.Check.checkSource src with
  | .ok _ => pure ()
  | .error err =>
    throw (IO.userError s!"FAIL (expected ok) [{tag}]: {err}")

def expectErr (tag : String) (src : String) (mustContain : String := "") : IO Unit := do
  match CoreCpp.Check.checkSource src with
  | .ok _ =>
    throw (IO.userError s!"FAIL (expected error) [{tag}]: accepted unexpectedly")
  | .error err =>
    if !mustContain.isEmpty && !(err.splitOn mustContain).length.ble 1 then
      pure ()
    else if !mustContain.isEmpty then
      throw (IO.userError s!"FAIL (diagnostic) [{tag}]: expected '{mustContain}' in:\n  {err}")

/-! ## 1. All 40 examples under `examples/` -/

def expectedOkExamples : List String :=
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
  , "examples/vector_sum.cpp"
  , "examples/void_function.cpp"
  ]

def expectedErrExamples : List (String × String) :=
  [ ("examples/overload_ambiguous.cpp", "C++17")
  , ("examples/type_error.cpp", "C++17")
  ]

def runExampleTests : IO Nat := do
  let mut count := 0
  for path in expectedOkExamples do
    let src ← IO.FS.readFile path
    expectOk path src
    count := count + 1
  for (path, needle) in expectedErrExamples do
    let src ← IO.FS.readFile path
    expectErr path src needle
    count := count + 1
  return count

/-! ## 2. Positive Core C++ programs -/

def positivePrograms : List (String × String) :=
  [ ( "arrays_and_for",
      "int main() {
         int* a = new int[4]();
         for (int i = 0; i < 4; i = i + 1) {
           a[i] = i * 2;
         }
         int s = a[0] + a[3];
         delete[] a;
         return s;
       }" )
  , ( "const_eval_array_size",
      "int main() {
         int* a = new int[(true ? 10 : -5) - 3]();
         delete[] a;
         return 0;
       }" )
  , ( "template_array_and_operator_index",
      "template <typename T>
       class Buffer {
       private:
         T* data;
       public:
         Buffer(int n) { data = new T[n](); }
         ~Buffer() { delete[] data; }
         T& operator[](int i) { return data[i]; }
       };
       int main() {
         Buffer<int>* b = new Buffer<int>(3);
         (*b)[1] = 42;
         int r = (*b)[1];
         delete b;
         return r;
       }" )
  , ( "ternary_lvalue_and_composite_ptr",
      "class Base { public: int v; };
       class Derived : public Base { public: int w; };
       int main() {
         int x = 1;
         int y = 2;
         (true ? x : y) = 5;
         Derived* d = new Derived();
         Base* b = new Base();
         Base* p = (x == 5 ? d : b);
         bool eq = (d == b) || (p == nullptr);
         delete d;
         delete b;
         return eq ? 1 : 0;
       }" )
  , ( "forward_decl_class_and_fn",
      "class Node;
       int sum(Node* n);
       class Node {
       public:
         int val;
         Node* next;
       };
       int sum(Node* n) {
         if (n == nullptr) { return 0; }
         return n->val + sum(n->next);
       }
       int main() {
         Node* n = new Node();
         n->val = 7;
         int r = sum(n);
         delete n;
         return r;
       }" )
  , ( "nested_namespaces_and_override",
      "namespace Geo {
         class Shape {
         public:
           virtual ~Shape() { }
           virtual int area() { return 0; }
         };
         namespace Flat {
           class Square : public Shape {
           private:
             int side;
           public:
             Square(int s) { side = s; }
             int area() override { return side * side; }
           };
         }
       }
       int main() {
         Geo::Shape* s = new Geo::Flat::Square(4);
         int a = s->area();
         delete s;
         return a;
       }" )
  , ( "void_return_expr",
      "void helper() { return; }
       void wrapper() { return helper(); }
       int main() { wrapper(); return 0; }" )
  , ( "ref_vs_val_overload",
      "int pick(int x) { return x; }
       int pick(int& x) { return x + 1; }
       int main() {
         int a = 1;
         return pick(10);
       }" )
  , ( "auto_deduction",
      "class Box { public: int v; };
       int main() {
         auto x = 3;
         auto b = true;
         auto p = new Box();
         p->v = x;
         int r = b ? p->v : 0;
         delete p;
         return r;
       }" )
  ]

/-! ## 3. Negative Core C++ programs (static errors & subset restrictions) -/

def negativePrograms : List (String × String × String) :=
  [ ( "void_local",
      "int main() { void x = 0; return 0; }", "" )
  , ( "void_param",
      "int f(void x) { return 0; } int main() { return 0; }", "" )
  , ( "void_ptr",
      "int main() { void* p = nullptr; return 0; }", "" )
  , ( "void_template_arg",
      "template <typename T> class Box { public: int v; };
       int main() { Box<void>* b = nullptr; return 0; }", "void" )
  , ( "class_by_value_local",
      "class A { public: int x; };
       int main() { A* p = new A(); A a = *p; delete p; return 0; }", "C++17" )
  , ( "auto_nullptr",
      "int main() { auto p = nullptr; return 0; }", "C++17" )
  , ( "derived_to_base_ref",
      "class A { public: int a; };
       class B : public A { public: int b; };
       int main() { B* p = new B(); A& r = *p; delete p; return 0; }", "C++17" )
  , ( "zero_as_nullptr",
      "int main() { int* p = 0; return 0; }", "" )
  , ( "ptr_relational_cmp",
      "int main() { int* a = nullptr; int* b = nullptr; bool r = a < b; return 0; }", "C++17" )
  , ( "int_in_if_cond",
      "int main() { if (1) { return 1; } return 0; }", "C++17" )
  , ( "int_in_not",
      "int main() { bool b = !1; return 0; }", "C++17" )
  , ( "private_field_access",
      "class A { private: int x; };
       int main() { A* a = new A(); int y = a->x; delete a; return y; }", "private" )
  , ( "private_ctor",
      "class A { private: A() { } };
       int main() { A* a = new A(); delete a; return 0; }", "private" )
  , ( "private_dtor",
      "class A { private: ~A() { } };
       int main() { A* a = new A(); delete a; return 0; }", "private" )
  , ( "call_main",
      "int main() { return main(); }", "main" )
  , ( "overload_main",
      "int main(int x) { return x; }
       int main() { return 0; }", "main" )
  , ( "unused_template",
      "template <typename T> class Box { public: T v; };
       int main() { return 0; }", "C++17" )
  , ( "negative_const_array_size",
      "int main() { int* a = new int[2 - 5](); delete[] a; return 0; }", "negative" )
  , ( "delete_scalar_ptr",
      "int main() { int* a = new int[2](); delete a; return 0; }", "C++17" )
  , ( "delete_arr_class_ptr",
      "class A { public: int x; };
       int main() { A* a = new A(); delete[] a; return 0; }", "C++17" )
  , ( "subscript_class_ptr",
      "class A { public: int x; };
       int main() { A* a = new A(); int r = a[0].x; delete a; return r; }", "C++17" )
  , ( "covariant_return_override",
      "class A { public: virtual A* clone() { return this; } };
       class B : public A { public: B* clone() override { return this; } };
       int main() { return 0; }", "C++17" )
  , ( "virtual_operator_syntax",
      "class A { public: virtual int operator+(int x) { return x; } };
       int main() { return 0; }", "syntax error" )
  , ( "binary_operator_arity",
      "class A { public: int operator+(int x, int y) { return x + y; } };
       int main() { return 0; }", "C++17" )
  , ( "field_shadowing",
      "class A { public: int x; };
       class B : public A { public: int x; };
       int main() { return 0; }", "C++17" )
  , ( "base_nonempty_ctor",
      "class A { public: A(int x) { } };
       class B : public A { public: B() { } };
       int main() { return 0; }", "C++17" )
  , ( "fwd_class_undefined",
      "class Ghost;
       int main() { Ghost* g = nullptr; return 0; }", "C++17" )
  , ( "fwd_fn_ret_mismatch",
      "int f(int x);
       bool f(int x) { return true; }
       int main() { return 0; }", "" )
  , ( "int_literal_overflow",
      "int main() { int x = 2147483648; return x; }", "2147483647" )
  , ( "for_init_redecl",
      "int main() { for (int i = 0; i < 3; i = i + 1) { int i = 2; } return 0; }", "" )
  , ( "self_init_local",
      "int main() { int x = x; return x; }", "" )
  ]

def runUnitTests : IO Nat := do
  let mut count := 0
  for (tag, src) in positivePrograms do
    expectOk tag src
    count := count + 1
  for (tag, src, needle) in negativePrograms do
    expectErr tag src needle
    count := count + 1
  return count

/-! ## 4. Kernel-checked soundness theorem on a Core C++ AST -/

private def sampleProg : CoreCpp.Program :=
  [ .fnDef .int "main" []
      [ .decl .int "x" (.intLit 40)
      , .ite (.binop .lt (.var "x") (.intLit 50))
          [ .assign (.var "x") (.binop .add (.var "x") (.intLit 2)) ]
          none
      , .ret (.var "x") ] ]

private theorem sampleProg_check_ok :
    (CoreCpp.Check.check sampleProg).isOk = true := by
  native_decide

/-- Kernel-checked proof that `sampleProg` satisfies `CoreCpp.Static.ProgCheck`
by `CoreCpp.CheckCorrect.check_isOk_iff`. -/
theorem sampleProg_progCheck : ∃ Δ, CoreCpp.Static.ProgCheck sampleProg Δ :=
  CoreCpp.CheckCorrect.check_isOk_iff.mp sampleProg_check_ok

private def badProg : CoreCpp.Program :=
  [ .fnDef .int "main" []
      [ .decl .bool "b" (.boolLit true)
      , .ret (.binop .add (.var "b") (.intLit 1)) ] ]

private theorem badProg_check_err :
    (CoreCpp.Check.check badProg).isOk = false := by
  native_decide

/-- Kernel-checked refutation that `badProg` has no `CoreCpp.Static.ProgCheck`
derivation by `CoreCpp.CheckCorrect.check_error_iff`. -/
theorem badProg_not_progCheck : ∀ Δ, ¬ CoreCpp.Static.ProgCheck badProg Δ := by
  apply CoreCpp.CheckCorrect.check_error_iff.mp
  cases h : CoreCpp.Check.check badProg with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    have := badProg_check_err
    rw [h] at this
    cases this

def runAll : IO Unit := do
  let nEx ← runExampleTests
  let nUnit ← runUnitTests
  IO.println s!"CheckTest: {nEx} example tests + {nUnit} unit tests passed ({nEx + nUnit} total)."

#eval runAll

end CheckTest
