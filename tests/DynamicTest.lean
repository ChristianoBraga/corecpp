import CoreCpp

/-!
# Tests for Core C++ dynamic semantics and executable evaluator

Covers:
1. All 40 examples under `examples/*.cpp` (32 normal programs checked against
   expected integer return values, 6 UB-trapped programs checked against exact
   `ErrKind` + C++17 diagnostic text, 2 statically rejected programs).
2. Targeted corner-case programs covering every C++17 / Bare Core C++ rule:
   zero-length arrays, negative dynamic array size, `INT32_MIN` overflow cases,
   indeterminate field reads vs reference binding + assignment, dangling
   references, `[class.cdtor]` ¶3/¶4 virtual dispatch and subobject access
   during construction/destruction, `delete this` during ctor/dtor, `delete` of
   method receiver during argument evaluation, early `return;` in ctor/dtor,
   `return voidExpr;`, missing return, lvalue conditional assignment,
   discarded indeterminate lvalue expression statement, operator overloading,
   and template specializations sharing labels.
3. Kernel-checked `CoreCpp.Dynamic.ProgEval` derivations via
   `CoreCpp.EvalSound.eval_sound`.

Run from the repository root with `lake env lean tests/DynamicTest.lean`.
-/

namespace DynamicTest

open CoreCpp
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

def evalSrc (src : String) (fuel : Nat := defaultFuel) : ProgEvalRes :=
  CoreCpp.Eval.evalSource fuel src

def expectInt (tag : String) (src : String) (expected : Int) : IO Unit := do
  match evalSrc src with
  | .ok (.res (.val (.int v))) =>
    if v != expected then
      throw (IO.userError s!"FAIL [{tag}]: expected {expected}, got {v}")
  | .ok (.err ε) =>
    throw (IO.userError s!"FAIL [{tag}]: unexpected runtime error {reprStr ε}: {ErrKind.describe ε}")
  | .ok (.res r) =>
    throw (IO.userError s!"FAIL [{tag}]: unexpected non-int result {reprStr r}")
  | .staticError msg =>
    throw (IO.userError s!"FAIL [{tag}]: unexpected static error: {msg}")
  | .outOfFuel =>
    throw (IO.userError s!"FAIL [{tag}]: out of fuel")
  | .stuck msg =>
    throw (IO.userError s!"FAIL [{tag}]: STUCK (violates type soundness!): {msg}")

def expectExitMod256 (tag : String) (src : String) (expectedMod : Nat) : IO Unit := do
  match evalSrc src with
  | .ok (.res (.val (.int v))) =>
    let got := (Int.emod v 256).toNat
    if got != expectedMod then
      throw (IO.userError s!"FAIL [{tag}]: expected exit code {expectedMod}, got {got} (raw {v})")
  | other =>
    throw (IO.userError s!"FAIL [{tag}]: expected int result, got {reprStr other}")

def expectErrKind (tag : String) (src : String) (expected : ErrKind) : IO Unit := do
  match evalSrc src with
  | .ok (.err ε) =>
    if ε != expected then
      throw (IO.userError s!"FAIL [{tag}]: expected err {reprStr expected}, got {reprStr ε}")
    let desc := ErrKind.describe ε
    if (desc.splitOn "C++17").length ≤ 1 then
      throw (IO.userError s!"FAIL [{tag}]: runtime diagnostic missing C++17 explanation: {desc}")
  | other =>
    throw (IO.userError s!"FAIL [{tag}]: expected err {reprStr expected}, got {reprStr other}")

def expectStaticErr (tag : String) (src : String) : IO Unit := do
  match evalSrc src with
  | .staticError _ => pure ()
  | other =>
    throw (IO.userError s!"FAIL [{tag}]: expected static error, got {reprStr other}")

/-! ## 1. All 40 examples under `examples/` -/

def normalExamples : List (String × Nat) :=
  [ ("examples/assignment_order.cpp", 42)
  , ("examples/auto_instantiation.cpp", 12)
  , ("examples/call_order.cpp", 21)
  , ("examples/class_counter.cpp", 42)
  , ("examples/default_fields.cpp", 101)
  , ("examples/destructor_order.cpp", 11)
  , ("examples/factorial.cpp", 120)
  , ("examples/fib.cpp", 17)
  , ("examples/linked_list.cpp", 6)
  , ("examples/namespace_template.cpp", 7)
  , ("examples/operator_index.cpp", 30)
  , ("examples/operator_plus.cpp", 10)
  , ("examples/overload_functions.cpp", 46)
  , ("examples/override_chain.cpp", 66)
  , ("examples/pointer_equality.cpp", 17)
  , ("examples/primes.cpp", 214)
  , ("examples/reference_field.cpp", 79)
  , ("examples/reference_local.cpp", 42)
  , ("examples/reference_param_field.cpp", 21)
  , ("examples/reference_pointer.cpp", 3)
  , ("examples/reference_scope.cpp", 6)
  , ("examples/return_in_loop.cpp", 7)
  , ("examples/scope.cpp", 1)
  , ("examples/shapes_dispatch.cpp", 16)
  , ("examples/short_circuit.cpp", 0)
  , ("examples/stack_adt.cpp", 42)
  , ("examples/static_dispatch.cpp", 21)
  , ("examples/swap_reference.cpp", 21)
  , ("examples/template_stack.cpp", 7)
  , ("examples/truncation.cpp", 225)
  , ("examples/vector_sum.cpp", 6)
  , ("examples/void_function.cpp", 3)
  ]

def ubExamples : List (String × ErrKind) :=
  [ ("examples/null_dereference.cpp", .nullDeref)
  , ("examples/division_by_zero.cpp", .divByZero)
  , ("examples/overflow.cpp", .overflow)
  , ("examples/double_delete.cpp", .danglingLoc)
  , ("examples/delete_nonvirtual.cpp", .nonVirtualDelete)
  , ("examples/out_of_bounds.cpp", .outOfBounds)
  ]

def staticErrExamples : List String :=
  [ "examples/type_error.cpp"
  , "examples/overload_ambiguous.cpp"
  ]

/-! ## 2. Targeted corner cases -/

def cornerCases : IO Nat := do
  let mut count := 0

  -- 1. Zero-length dynamic array: allocate and delete[] ok; *p traps emptyArrayDeref; p[0] traps outOfBounds
  expectInt "zero_array_delete"
    "int main() { int* p = new int[0](); delete[] p; return 0; }" 0
  count := count + 1

  expectErrKind "zero_array_deref"
    "int main() { int* p = new int[0](); int x = *p; delete[] p; return x; }" .emptyArrayDeref
  count := count + 1

  expectErrKind "zero_array_index"
    "int main() { int* p = new int[0](); int x = p[0]; delete[] p; return x; }" .outOfBounds
  count := count + 1

  -- 2. Negative dynamic array size
  expectErrKind "negative_array_size"
    "int main() { int n = -1; int* p = new int[n](); delete[] p; return 0; }" .negativeArraySize
  count := count + 1

  -- 3. INT32_MIN arithmetic edge cases: INT32_MIN / -1, INT32_MIN % -1, -INT32_MIN
  expectErrKind "int32_min_div_neg1"
    "int main() { int m = -2147483647 - 1; return m / -1; }" .overflow
  count := count + 1

  expectErrKind "int32_min_mod_neg1"
    "int main() { int m = -2147483647 - 1; return m % -1; }" .overflow
  count := count + 1

  expectErrKind "int32_min_neg"
    "int main() { int m = -2147483647 - 1; return -m; }" .overflow
  count := count + 1

  -- 4. Indeterminate field read traps uninitRead; ref-binding + write is valid!
  expectErrKind "indeterminate_field_read"
    "class C { public: int x; C() { } };
     int main() { C* p = new C(); int v = p->x; delete p; return v; }" .uninitRead
  count := count + 1

  expectInt "indeterminate_field_ref_bind_and_write"
    "class C { public: int x; C() { } };
     int main() { C* p = new C(); int& r = p->x; r = 33; int v = p->x; delete p; return v; }" 33
  count := count + 1

  -- 5. Dangling reference return: reading returned local traps danglingLoc;
  --    rebinding returned local traps danglingRef; returning an already-freed ref traps danglingRef
  expectErrKind "dangling_ref_return_read"
    "class C { public: int& bad() { int x = 5; return x; } };
     int main() { C* p = new C(); int v = p->bad(); delete p; return v; }" .danglingLoc
  count := count + 1

  expectErrKind "dangling_ref_return_bind"
    "class C { public: int& bad() { int x = 5; return x; } };
     int main() { C* p = new C(); int& r = p->bad(); delete p; return 0; }" .danglingRef
  count := count + 1

  expectErrKind "dangling_ref_return_already_dead"
    "class Box { public: int x; };
     class C {
     public:
       int& bad() { Box* b = new Box(); int& r = b->x; delete b; return r; }
     };
     int main() { C* p = new C(); int v = p->bad(); delete p; return v; }" .danglingRef
  count := count + 1

  expectErrKind "dangling_ref_read_after_delete"
    "class C { public: int x; };
     int main() { C* p = new C(); int& r = p->x; delete p; return r; }" .danglingLoc
  count := count + 1

  expectErrKind "dangling_ref_write_after_delete"
    "class C { public: int x; };
     int main() { C* p = new C(); int& r = p->x; delete p; r = 1; return 0; }" .danglingLoc
  count := count + 1

  expectErrKind "dangling_ref_rebind_after_delete"
    "class C { public: int x; };
     int main() { C* p = new C(); int& r = p->x; delete p; int& r2 = r; return 0; }" .danglingRef
  count := count + 1

  -- 6. [class.cdtor] ¶4: virtual dispatch inside constructor and destructor uses active subobject
  expectInt "cdtor_virtual_dispatch"
    "class Log { public: int acc; };
     class Base {
     public:
       Log* log;
       virtual int tag() { return 1; }
       void record(Log* l) { log = l; log->acc = log->acc * 10 + tag(); }
       Base() { }
       virtual ~Base() { log->acc = log->acc * 10 + tag(); }
     };
     class Derived : public Base {
     public:
       int tag() override { return 2; }
       Derived(Log* l) { record(l); }
       ~Derived() { log->acc = log->acc * 10 + tag(); }
     };
     int main() {
       Log* l = new Log();
       Base* b = new Derived(l);
       l->acc = l->acc * 10 + b->tag();
       delete b;
       int res = l->acc;
       delete l;
       return res;
     }" 2221
  count := count + 1

  -- Virtual call inside Base() constructor itself must call Base::tag() = 1, not Derived::tag() = 2
  expectInt "cdtor_virtual_in_base_ctor"
    "class Base {
     public:
       int seen;
       virtual int tag() { return 1; }
       Base() { seen = tag(); }
       virtual ~Base() { }
     };
     class Derived : public Base {
     public:
       int tag() override { return 2; }
       Derived() { }
     };
     int main() {
       Base* b = new Derived();
       int r = b->seen * 10 + b->tag();
       delete b;
       return r;
     }" 12
  count := count + 1

  -- 7. [class.cdtor] ¶3: accessing derived field/method during base constructor/destructor traps cdtorAccess
  expectErrKind "cdtor_derived_field_via_helper"
    "class Derived;
     int getSecret(Derived* d);
     class Base {
     public:
       Derived* selfD;
       Base() { selfD = nullptr; }
       virtual ~Base() { int x = getSecret(selfD); }
     };
     class Derived : public Base {
     public:
       int secret;
       Derived() { selfD = this; secret = 42; }
     };
     int getSecret(Derived* d) { return d->secret; }
     int main() {
       Base* b = new Derived();
       delete b;
       return 0;
     }" .cdtorAccess
  count := count + 1

  expectErrKind "cdtor_derived_method_via_helper"
    "class Derived;
     int callDerived(Derived* d);
     class Base {
     public:
       Derived* selfD;
       Base() { selfD = nullptr; }
       virtual ~Base() { int x = callDerived(selfD); }
     };
     class Derived : public Base {
     public:
       int f() { return 7; }
       Derived() { selfD = this; }
     };
     int callDerived(Derived* d) { return d->f(); }
     int main() {
       Base* b = new Derived();
       delete b;
       return 0;
     }" .cdtorAccess
  count := count + 1

  -- 8. delete this during constructor / destructor traps notLiveObj
  expectErrKind "delete_this_in_ctor"
    "class C { public: C() { delete this; } };
     int main() { C* p = new C(); return 0; }" .notLiveObj
  count := count + 1

  expectErrKind "delete_this_in_dtor"
    "class C { public: ~C() { delete this; } };
     int main() { C* p = new C(); delete p; return 0; }" .notLiveObj
  count := count + 1

  -- 9. delete of receiver inside method call argument traps notLiveObj
  expectErrKind "delete_receiver_in_arg"
    "class C { public: int f(int x) { return x; } };
     int kill(C* p) { delete p; return 1; }
     int main() { C* p = new C(); return p->f(kill(p)); }" .notLiveObj
  count := count + 1

  -- 10. Early return; inside constructor and destructor
  expectInt "early_return_in_ctor_dtor"
    "class C {
     public:
       int x;
       C(bool early) {
         x = 10;
         if (early) { return; }
         x = 20;
       }
       ~C() { return; }
     };
     int main() {
       C* a = new C(true);
       C* b = new C(false);
       int r = a->x + b->x;
       delete a;
       delete b;
       return r;
     }" 30
  count := count + 1

  -- 11. return voidExpr; in void function
  expectInt "return_void_expr"
    "void inc(int& x) { x = x + 1; }
     void wrap(int& x) { return inc(x); }
     int main() { int a = 4; wrap(a); return a; }" 5
  count := count + 1

  -- 12. Missing return in non-void function traps missingReturn
  expectErrKind "missing_return"
    "int f(bool b) { if (b) { return 1; } }
     int main() { return f(false); }" .missingReturn
  count := count + 1

  -- 13. Lvalue conditional assignment: (c ? a : b) = v
  expectInt "lvalue_conditional_assign"
    "int main() {
       int a = 1;
       int b = 2;
       (true ? a : b) = 10;
       (false ? a : b) = 20;
       return a + b;
     }" 30
  count := count + 1

  -- 14. Discarded indeterminate lvalue expression statement (no rd!)
  expectInt "discard_indeterminate_lval"
    "class C { public: int x; C() { } };
     int main() {
       C* p = new C();
       p->x;
       p->x = 15;
       int r = p->x;
       delete p;
       return r;
     }" 15
  count := count + 1

  -- 15. Templates with multiple specializations sharing AST labels
  expectInt "template_shared_labels"
    "template<typename T>
     class Box {
     public:
       T v;
       Box(T x) { v = x; }
       T get() { return v; }
     };
     int main() {
       Box<int>* bi = new Box<int>(19);
       Box<bool>* bb = new Box<bool>(true);
       int r = bb->get() ? bi->get() : 0;
       delete bi;
       delete bb;
       return r;
     }" 19
  count := count + 1

  return count

/-! ## 3. Kernel-checked `CoreCpp.Dynamic.ProgEval` derivation via `EvalSound` -/

private def sampleProg : CoreCpp.Program :=
  [ .fnDef .int "main" []
      [ .decl .int "x" (.intLit 20)
      , .decl .int "y" (.intLit 22)
      , .ret (.binop .add (.var "x") (.var "y"))
      ]
  ]

theorem sampleProg_evals_42 :
    CoreCpp.Dynamic.ProgEval sampleProg (.res (.val (.int 42))) :=
  CoreCpp.EvalSound.eval_sound (fuel := 100) (by native_decide)

def runAll : IO Unit := do
  let mut n := 0
  for (path, expected) in normalExamples do
    let src ← IO.FS.readFile path
    expectExitMod256 path src expected
    n := n + 1
  for (path, errK) in ubExamples do
    let src ← IO.FS.readFile path
    expectErrKind path src errK
    n := n + 1
  for path in staticErrExamples do
    let src ← IO.FS.readFile path
    expectStaticErr path src
    n := n + 1
  let c ← cornerCases
  IO.println s!"DynamicTest: {n} example tests + {c} corner-case tests + 1 kernel-checked derivation passed."

end DynamicTest

#eval DynamicTest.runAll
