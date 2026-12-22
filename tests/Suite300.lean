import CoreCpp

/-!
# 300-test suite for Core C++ (with Bare Core C++ `B`)

Organized into three equal groups of 100 tests each:
1. **Transformation (100 tests):** parsing, `CoreCpp.Transform.transform`,
   strict preorder label uniqueness, `CoreCpp.Bare.Grammar` acceptance of the
   printed image, strict idempotence, and lexer/parser/transform rejections.
2. **Static semantics (100 tests):** `CoreCpp.Check.checkSource` positive and
   negative cases across arithmetic, booleans, pointers, `nullptr`, references,
   `auto`, dynamic arrays, classes, inheritance, `virtual`/`override`,
   constructors, destructors, namespaces, overloading, operator members,
   class templates, forward declarations, and control flow.
3. **Dynamic semantics (100 tests):** `CoreCpp.Eval.evalSource` exact return
   values for normal programs, exact `ErrKind` traps with C++17 diagnostics for
   UB/runtime-error programs, and static error rejections.

Run from the repository root with `lake env lean tests/Suite300.lean`.
-/

namespace Suite300

open LL1
open CoreCpp
open CoreCpp.Transform
open CoreCpp.Bare
open CoreCpp.Bare.Grammar
open CoreCpp.Bare.Dynamic
open CoreCpp.Bare.Eval

/-! ## Shared helpers -/

private def tokenToBareTerm : Token → Option Term
  | .kw s     => some (.kw s)
  | .sym s    => some (.sym s)
  | .typeId _ => some .typeId
  | .varId _  => some .varId
  | .nsId _   => some .nsId
  | .intLit _ => some .intLit
  | .eof      => none

private def parseBare (src : String) : Bool :=
  match CoreCpp.lex src with
  | .error _ => false
  | .ok toks =>
    let terms := toks.toList.filterMap tokenToBareTerm
    match grammar.parse table id terms with
    | .ok deriv => (grammar.tree terms deriv).isSome
    | .error _ => false

private def memberLabels : Bare.Member → List Label
  | .field .. => []
  | .method _ _ _ _ _ _ b => Cmd.labelsList b
  | .ctor _ _ _ b => Cmd.labelsList b
  | .dtor _ _ _ b => Cmd.labelsList b

mutual
private def declLabels : Bare.Decl → List Label
  | .ns _ ds => declsLabels ds
  | .clsFwd _ => []
  | .clsDef _ _ ms | .tmplDef _ _ _ ms => ms.flatMap memberLabels
  | .fnDecl .. => []
  | .fnDef _ _ _ b => Cmd.labelsList b

private def declsLabels : List Bare.Decl → List Label
  | [] => []
  | d :: ds => declLabels d ++ declsLabels ds
end

private def labelsAreStrictPreorder (p : Bare.Program) : Bool :=
  let ls := declsLabels p
  ls == List.range ls.length

private def trOk (tag : String) (src : String) : IO Unit := do
  let prog ← match CoreCpp.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"[TR-OK {tag}] parse failed: {e}")
  let bare1 ← match transform prog with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"[TR-OK {tag}] transform failed: {e}")
  if !labelsAreStrictPreorder bare1 then
    throw (IO.userError s!"[TR-OK {tag}] labels not strict preorder: {declsLabels bare1}")
  let printed := Bare.Pretty.print bare1
  if !parseBare printed then
    throw (IO.userError s!"[TR-OK {tag}] printed B failed Bare.Grammar:\n{printed}")
  let prog2 ← match CoreCpp.parse printed with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"[TR-OK {tag}] re-parse failed: {e}\n{printed}")
  let bare2 ← match transform prog2 with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"[TR-OK {tag}] second transform failed: {e}\n{printed}")
  if reprStr bare1 != reprStr bare2 then
    throw (IO.userError s!"[TR-OK {tag}] transform not idempotent!\n{printed}")

private def trParseErr (tag : String) (src : String) : IO Unit := do
  match CoreCpp.parse src with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"[TR-PARSE-ERR {tag}] expected parse error, got ok")

private def trErr (tag : String) (src : String) : IO Unit := do
  let prog ← match CoreCpp.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"[TR-ERR {tag}] expected transform error, but parse failed: {e}")
  match transform prog with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"[TR-ERR {tag}] expected transform error, got ok")

private def chkOk (tag : String) (src : String) : IO Unit := do
  match CoreCpp.Check.checkSource src with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"[CHK-OK {tag}] unexpected error: {e}")

private def chkErr (tag : String) (src : String) : IO Unit := do
  match CoreCpp.Check.checkSource src with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"[CHK-ERR {tag}] expected static error, got ok")

private def dynInt (tag : String) (src : String) (want : Int) : IO Unit := do
  match CoreCpp.Eval.evalSource defaultFuel src with
  | .ok (.res (.val (.int got))) =>
    if got != want then
      throw (IO.userError s!"[DYN-INT {tag}] expected {want}, got {got}")
  | other => throw (IO.userError s!"[DYN-INT {tag}] expected int {want}, got {reprStr other}")

private def dynErr (tag : String) (src : String) (want : ErrKind) : IO Unit := do
  match CoreCpp.Eval.evalSource defaultFuel src with
  | .ok (.err got) =>
    if got != want then
      throw (IO.userError s!"[DYN-ERR {tag}] expected {reprStr want}, got {reprStr got}")
    let desc := ErrKind.describe got
    if (desc.splitOn "C++17").length ≤ 1 then
      throw (IO.userError s!"[DYN-ERR {tag}] missing C++17 note in: {desc}")
  | other => throw (IO.userError s!"[DYN-ERR {tag}] expected err {reprStr want}, got {reprStr other}")

private def dynStaticErr (tag : String) (src : String) : IO Unit := do
  match CoreCpp.Eval.evalSource defaultFuel src with
  | .staticError _ => pure ()
  | other => throw (IO.userError s!"[DYN-STATIC {tag}] expected staticError, got {reprStr other}")

/-! ## 1. Transformation tests (100 total: 60 positive, 10 parse err, 30 transform err) -/

def transformPositives : List (String × String) :=
  [ ("t01_empty_main", "int main() { return 0; }")
  , ("t02_return_literal", "int main() { return 42; }")
  , ("t03_bool_true", "int main() { bool b = true; return 0; }")
  , ("t04_bool_false", "int main() { bool b = false; return 0; }")
  , ("t05_neg_lit", "int main() { int x = -7; return x; }")
  , ("t06_not_expr", "int main() { bool b = !false; return 0; }")
  , ("t07_arith_all", "int main() { int x = ((1 + 2) * 3 - 4) / 2 % 3; return x; }")
  , ("t08_cmp_all", "int main() { bool a = 1 < 2 && 2 <= 2 && 3 > 2 && 3 >= 3; bool b = 1 == 1 || 1 != 2; return 0; }")
  , ("t09_cond_expr", "int main() { int x = true ? 10 : 20; return x; }")
  , ("t10_nested_cond", "int main() { int x = false ? 1 : (true ? 2 : 3); return x; }")
  , ("t11_if_no_else", "int main() { int x = 0; if (true) { x = 1; } return x; }")
  , ("t12_if_else", "int main() { int x = 0; if (false) { x = 1; } else { x = 2; } return x; }")
  , ("t13_if_elseif_else", "int main() { int x = 1; if (x == 0) { x = 10; } else { if (x == 1) { x = 20; } else { x = 30; } } return x; }")
  , ("t14_while_basic", "int main() { int i = 0; while (i < 5) { i = i + 1; } return i; }")
  , ("t15_for_basic", "int main() { int s = 0; for (int i = 0; i < 4; i = i + 1) { s = s + i; } return s; }")
  , ("t16_for_nested", "int main() { int s = 0; for (int i = 0; i < 3; i = i + 1) { for (int j = 0; j < 2; j = j + 1) { s = s + i + j; } } return s; }")
  , ("t17_for_expr_init", "int main() { int i = 0; for (i = 1; i < 4; i = i + 1) { } return i; }")
  , ("t18_for_auto_init", "int main() { int s = 0; for (auto i = 0; i < 3; i = i + 1) { s = s + i; } return s; }")
  , ("t19_for_ref_init", "int main() { int k = 0; for (int& r = k; r < 3; r = r + 1) { } return k; }")
  , ("t20_block_shadow", "int main() { int x = 1; { int x = 2; { int x = 3; } } return x; }")
  , ("t21_empty_block", "int main() { { } return 0; }")
  , ("t22_expr_stmt", "int main() { int x = 1; x + 2; return x; }")
  , ("t23_auto_int", "int main() { auto x = 5; return x; }")
  , ("t24_auto_bool", "int main() { auto b = true; return 0; }")
  , ("t25_auto_ptr", "int main() { int* p = nullptr; auto q = p; return 0; }")
  , ("t26_local_ref", "int main() { int x = 1; int& r = x; r = 9; return x; }")
  , ("t27_fn_simple", "int f(int x) { return x + 1; } int main() { return f(4); }")
  , ("t28_fn_fwd_decl", "int f(int x); int main() { return f(2); } int f(int x) { return x * 3; }")
  , ("t29_fn_void", "void g() { return; } int main() { g(); return 0; }")
  , ("t30_fn_ref_param", "void inc(int& x) { x = x + 1; } int main() { int a = 0; inc(a); return a; }")
  , ("t31_fn_overload", "int h(int x) { return x; } int h(bool b) { return 1; } int main() { return h(3) + h(true); }")
  , ("t32_ptr_new_delete", "int main() { int* p = new int[1](); *p = 5; int x = *p; delete[] p; return x; }")
  , ("t33_ptr_new_zero", "int main() { int* p = new int[1](); int x = *p; delete[] p; return x; }")
  , ("t34_arr_new_delete", "int main() { int* a = new int[3](); a[0] = 1; a[2] = 4; int r = a[0] + a[2]; delete[] a; return r; }")
  , ("t35_arr_const_size", "int main() { int* a = new int[2 + 3](); delete[] a; return 0; }")
  , ("t36_cls_empty", "class Empty {}; int main() { Empty* e = new Empty(); delete e; return 0; }")
  , ("t37_cls_fields", "class Pair { public: int a; int b; }; int main() { Pair* p = new Pair(); p->a = 1; p->b = 2; int r = p->a + p->b; delete p; return r; }")
  , ("t38_cls_implicit_this", "class Box { public: int v; int get() { return v; } }; int main() { Box* b = new Box(); b->v = 7; int r = b->get(); delete b; return r; }")
  , ("t39_cls_implicit_call", "class C { public: int a() { return 1; } int b() { return a() + 2; } }; int main() { C* c = new C(); int r = c->b(); delete c; return r; }")
  , ("t40_cls_explicit_this", "class C { public: int v; int get() { return this->v; } }; int main() { C* c = new C(); c->v = 5; int r = c->get(); delete c; return r; }")
  , ("t41_cls_dot_access", "class C { public: int v; int get() { return v; } }; int main() { C* c = new C(); (*c).v = 8; int r = (*c).get(); delete c; return r; }")
  , ("t42_cls_ctor", "class C { public: int v; C(int x) { v = x; } }; int main() { C* c = new C(9); int r = c->v; delete c; return r; }")
  , ("t43_cls_dtor", "class C { public: int v; C() { v = 0; } ~C() { v = 1; } }; int main() { C* c = new C(); delete c; return 0; }")
  , ("t44_cls_virtual_dtor", "class B { public: virtual ~B() {} }; class D : public B { public: ~D() {} }; int main() { B* b = new D(); delete b; return 0; }")
  , ("t45_cls_virtual_method", "class B { public: virtual int f() { return 1; } }; class D : public B { public: int f() override { return 2; } }; int main() { B* b = new D(); int r = b->f(); delete b; return r; }")
  , ("t46_cls_inherit_field", "class B { public: int x; }; class D : public B { public: int get() { return x; } }; int main() { D* d = new D(); d->x = 4; int r = d->get(); delete d; return r; }")
  , ("t47_cls_fwd", "class Node; class Node { public: Node* next; }; int main() { Node* n = new Node(); n->next = nullptr; delete n; return 0; }")
  , ("t48_cls_priv_pub", "class A { int x; public: A() { x = 3; } int get() { return x; } }; int main() { A* a = new A(); int r = a->get(); delete a; return r; }")
  , ("t49_cls_method_hides_fn", "int f() { return 1; } class A { public: int f() { return 2; } int g() { return f(); } }; int main() { A* a = new A(); int r = a->g(); delete a; return r; }")
  , ("t50_cls_op_plus", "class Num { public: int v; Num(int x) { v = x; } int operator+(int k) { return v + k; } }; int main() { Num* n = new Num(3); int r = (*n) + 4; delete n; return r; }")
  , ("t51_cls_op_index", "class Arr { public: int v; Arr(int x) { v = x; } int operator[](int i) { return v + i; } }; int main() { Arr* a = new Arr(10); int r = (*a)[5]; delete a; return r; }")
  , ("t52_ns_basic", "namespace N { class A { public: int x; }; } int main() { N::A* a = new N::A(); a->x = 1; delete a; return 0; }")
  , ("t53_ns_nested", "namespace A { namespace B { class C { public: int v; }; } } int main() { A::B::C* c = new A::B::C(); c->v = 2; delete c; return 0; }")
  , ("t54_ns_global_qual", "class A { public: int v; }; namespace N { class B { public: ::A* p; }; } int main() { N::B* b = new N::B(); b->p = nullptr; delete b; return 0; }")
  , ("t55_tmpl_basic", "template <typename T> class Box { public: T v; Box(T x) { v = x; } }; int main() { Box<int>* b = new Box<int>(5); int r = b->v; delete b; return r; }")
  , ("t56_tmpl_two_params", "template <typename A, typename B> class Pair { public: A a; B b; }; int main() { Pair<int, bool>* p = new Pair<int, bool>(); p->a = 1; p->b = true; delete p; return 0; }")
  , ("t57_tmpl_in_ns", "namespace N { template <typename T> class Wrap { public: T x; }; } int main() { N::Wrap<int>* w = new N::Wrap<int>(); w->x = 6; int r = w->x; delete w; return r; }")
  , ("t58_tmpl_self_bare", "template <typename T> class Node { public: T v; Node* next; }; int main() { Node<int>* n = new Node<int>(); n->next = nullptr; delete n; return 0; }")
  , ("t59_tmpl_inherit", "template <typename T> class Base { public: T v; }; template <typename T> class Der : public Base<T> { public: T get() { return this->v; } }; int main() { Der<int>* d = new Der<int>(); d->v = 3; int r = d->get(); delete d; return r; }")
  , ("t60_auto_for_shadow", "int main() { int i = 9; for (auto i = 0; i < 2; i = i + 1) { } return i; }")
  ]

def transformParseErrs : List (String × String) :=
  [ ("tp01_block_comment", "int main() { /* comment */ return 0; }")
  , ("tp02_lambda", "int main() { auto f = [=](int x) -> int { return x; }; return 0; }")
  , ("tp03_fn_type_targ", "template <typename T> class F {}; int main() { F<int(int)>* p = nullptr; return 0; }")
  , ("tp04_fn_in_ns", "namespace N { int f() { return 0; } } int main() { return 0; }")
  , ("tp05_cond_assign", "int main() { int a = 1; int b = 2; true ? a : b = 3; return a; }")
  , ("tp06_new_arrow_no_paren", "class B { public: int x; }; int main() { return new B()->x; }")
  , ("tp07_new_arr_idx_no_paren", "int main() { return new int[2]()[0]; }")
  , ("tp08_ref_field", "class A { public: int& r; }; int main() { return 0; }")
  , ("tp09_virtual_op", "class A { public: virtual int operator+(int k) { return k; } }; int main() { return 0; }")
  , ("tp10_override_dtor", "class A { public: ~A() override {} }; int main() { return 0; }")
  ]

def transformErrs : List (String × String) :=
  [ ("te01_undef_var", "int main() { return z; }")
  , ("te02_undef_type", "int main() { Missing* p = nullptr; return 0; }")
  , ("te03_undef_fn", "int main() { return nope(); }")
  , ("te04_fn_before_decl", "int a() { return b(); } int b() { return 1; } int main() { return 0; }")
  , ("te05_cls_before_decl", "int main() { Later* p = nullptr; return 0; } class Later {};")
  , ("te06_tmpl_before_decl", "int main() { Box<int>* p = nullptr; return 0; } template <typename T> class Box {};")
  , ("te07_ns_as_type", "namespace N {} int main() { N* p = nullptr; return 0; }")
  , ("te08_cls_as_ns", "class C {}; int main() { C::X* p = nullptr; return 0; }")
  , ("te09_tmpl_no_args", "template <typename T> class Box {}; int main() { Box* p = nullptr; return 0; }")
  , ("te10_args_on_plain", "class Plain {}; int main() { Plain<int>* p = nullptr; return 0; }")
  , ("te11_wrong_tmpl_arity", "template <typename A, typename B> class P {}; int main() { P<int>* p = nullptr; return 0; }")
  , ("te12_call_local_var", "int main() { int f = 1; return f(); }")
  , ("te13_call_field", "int f() { return 1; } class B { public: int f; }; class D : public B { public: int m() { return f(); } }; int main() { return 0; }")
  , ("te14_noncall_fn", "int f() { return 1; } int main() { return f; }")
  , ("te15_noncall_method", "class B { public: int f; }; class D : public B { public: int f() { return 1; } int m() { return f; } }; int main() { return 0; }")
  , ("te16_this_in_fn", "int main() { auto p = this; return 0; }")
  , ("te17_self_init_local", "int main() { int x = 1; { int x = x + 1; } return 0; }")
  , ("te18_self_init_for", "int main() { for (int i = i; i < 3; i = i + 1) { } return 0; }")
  , ("te19_self_inherit", "class A : public A {}; int main() { return 0; }")
  , ("te20_fwd_base", "class B; class D : public B {}; class B {}; int main() { return 0; }")
  , ("te21_tparam_base", "template <typename T> class D : public T {}; int main() { return 0; }")
  , ("te22_unqual_dep_base", "template <typename T> class B { public: int x; }; template <typename T> class D : public B<T> { public: int f() { return x; } }; int main() { return 0; }")
  , ("te23_for_body_redecl", "int main() { for (int i = 0; i < 3; i = i + 1) { int i = 5; } return 0; }")
  , ("te24_dup_local", "int main() { int x = 1; int x = 2; return x; }")
  , ("te25_fn_redecl_param", "int f(int x) { int x = 2; return x; } int main() { return 0; }")
  , ("te26_dup_tparam", "template <typename T, typename T> class C {}; int main() { return 0; }")
  , ("te27_ctor_mismatch", "class A { public: B() {} }; int main() { return 0; }")
  , ("te28_dtor_mismatch", "class A { public: ~B() {} }; int main() { return 0; }")
  , ("te29_dup_cls_def", "class A {}; class A {}; int main() { return 0; }")
  , ("te30_field_method_clash", "class A { public: int x; int x() { return 0; } }; int main() { return 0; }")
  ]

/-! ## 2. Static semantics tests (100 total: 55 positive, 45 negative) -/

def staticPositives : List (String × String) :=
  [ ("s01_int_main", "int main() { return 0; }")
  , ("s02_arith_types", "int main() { int a = 1 + 2 - 3 * 4 / 2 % 5; return a; }")
  , ("s03_unary_ops", "int main() { int x = -(-3); bool b = !(!true); return x; }")
  , ("s04_rel_ops", "int main() { bool a = 1 < 2; bool b = 1 <= 2; bool c = 2 > 1; bool d = 2 >= 1; return 0; }")
  , ("s05_eq_ops_int_bool", "int main() { bool a = (1 == 2) != (true == false); return 0; }")
  , ("s06_eq_ops_ptr_null", "int main() { int* p = nullptr; bool a = p == nullptr; bool b = nullptr != p; return 0; }")
  , ("s07_logic_ops", "int main() { bool a = true && false || !false; return 0; }")
  , ("s08_cond_int", "int main() { return true ? 1 : 2; }")
  , ("s09_cond_bool", "int main() { bool b = false ? true : false; return 0; }")
  , ("s10_cond_lvalue", "int main() { int a = 1; int b = 2; (true ? a : b) = 9; return a; }")
  , ("s11_cond_ptr_null", "int main() { int* p = nullptr; int* q = true ? p : nullptr; return 0; }")
  , ("s12_auto_int_add", "int main() { auto x = 1 + 2; return x; }")
  , ("s13_auto_bool_cmp", "int main() { auto b = 1 < 2; return 0; }")
  , ("s14_auto_ptr_new", "int main() { auto p = new int[1](); delete[] p; return 0; }")
  , ("s15_ref_local_int", "int main() { int x = 1; int& r = x; r = 2; return x; }")
  , ("s16_ref_local_ptr", "int main() { int* p = nullptr; int*& r = p; r = new int[1](); delete[] p; return 0; }")
  , ("s17_ref_param_int", "void f(int& x) { x = 5; } int main() { int a = 0; f(a); return a; }")
  , ("s18_ref_param_base_ptr", "class B { public: virtual ~B() {} }; class D : public B {}; void f(B* p) { delete p; } int main() { D* d = new D(); f(d); return 0; }")
  , ("s19_ret_ref", "class P { public: int& pick(int& a, int& b) { return a; } }; int main() { P* p = new P(); int x = 1; int y = 2; p->pick(x, y) = 7; delete p; return x; }")
  , ("s20_void_return_empty", "void f() { return; } int main() { f(); return 0; }")
  , ("s21_void_return_void_call", "void f() {} void g() { return f(); } int main() { g(); return 0; }")
  , ("s22_discard_expr", "int f() { return 1; } int main() { f(); return 0; }")
  , ("s23_new_delete_int", "int main() { int* p = new int[1](); *p = 10; delete[] p; return 0; }")
  , ("s24_new_delete_bool", "int main() { bool* p = new bool[1](); *p = true; delete[] p; return 0; }")
  , ("s25_new_delete_arr_int", "int main() { int* a = new int[5](); a[0] = 3; delete[] a; return 0; }")
  , ("s26_new_delete_arr_zero", "int main() { int* a = new int[0](); delete[] a; return 0; }")
  , ("s27_new_delete_arr_const", "int main() { int* a = new int[(true ? 4 : 2) + 1](); delete[] a; return 0; }")
  , ("s28_new_arr_dyn_size", "int main() { int n = 4; int* a = new int[n](); delete[] a; return 0; }")
  , ("s29_ptr_deref_assign", "int main() { int* p = new int[1](); *p = 11; int r = *p; delete[] p; return r; }")
  , ("s30_overload_arity", "int f(int x) { return x; } int f(int x, int y) { return x + y; } int main() { return f(1) + f(2, 3); }")
  , ("s31_overload_type", "int f(int x) { return x; } int f(bool b) { return 0; } int main() { return f(1) + f(false); }")
  , ("s32_overload_ptr_null", "class A {}; class B {}; int f(A* a) { return 1; } int main() { return f(nullptr); }")
  , ("s33_fn_fwd_proto", "int add(int a, int b); int main() { return add(2, 3); } int add(int a, int b) { return a + b; }")
  , ("s34_cls_fwd_self_ptr", "class Node; class Node { public: int v; Node* next; }; int main() { Node* n = new Node(); n->next = nullptr; delete n; return 0; }")
  , ("s35_cls_priv_access_inside", "class A { int v; public: A(int x) { v = x; } int get() { return v; } }; int main() { A* a = new A(5); int r = a->get(); delete a; return r; }")
  , ("s36_cls_ctor_with_default", "class A { public: int v; A() { v = 0; } }; class B { public: int v; B(int x) { v = x; } }; int main() { A* a = new A(); B* b = new B(4); int r = a->v + b->v; delete a; delete b; return r; }")
  , ("s37_cls_default_ctor", "class A { public: int v; }; int main() { A* a = new A(); delete a; return 0; }")
  , ("s38_cls_inherit_upcast", "class B { public: virtual ~B() {} }; class D : public B {}; int main() { B* b = new D(); delete b; return 0; }")
  , ("s39_cls_inherit_chain3", "class A { public: virtual ~A() {} virtual int f() { return 1; } }; class B : public A { public: int f() override { return 2; } }; class C : public B { public: int f() override { return 3; } }; int main() { A* p = new C(); int r = p->f(); delete p; return r; }")
  , ("s40_cls_method_overload", "class A { public: int m(int x) { return x; } int m(bool b) { return 0; } }; int main() { A* a = new A(); int r = a->m(3) + a->m(true); delete a; return r; }")
  , ("s41_cls_op_arith_all", "class V { public: int x; V(int a) { x = a; } int operator+(int k) { return x + k; } int operator-(int k) { return x - k; } int operator*(int k) { return x * k; } int operator/(int k) { return x / k; } int operator%(int k) { return x % k; } }; int main() { V* v = new V(10); int r = ((*v) + 2) + ((*v) - 2) + ((*v) * 2) + ((*v) / 2) + ((*v) % 3); delete v; return r; }")
  , ("s42_cls_op_cmp_all", "class V { public: int x; V(int a) { x = a; } bool operator==(int k) { return x == k; } bool operator!=(int k) { return x != k; } bool operator<(int k) { return x < k; } bool operator<=(int k) { return x <= k; } bool operator>(int k) { return x > k; } bool operator>=(int k) { return x >= k; } }; int main() { V* v = new V(5); bool ok = ((*v) == 5) && ((*v) != 4) && ((*v) < 6) && ((*v) <= 5) && ((*v) > 4) && ((*v) >= 5); delete v; return ok ? 1 : 0; }")
  , ("s43_cls_op_index", "class S { public: int* d; S() { d = new int[2](); } ~S() { delete[] d; } int& operator[](int i) { return d[i]; } }; int main() { S* s = new S(); (*s)[0] = 9; int r = (*s)[0]; delete s; return r; }")
  , ("s44_tmpl_multi_inst", "template <typename T> class Box { public: T v; Box(T x) { v = x; } }; int main() { Box<int>* a = new Box<int>(1); Box<bool>* b = new Box<bool>(true); delete a; delete b; return 0; }")
  , ("s45_tmpl_nested_inst", "template <typename T> class Box { public: T v; }; int main() { Box<Box<int>*>* p = new Box<Box<int>*>(); p->v = nullptr; delete p; return 0; }")
  , ("s46_tmpl_ptr_param", "template <typename T> class Holder { public: T* p; }; int main() { Holder<int>* h = new Holder<int>(); h->p = new int[1](); delete[] h->p; delete h; return 0; }")
  , ("s47_tmpl_virtual", "template <typename T> class B { public: virtual ~B() {} virtual T get() { return 0; } }; template <typename T> class D : public B<T> { public: T get() override { return 1; } }; int main() { B<int>* p = new D<int>(); int r = p->get(); delete p; return r; }")
  , ("s48_ns_inherit_cross", "namespace A { class Base { public: virtual ~Base() {} }; } namespace B { class Der : public A::Base {}; } int main() { A::Base* p = new B::Der(); delete p; return 0; }")
  , ("s49_ns_tmpl_inst", "namespace N { template <typename T> class Pair { public: T a; T b; }; } int main() { N::Pair<int>* p = new N::Pair<int>(); p->a = 1; p->b = 2; delete p; return 0; }")
  , ("s50_for_shadow_outer", "int main() { int i = 5; for (int i = 0; i < 3; i = i + 1) { } return i; }")
  , ("s51_while_nested", "int main() { int i = 0; while (i < 2) { int j = 0; while (j < 2) { j = j + 1; } i = i + 1; } return i; }")
  , ("s52_ref_to_field", "class A { public: int v; }; int main() { A* a = new A(); int& r = a->v; r = 8; int res = a->v; delete a; return res; }")
  , ("s53_ref_to_arr_elem", "int main() { int* a = new int[2](); int& r = a[1]; r = 6; int res = a[1]; delete[] a; return res; }")
  , ("s54_ptr_eq_base_der", "class B { public: virtual ~B() {} }; class D : public B {}; int main() { D* d = new D(); B* b = d; bool eq = b == d; delete b; return eq ? 1 : 0; }")
  , ("s55_unused_param_ok", "int f(int x) { return 0; } int main() { return f(1); }")
  ]

def staticNegatives : List (String × String) :=
  [ ("sn01_no_main", "int foo() { return 0; }")
  , ("sn02_main_bool", "bool main() { return true; }")
  , ("sn03_main_void", "void main() { return; }")
  , ("sn04_main_param", "int main(int x) { return x; }")
  , ("sn05_add_int_bool", "int main() { return 1 + true; }")
  , ("sn06_sub_bool", "int main() { return true - false; }")
  , ("sn07_mul_ptr", "int main() { int* p = nullptr; return p * 2; }")
  , ("sn08_neg_bool", "int main() { return -true; }")
  , ("sn09_not_int", "int main() { bool b = !1; return 0; }")
  , ("sn10_and_int", "int main() { bool b = 1 && 2; return 0; }")
  , ("sn11_or_int", "int main() { bool b = 1 || 0; return 0; }")
  , ("sn12_lt_bool", "int main() { bool b = false < true; return 0; }")
  , ("sn13_eq_int_bool", "int main() { bool b = 1 == true; return 0; }")
  , ("sn14_eq_unrelated_ptrs", "class A {}; class B {}; int main() { A* a = nullptr; B* b = nullptr; bool e = a == b; return 0; }")
  , ("sn15_if_cond_int", "int main() { if (1) { } return 0; }")
  , ("sn16_while_cond_int", "int main() { while (1) { } return 0; }")
  , ("sn17_cond_cond_int", "int main() { return 1 ? 2 : 3; }")
  , ("sn18_cond_mismatch_branches", "int main() { auto x = true ? 1 : false; return 0; }")
  , ("sn19_assign_type_mismatch", "int main() { int x = 0; x = true; return x; }")
  , ("sn20_assign_rvalue", "int main() { 1 = 2; return 0; }")
  , ("sn21_decl_type_mismatch", "int main() { int x = true; return x; }")
  , ("sn22_ret_type_mismatch", "int main() { return true; }")
  , ("sn23_ret_empty_in_int", "int main() { return; }")
  , ("sn24_ret_val_in_void", "void f() { return 1; } int main() { return 0; }")
  , ("sn25_deref_int", "int main() { int x = 1; return *x; }")
  , ("sn26_index_int", "int main() { int x = 1; return x[0]; }")
  , ("sn27_index_bool_idx", "int main() { int* a = new int[2](); int r = a[true]; delete[] a; return r; }")
  , ("sn28_new_void", "int main() { void* p = new void(); return 0; }")
  , ("sn29_new_arr_bool_size", "int main() { int* a = new int[true](); delete[] a; return 0; }")
  , ("sn30_new_arr_neg_const", "int main() { int* a = new int[-1](); delete[] a; return 0; }")
  , ("sn31_delete_int", "int main() { int x = 1; delete x; return 0; }")
  , ("sn32_delete_nullptr", "int main() { delete nullptr; return 0; }")
  , ("sn33_ref_bind_rvalue", "int main() { int& r = 5; return r; }")
  , ("sn34_ref_bind_wrong_ty", "int main() { bool b = true; int& r = b; return 0; }")
  , ("sn35_auto_nullptr", "int main() { auto p = nullptr; return 0; }")
  , ("sn36_downcast_implicit", "class B {}; class D : public B {}; int main() { B* b = new B(); D* d = b; delete b; return 0; }")
  , ("sn37_private_field", "class A { int x; }; int main() { A* a = new A(); int r = a->x; delete a; return r; }")
  , ("sn38_private_method", "class A { int f() { return 1; } }; int main() { A* a = new A(); int r = a->f(); delete a; return r; }")
  , ("sn39_override_non_virtual", "class B { public: int f() { return 1; } }; class D : public B { public: int f() override { return 2; } }; int main() { return 0; }")
  , ("sn40_override_missing", "class B {}; class D : public B { public: int f() override { return 2; } }; int main() { return 0; }")
  , ("sn41_override_wrong_ret", "class B { public: virtual int f() { return 1; } }; class D : public B { public: bool f() override { return true; } }; int main() { return 0; }")
  , ("sn42_overload_ambig_null", "class A {}; class B {}; int f(A* a) { return 1; } int f(B* b) { return 2; } int main() { return f(nullptr); }")
  , ("sn43_missing_ctor_args", "class A { public: A(int x) {} }; int main() { A* a = new A(); delete a; return 0; }")
  , ("sn44_call_wrong_arg_ty", "int f(int x) { return x; } int main() { return f(true); }")
  , ("sn45_fwd_incomplete_new", "class X; int main() { X* p = new X(); delete p; return 0; } class X {};")
  ]

/-! ## 3. Dynamic semantics tests (100 total: 75 normal int, 20 runtime ErrKind, 5 static error) -/

def dynamicNormal : List (String × String × Int) :=
  [ ("d01_zero", "int main() { return 0; }", 0)
  , ("d02_pos", "int main() { return 123; }", 123)
  , ("d03_neg", "int main() { return -45; }", -45)
  , ("d04_add", "int main() { return 17 + 25; }", 42)
  , ("d05_sub", "int main() { return 50 - 8; }", 42)
  , ("d06_mul", "int main() { return 6 * 7; }", 42)
  , ("d07_div_pos", "int main() { return 84 / 2; }", 42)
  , ("d08_div_trunc_neg", "int main() { return -7 / 2; }", -3)
  , ("d09_mod_pos", "int main() { return 17 % 5; }", 2)
  , ("d10_mod_neg", "int main() { return -7 % 3; }", -1)
  , ("d11_prec_mul_add", "int main() { return 2 + 3 * 4; }", 14)
  , ("d12_prec_paren", "int main() { return (2 + 3) * 4; }", 20)
  , ("d13_unary_neg", "int main() { int x = 9; return -(-x); }", 9)
  , ("d14_cmp_lt", "int main() { return (3 < 5) ? 1 : 0; }", 1)
  , ("d15_cmp_le", "int main() { return (5 <= 5) ? 1 : 0; }", 1)
  , ("d16_cmp_gt", "int main() { return (5 > 5) ? 1 : 0; }", 0)
  , ("d17_cmp_ge", "int main() { return (5 >= 5) ? 1 : 0; }", 1)
  , ("d18_cmp_eq", "int main() { return (7 == 7) ? 1 : 0; }", 1)
  , ("d19_cmp_ne", "int main() { return (7 != 8) ? 1 : 0; }", 1)
  , ("d20_not_true", "int main() { return (!true) ? 1 : 0; }", 0)
  , ("d21_not_false", "int main() { return (!false) ? 1 : 0; }", 1)
  , ("d22_short_circuit_and", "int main() { return (false && (1 / 0 == 0)) ? 1 : 0; }", 0)
  , ("d23_short_circuit_or", "int main() { return (true || (1 / 0 == 0)) ? 1 : 0; }", 1)
  , ("d24_cond_true_only", "int main() { return true ? 11 : (1 / 0); }", 11)
  , ("d25_cond_false_only", "int main() { return false ? (1 / 0) : 22; }", 22)
  , ("d26_cond_lvalue_assign", "int main() { int a = 1; int b = 2; (false ? a : b) = 99; return a * 100 + b; }", 199)
  , ("d27_if_true", "int main() { int x = 1; if (true) { x = 5; } return x; }", 5)
  , ("d28_if_false", "int main() { int x = 1; if (false) { x = 5; } return x; }", 1)
  , ("d29_if_else_branch", "int main() { int x = 3; if (x > 5) { return 10; } else { return 20; } }", 20)
  , ("d30_while_sum", "int main() { int s = 0; int i = 1; while (i <= 10) { s = s + i; i = i + 1; } return s; }", 55)
  , ("d31_while_zero_iters", "int main() { int x = 7; while (false) { x = 0; } return x; }", 7)
  , ("d32_for_sum", "int main() { int s = 0; for (int i = 1; i <= 10; i = i + 1) { s = s + i; } return s; }", 55)
  , ("d33_for_nested_mult", "int main() { int s = 0; for (int i = 1; i <= 3; i = i + 1) { for (int j = 1; j <= 4; j = j + 1) { s = s + i * j; } } return s; }", 60)
  , ("d34_for_early_ret", "int main() { for (int i = 0; i < 10; i = i + 1) { if (i == 4) { return i; } } return 99; }", 4)
  , ("d35_scope_shadow", "int main() { int x = 10; { int x = 20; } return x; }", 10)
  , ("d36_scope_modify_outer", "int main() { int x = 10; { x = x + 5; } return x; }", 15)
  , ("d37_auto_basic", "int main() { auto a = 6; auto b = 7; return a * b; }", 42)
  , ("d38_fn_add", "int add(int a, int b) { return a + b; } int main() { return add(19, 23); }", 42)
  , ("d39_fn_rec_fact", "int fact(int n) { if (n <= 1) { return 1; } return n * fact(n - 1); } int main() { return fact(6); }", 720)
  , ("d40_fn_rec_fib", "int fib(int n) { if (n <= 1) { return n; } return fib(n - 1) + fib(n - 2); } int main() { return fib(8); }", 21)
  , ("d41_fn_mutual_via_fwd", "int isOdd(int n); int isEven(int n) { if (n == 0) { return 1; } return isOdd(n - 1); } int isOdd(int n) { if (n == 0) { return 0; } return isEven(n - 1); } int main() { return isEven(6) * 10 + isOdd(5); }", 11)
  , ("d42_fn_call_order", "int bump(int& s, int v) { s = s * 10 + v; return v; } int add(int a, int b) { return a + b; } int main() { int s = 0; add(bump(s, 1), bump(s, 2)); return s; }", 12)
  , ("d43_assign_rhs_first", "class H { public: int& slot(int& s, int& target) { s = s * 10 + 1; return target; } }; int bump(int& s, int v) { s = s * 10 + v; return v; } int main() { H* h = new H(); int s = 0; int t = 0; h->slot(s, t) = bump(s, 2); delete h; return s; }", 21)
  , ("d44_ref_swap", "void swap(int& a, int& b) { int t = a; a = b; b = t; } int main() { int x = 3; int y = 7; swap(x, y); return x * 10 + y; }", 73)
  , ("d45_ref_local_alias", "int main() { int x = 5; int& r = x; r = r + 3; return x; }", 8)
  , ("d46_ref_return_assign", "class H { public: int& pick(int& a, int& b, bool left) { if (left) { return a; } return b; } }; int main() { H* h = new H(); int x = 1; int y = 2; h->pick(x, y, false) = 8; delete h; return x * 10 + y; }", 18)
  , ("d47_new_delete_int", "int main() { int* p = new int[1](); *p = 7; *p = *p * 6; int r = *p; delete[] p; return r; }", 42)
  , ("d48_new_default_int", "int main() { int* p = new int[1](); int r = *p; delete[] p; return r; }", 0)
  , ("d49_arr_sum", "int main() { int* a = new int[5](); for (int i = 0; i < 5; i = i + 1) { a[i] = i + 1; } int s = 0; for (int i = 0; i < 5; i = i + 1) { s = s + a[i]; } delete[] a; return s; }", 15)
  , ("d50_arr_zero_len", "int main() { int* a = new int[0](); delete[] a; return 3; }", 3)
  , ("d51_ptr_null_eq", "int main() { int* p = nullptr; return (p == nullptr) ? 1 : 0; }", 1)
  , ("d52_ptr_same_eq", "int main() { int* p = new int[1](); int* q = p; bool eq = (p == q); delete[] p; return eq ? 1 : 0; }", 1)
  , ("d53_ptr_diff_ne", "int main() { int* p = new int[1](); int* q = new int[1](); bool ne = (p != q); delete[] p; delete[] q; return ne ? 1 : 0; }", 1)
  , ("d54_cls_counter", "class C { public: int n; C() { n = 0; } void inc() { n = n + 1; } }; int main() { C* c = new C(); c->inc(); c->inc(); int r = c->n; delete c; return r; }", 2)
  , ("d55_cls_ctor_args", "class P { public: int x; int y; P(int a, int b) { x = a; y = b; } int sum() { return x + y; } }; int main() { P* p = new P(13, 29); int r = p->sum(); delete p; return r; }", 42)
  , ("d56_cls_ctor_early_ret", "class C { public: int x; C() { x = 4; return; } }; int main() { C* c = new C(); int r = c->x; delete c; return r; }", 4)
  , ("d57_cls_ctor_order", "class B { public: int log; B() { log = 1; } }; class D : public B { public: D() { log = log * 10 + 2; } }; int main() { D* d = new D(); int r = d->log; delete d; return r; }", 12)
  , ("d58_cls_dtor_order", "class B { public: int* log; B() {} virtual ~B() { *log = *log * 10 + 1; } }; class D : public B { public: D(int* p) { log = p; } ~D() { *log = *log * 10 + 2; } }; int main() { int* log = new int[1](); B* b = new D(log); delete b; int r = *log; delete[] log; return r; }", 21)
  , ("d59_cls_virtual_dispatch", "class B { public: virtual ~B() {} virtual int f() { return 1; } }; class D : public B { public: int f() override { return 9; } }; int main() { B* b = new D(); int r = b->f(); delete b; return r; }", 9)
  , ("d60_cls_static_dispatch", "class B { public: virtual ~B() {} int f() { return 1; } }; class D : public B { public: int f() { return 9; } }; int main() { B* b = new D(); int r = b->f(); delete b; return r; }", 1)
  , ("d61_cls_override_chain", "class A { public: virtual ~A() {} virtual int f() { return 1; } }; class B : public A { public: int f() override { return 2; } }; class C : public B { public: int f() override { return 3; } }; int main() { A* a = new B(); A* b = new C(); int r = a->f() * 10 + b->f(); delete a; delete b; return r; }", 23)
  , ("d62_cls_cdtor_vcall_base", "class B { public: int v; virtual int id() { return 1; } B() { v = id(); } virtual ~B() {} }; class D : public B { public: int id() override { return 2; } D() {} }; int main() { D* d = new D(); int r = d->v * 10 + d->id(); delete d; return r; }", 12)
  , ("d63_cls_op_plus", "class N { public: int v; N(int x) { v = x; } int operator+(int k) { return v + k; } }; int main() { N* n = new N(30); int r = (*n) + 12; delete n; return r; }", 42)
  , ("d64_cls_op_sub", "class N { public: int v; N(int x) { v = x; } int operator-(int k) { return v - k; } }; int main() { N* n = new N(50); int r = (*n) - 8; delete n; return r; }", 42)
  , ("d65_cls_op_mul", "class N { public: int v; N(int x) { v = x; } int operator*(int k) { return v * k; } }; int main() { N* n = new N(6); int r = (*n) * 7; delete n; return r; }", 42)
  , ("d66_cls_op_eq_lt", "class N { public: int v; N(int x) { v = x; } bool operator==(int k) { return v == k; } bool operator<(int k) { return v < k; } }; int main() { N* n = new N(5); int r = (((*n) == 5) ? 10 : 0) + (((*n) < 9) ? 1 : 0); delete n; return r; }", 11)
  , ("d67_cls_op_index", "class A { public: int* p; A() { p = new int[3](); } ~A() { delete[] p; } int& operator[](int i) { return p[i]; } }; int main() { A* a = new A(); (*a)[1] = 33; int r = (*a)[1]; delete a; return r; }", 33)
  , ("d68_tmpl_box_int", "template <typename T> class Box { public: T v; Box(T x) { v = x; } T get() { return v; } }; int main() { Box<int>* b = new Box<int>(77); int r = b->get(); delete b; return r; }", 77)
  , ("d69_tmpl_pair", "template <typename A, typename B> class Pair { public: A a; B b; Pair(A x, B y) { a = x; b = y; } }; int main() { Pair<int, bool>* p = new Pair<int, bool>(9, true); int r = p->b ? p->a : 0; delete p; return r; }", 9)
  , ("d70_tmpl_ns_box", "namespace M { template <typename T> class Box { public: T v; Box(T x) { v = x; } }; } int main() { M::Box<int>* b = new M::Box<int>(15); int r = b->v; delete b; return r; }", 15)
  , ("d71_overload_dispatch", "int f(int x) { return x + 1; } int f(bool b) { return b ? 10 : 20; } int main() { return f(5) + f(true); }", 16)
  , ("d72_cls_method_hides_fn", "int f() { return 1; } class C { public: int f() { return 9; } int g() { return f(); } }; int main() { C* c = new C(); int r = c->g(); delete c; return r; }", 9)
  , ("d73_for_ref_init", "int main() { int k = 0; for (int& r = k; r < 5; r = r + 1) { } return k; }", 5)
  , ("d74_int32_max_ok", "int main() { return 2147483647; }", 2147483647)
  , ("d75_discard_uninit_lval", "class A { public: int x; }; int main() { A* a = new A(); a->x; delete a; return 6; }", 6)
  ]

def dynamicErrs : List (String × String × ErrKind) :=
  [ ("de01_div_zero", "int main() { return 1 / 0; }", .divByZero)
  , ("de02_mod_zero", "int main() { return 5 % 0; }", .divByZero)
  , ("de03_add_overflow", "int main() { return 2147483647 + 1; }", .overflow)
  , ("de04_sub_overflow", "int main() { int m = -2147483647 - 1; return m - 1; }", .overflow)
  , ("de05_mul_overflow", "int main() { return 100000 * 100000; }", .overflow)
  , ("de06_neg_min_int", "int main() { int m = -2147483647 - 1; return -m; }", .overflow)
  , ("de07_min_div_neg1", "int main() { int m = -2147483647 - 1; return m / -1; }", .overflow)
  , ("de08_min_mod_neg1", "int main() { int m = -2147483647 - 1; return m % -1; }", .overflow)
  , ("de09_null_deref", "int main() { int* p = nullptr; return *p; }", .nullDeref)
  , ("de10_null_index", "int main() { int* p = nullptr; return p[0]; }", .nullDeref)
  , ("de11_null_field", "class A { public: int x; }; int main() { A* a = nullptr; return a->x; }", .nullDeref)
  , ("de12_empty_arr_deref", "int main() { int* a = new int[0](); int r = *a; delete[] a; return r; }", .emptyArrayDeref)
  , ("de13_oob_high", "int main() { int* a = new int[3](); int r = a[3]; delete[] a; return r; }", .outOfBounds)
  , ("de14_oob_neg", "int main() { int* a = new int[3](); int r = a[-1]; delete[] a; return r; }", .outOfBounds)
  , ("de15_neg_arr_size", "int main() { int n = -2; int* a = new int[n](); delete[] a; return 0; }", .negativeArraySize)
  , ("de16_uninit_field_read", "class A { public: int x; A() {} }; int main() { A* a = new A(); int r = a->x; delete a; return r; }", .uninitRead)
  , ("de17_double_delete", "int main() { int* p = new int[1](); delete[] p; delete[] p; return 0; }", .danglingLoc)
  , ("de18_nonvirtual_delete", "class B { public: int x; }; class D : public B {}; int main() { B* b = new D(); delete b; return 0; }", .nonVirtualDelete)
  , ("de19_dangling_ref_bind", "class A { public: int x; }; int main() { A* a = new A(); int& r = a->x; delete a; int& r2 = r; return 0; }", .danglingRef)
  , ("de20_missing_return", "int f(bool b) { if (b) { return 1; } } int main() { return f(false); }", .missingReturn)
  ]

def dynamicStaticErrs : List (String × String) :=
  [ ("ds01_type_err", "int main() { return true; }")
  , ("ds02_undecl_var", "int main() { return nope; }")
  , ("ds03_ambig_overload", "class A {}; class B {}; int f(A* a) { return 1; } int f(B* b) { return 2; } int main() { return f(nullptr); }")
  , ("ds04_override_nonvirt", "class B { public: int f() { return 1; } }; class D : public B { public: int f() override { return 2; } }; int main() { return 0; }")
  , ("ds05_parse_err", "int main() { /* bad */ return 0; }")
  ]

#eval show IO Unit from do
  let mut fails : Array String := #[]

  let mut trCount := 0
  for (tag, src) in transformPositives do
    try trOk tag src catch e => fails := fails.push e.toString
    trCount := trCount + 1
  for (tag, src) in transformParseErrs do
    try trParseErr tag src catch e => fails := fails.push e.toString
    trCount := trCount + 1
  for (tag, src) in transformErrs do
    try trErr tag src catch e => fails := fails.push e.toString
    trCount := trCount + 1

  let mut stCount := 0
  for (tag, src) in staticPositives do
    try chkOk tag src catch e => fails := fails.push e.toString
    stCount := stCount + 1
  for (tag, src) in staticNegatives do
    try chkErr tag src catch e => fails := fails.push e.toString
    stCount := stCount + 1

  let mut dyCount := 0
  for (tag, src, want) in dynamicNormal do
    try dynInt tag src want catch e => fails := fails.push e.toString
    dyCount := dyCount + 1
  for (tag, src, want) in dynamicErrs do
    try dynErr tag src want catch e => fails := fails.push e.toString
    dyCount := dyCount + 1
  for (tag, src) in dynamicStaticErrs do
    try dynStaticErr tag src catch e => fails := fails.push e.toString
    dyCount := dyCount + 1

  let total := trCount + stCount + dyCount
  if fails.size > 0 then
    for msg in fails do
      IO.eprintln msg
    throw (IO.userError s!"Suite300: {total - fails.size}/{total} passed, {fails.size} FAILED")
  IO.println s!"Suite300: {total}/300 passed (transform={trCount}, static={stCount}, dynamic={dyCount})"

end Suite300
