import CoreCpp

/-!
# 100 tests for Bare Core C++ (`B`)

* Tests 1–30: concrete LL(1) grammar round trip, valid `B` programs and
  syntactically rejected constructs via `LL1.Grammar.parse`.
* Tests 31–55: type predicates and substitution, core constant expression
  evaluation (`constEval`) and template specialization closure (`Inst(P)`).
* Tests 56–70: class table `𝒞(P)` and function table `Φ(P)` operations.
* Tests 71–85: kernel-checked positive derivations of `⊢ P ⇒ Δ` (`ProgCheck`).
* Tests 86–100: kernel-checked refutations of ill-formed and ill-typed programs
  (`∀ Δ, ¬ ProgCheck P Δ`).

Run from the repository root with `lake env lean tests/BareTest.lean`.
-/

namespace BareTest

open LL1 LL1.EbnfFile
open CoreCpp.Bare
open CoreCpp.Bare.Grammar
open CoreCpp.Bare.Static

/-! ## Minimal scanner for testing `CoreCpp.Bare.Grammar.table` -/

private def bareKeywords : List String :=
  [ "namespace", "template", "typename", "class", "public", "private"
  , "virtual", "override", "operator", "int", "bool", "void"
  , "if", "else", "while", "return", "delete", "auto"
  , "true", "false", "nullptr", "this", "new", "for" ]

private def bareSyms2 : List String :=
  [ "::", "==", "!=", "<=", ">=", "&&", "||", "->" ]

private def bareSyms1 : List String :=
  [ "{", "}", "(", ")", "[", "]", "<", ">", ";", ":", ",", "."
  , "+", "-", "*", "/", "%", "!", "=", "&", "?", "~" ]

private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
private def isIdChar  (c : Char) : Bool := c.isAlphanum || c == '_'

private def takeWhileChars (p : Char → Bool) : List Char → String × List Char
  | [] => ("", [])
  | c :: cs =>
    if p c then
      let (s, rest) := takeWhileChars p cs
      (String.singleton c ++ s, rest)
    else ("", c :: cs)

private def matchSym (syms : List String) (cs : List Char) : Option (String × List Char) :=
  syms.findSome? fun s =>
    if cs.take s.length == s.toList then some (s, cs.drop s.length) else none

private partial def scanChars : List Char → List Term → Except String (List Term)
  | [], acc => .ok acc.reverse
  | c :: rest, acc =>
    if c.isWhitespace then scanChars rest acc
    else if c.isDigit then
      let (_, rest') := takeWhileChars Char.isDigit (c :: rest)
      scanChars rest' (.intLit :: acc)
    else if isIdStart c then
      let (name, rest') := takeWhileChars isIdChar (c :: rest)
      let tok :=
        if bareKeywords.contains name then .kw name
        else if name.front.isUpper then .typeId
        else .varId
      scanChars rest' (tok :: acc)
    else
      match matchSym bareSyms2 (c :: rest) with
      | some (s, rest') => scanChars rest' (.sym s :: acc)
      | none =>
        match matchSym bareSyms1 (c :: rest) with
        | some (s, rest') => scanChars rest' (.sym s :: acc)
        | none => .error s!"unexpected character '{c}'"

private def markNs : List Term → List Term
  | [] => []
  | .typeId :: .sym "::" :: rest => .nsId :: .sym "::" :: markNs rest
  | .varId  :: .sym "::" :: rest => .nsId :: .sym "::" :: markNs rest
  | t :: rest => t :: markNs rest

/-- Scan a `B` source string and parse it with the LL(1) table of `B`. -/
def parseBare (src : String) : Bool :=
  match scanChars src.toList [] with
  | .error _ => false
  | .ok toks =>
    match grammar.parse table id (markNs toks) with
    | .ok deriv => (grammar.tree (markNs toks) deriv).isSome
    | .error _ => false

/-- Check helper used by executable tests 1–70. -/
def expect (n : Nat) (cond : Bool) (desc : String) : IO Unit :=
  unless cond do throw (IO.userError s!"Test {n} failed: {desc}")

/-- Strip leading EBNF comments from `grammar/bare-core-cpp.ebnf`. -/
def ebnfBody (src : String) : String :=
  let lines := src.splitOn "\n"
  "\n".intercalate (lines.dropWhile fun l => l.startsWith "(*" || l.isEmpty)

/-! ## AST helper shorthands -/

private def qn (name : String) (ns : List String := []) : QualName := ⟨ns, name⟩
private def ck (name : String) (targs : List Ty := []) (ns : List String := []) : ClassKey :=
  ⟨⟨ns, name⟩, targs⟩
private def cTy (name : String) (targs : List Ty := []) (ns : List String := []) : Ty :=
  .cls ⟨ns, name⟩ targs
private def valP (t : Ty) (x : String) : Param := ⟨⟨t, false⟩, x⟩
private def refP (t : Ty) (x : String) : Param := ⟨⟨t, true⟩, x⟩
private def vPT (t : Ty) : ParamTy := ⟨t, false⟩
private def rPT (t : Ty) : ParamTy := ⟨t, true⟩

/-! ## Tests 1–30: Grammar round trip and LL(1) parsing -/

def runGrammarTests : IO Nat := do
  let ebnfPath := "grammar/bare-core-cpp.ebnf"
  let src ← IO.FS.readFile ebnfPath
  let rawRules ← load ebnfPath
  let fromFile := ofEbnf rawRules

  -- Test 1: generated GrammarRules.lean matches ebnf2lean output
  let gen := CoreCpp.Grammar.leanModule ebnfPath
    (CoreCpp.Grammar.ofEbnf rawRules)
    "CoreCpp.Bare.GrammarTerm" "CoreCpp.Bare.Grammar"
  expect 1 (gen == (← IO.FS.readFile "CoreCpp/Bare/GrammarRules.lean"))
    "CoreCpp/Bare/GrammarRules.lean matches generator"

  -- Test 2: rendering GrammarRules back to EBNF matches bare-core-cpp.ebnf
  expect 2 (renderRules classes (toEbnf rules) == ebnfBody src)
    "EBNF round trip matches grammar/bare-core-cpp.ebnf"

  -- Test 3: BNF from file matches compiled grammar and is LL(1)
  expect 3 ((translate "Program" fromFile).prods == grammar.prods &&
            (translate "Program" fromFile).isLL1)
    "translated grammar matches and is LL(1)"

  -- Test 4: minimal program
  expect 4 (parseBare "int main() { return 0; }") "minimal program"

  -- Test 5: class forward declaration and class definition
  expect 5 (parseBare "class Node; class Node { public: int value; }; int main() { return 0; }")
    "class forward declaration and definition"

  -- Test 6: single inheritance with globally qualified base
  expect 6 (parseBare "class Base { }; class Derived : public ::Base { }; int main() { return 0; }")
    "single inheritance"

  -- Test 7: nested namespaces and globally qualified class name
  expect 7 (parseBare
    "namespace Geo { namespace Inner { class Point { public: int x; }; } }
     int main() { ::Geo::Inner::Point* p = nullptr; return 0; }")
    "nested namespaces and qualified class name"

  -- Test 8: class template and nested specialization
  expect 8 (parseBare
    "template <typename T> class Box { public: T value; };
     int main() { ::Box<::Box<int>*>* b = new ::Box<::Box<int>*>(); return 0; }")
    "class template and nested specialization"

  -- Test 9: multi-parameter class template
  expect 9 (parseBare
    "template <typename K, typename V> class Pair { public: K key; V val; };
     int main() { return 0; }")
    "multi-parameter class template"

  -- Test 10: virtual method, override, constructor, virtual destructor
  expect 10 (parseBare
    "class Shape {
       public:
         Shape() { }
         virtual ~Shape() { }
         virtual int area() { return 0; }
     };
     class Square : public ::Shape {
       private:
         int side;
       public:
         Square(int s) { (*this).side = s; }
         int area() override { return (*this).side * (*this).side; }
     };
     int main() { return 0; }")
    "virtual, override, ctor, virtual dtor"

  -- Test 11: operator members (+, ==, <, [])
  expect 11 (parseBare
    "class Vec {
       private:
         int* data;
       public:
         int operator+(int k) { return k; }
         bool operator==(int k) { return k == 0; }
         bool operator<(int k) { return 0 < k; }
         int& operator[](int i) { return (*this).data[i]; }
     };
     int main() { return 0; }")
    "operator members"

  -- Test 12: function forward declarations and overloading
  expect 12 (parseBare
    "int inc(int x);
     int inc(int& x);
     int inc(int x) { return x + 1; }
     int inc(int& x) { x = x + 1; return x; }
     int main() { return 0; }")
    "function forward decls and overloading"

  -- Test 13: multi-level pointers
  expect 13 (parseBare
    "class Node { public: ::Node** links; };
     int main() { int** p = new int*[4](); delete[] p; return 0; }")
    "multi-level pointers"

  -- Test 14: built-in array creation, indexing and delete[]
  expect 14 (parseBare
    "int main() {
       int* a = new int[10]();
       a[0] = 42;
       int x = a[0];
       delete[] a;
       return x;
     }")
    "built-in arrays"

  -- Test 15: new object, dereference, field access, method call and delete
  expect 15 (parseBare
    "class Box { public: int v; int get() { return (*this).v; } };
     int main() {
       ::Box* b = new ::Box();
       (*b).v = 7;
       int r = (*b).get();
       delete b;
       return r;
     }")
    "new, deref, field, method call, delete"

  -- Test 16: if-else, while, nested blocks
  expect 16 (parseBare
    "int main() {
       int i = 0;
       while (i < 10) {
         if (i == 5) { i = i + 2; } else { i = i + 1; }
       }
       { int t = i; t = t + 1; }
       return i;
     }")
    "if-else, while, nested blocks"

  -- Test 17: auto, local value and reference declarations, assignment
  expect 17 (parseBare
    "class Node { public: int x; };
     int main() {
       int a = 1;
       int& r = a;
       auto b = r;
       ::Node* p = new ::Node();
       ::Node& n = *p;
       n.x = b;
       delete p;
       return a;
     }")
    "auto and reference declarations"

  -- Test 18: conditional, logical, comparison, arithmetic, unary precedence
  expect 18 (parseBare
    "int main() {
       bool f = !false && (1 < 2 || 3 >= 4) && (1 == 1) && (2 != 3);
       int x = f ? -1 + 2 * 3 - 4 / 2 + 5 % 2 : 0;
       return x;
     }")
    "operator precedence and conditional"

  -- Test 19: implicit private members before visibility sections
  expect 19 (parseBare
    "class Counter {
       int secret;
       public:
         int read() { return (*this).secret; }
       private:
         int hidden;
     };
     int main() { return 0; }")
    "members before visibility section"

  -- Test 20: void functions with bare return and return of void expression
  expect 20 (parseBare
    "void noop() { return; }
     void relay() { return noop(); }
     int main() { relay(); return 0; }")
    "void return forms"

  -- Test 21: reject for loop
  expect 21 (!parseBare "int main() { for (int i = 0; i < 5; i = i + 1) { } return 0; }")
    "reject for loop"

  -- Test 22: reject if without else
  expect 22 (!parseBare "int main() { if (true) { return 1; } return 0; }")
    "reject if without else"

  -- Test 23: reject arrow operator ->
  expect 23 (!parseBare "class Node { public: int x; }; int main() { ::Node* p = nullptr; return p->x; }")
    "reject arrow operator"

  -- Test 24: reject function inside namespace
  expect 24 (!parseBare "namespace N { int helper() { return 1; } } int main() { return 0; }")
    "reject function inside namespace"

  -- Test 25: reject unqualified base class name (missing ::)
  expect 25 (!parseBare "class Base { }; class Derived : public Base { }; int main() { return 0; }")
    "reject unqualified base class"

  -- Test 26: reject virtual field
  expect 26 (!parseBare "class A { public: virtual int x; }; int main() { return 0; }")
    "reject virtual field"

  -- Test 27: reject virtual constructor
  expect 27 (!parseBare "class A { public: virtual A() { } }; int main() { return 0; }")
    "reject virtual constructor"

  -- Test 28: reject override on destructor
  expect 28 (!parseBare "class A { public: ~A() override { } }; int main() { return 0; }")
    "reject override on destructor"

  -- Test 29: reject new int[n] without ()
  expect 29 (!parseBare "int main() { int* a = new int[5]; return 0; }")
    "reject new array without ()"

  -- Test 30: reject override on operator member
  expect 30 (!parseBare "class A { public: int operator+(int x) override { return x; } }; int main() { return 0; }")
    "reject override on operator member"

  -- Audit regressions: ExprStatement ternary+assign, new as UnaryExpr, reference field
  expect 101 (!parseBare "int main() { int b = 1; int c = 2; true ? b : c = 5; return b; }")
    "reject c ? a : b = 5 divergence"
  expect 102 (!parseBare "int main() { return new int[5]()[0]; }")
    "reject new int[5]()[0] without parens"
  expect 103 (!parseBare "class A { public: int& x; }; int main() { return 0; }")
    "reject reference field int& x;"

  return 33

/-! ## Tests 31–55: `Ty`, `constEval` and `Inst(P)` -/

private def mkInt (z : Nat) : Expr := .intLit z
private def mkBin (op : BinOp) (l r : Expr) : Expr := .binop op l r 0

/-- Build a finite chain of templates `T₀` → `T₁` → … → `Tₙ` of length `n`. -/
private def mkTemplateChain (n : Nat) : Program :=
  let tmpls := (List.range n).map fun i =>
    let nextField : List Member :=
      if i + 1 < n then
        [.field .pub (.ptr (cTy s!"T{i + 1}" [.ptr (.tparam "X")])) "next"]
      else []
    Decl.tmplDef ["X"] s!"T{i}" none nextField
  let mainFn := Decl.fnDef .int "main" []
    [ .decl (.ptr (cTy "T0" [.int])) "p" .nullptr
    , .ret (.intLit 0) ]
  tmpls ++ [mainFn]

def runTyConstInstTests : IO Nat := do
  -- Test 31: Ty.noVoid
  expect 31
    (Ty.int.noVoid && Ty.bool.noVoid && (Ty.ptr .int).noVoid &&
     !Ty.void.noVoid && !(Ty.ptr .void).noVoid && !(Ty.ptr (.ptr .void)).noVoid &&
     !(cTy "Box" [.void]).noVoid && !(cTy "Box" [.ptr .void]).noVoid)
    "Ty.noVoid rejects void everywhere"

  -- Test 32: Ty.isConcrete
  expect 32
    (Ty.int.isConcrete && (Ty.ptr (cTy "Box" [.int])).isConcrete &&
     !(Ty.tparam "T").isConcrete && !(Ty.ptr (.tparam "T")).isConcrete &&
     !(cTy "Box" [.tparam "T"]).isConcrete && !Ty.nullT.isConcrete &&
     !(Ty.ptr .nullT).isConcrete)
    "Ty.isConcrete rejects tparam and nullT"

  -- Test 33: Ty.isValueTy / Ty.isElem
  expect 33
    (Ty.int.isValueTy && Ty.bool.isValueTy && (Ty.ptr .int).isValueTy &&
     (Ty.ptr (cTy "Node")).isValueTy && (Ty.ptr (.ptr .int)).isElem &&
     !Ty.void.isValueTy && !(Ty.ptr .void).isValueTy && !(cTy "Node").isValueTy &&
     !Ty.nullT.isValueTy && !(Ty.tparam "T").isValueTy)
    "Ty.isValueTy and Ty.isElem"

  -- Test 34: Ty.subst nested substitution
  let sub := [("K", Ty.int), ("V", Ty.bool)]
  let mapTy := cTy "Map" [.tparam "K", .ptr (cTy "Box" [.tparam "V"])]
  expect 34 (mapTy.subst sub == cTy "Map" [.int, .ptr (cTy "Box" [.bool])])
    "Ty.subst nested template arguments"

  -- Test 35: Ty.specializations extracts outer and nested specializations
  let nested := cTy "Outer" [.ptr (cTy "Inner" [.int])]
  expect 35 (nested.specializations == [ck "Outer" [.ptr (cTy "Inner" [.int])], ck "Inner" [.int]])
    "Ty.specializations extracts outer and nested"

  -- Test 36: constEval int literals and INT_MAX boundary
  expect 36
    (constEval (mkInt 0) == some (.int 0) &&
     constEval (mkInt 2147483647) == some (.int 2147483647) &&
     constEval (mkInt 2147483648) == none)
    "constEval integer literal bounds"

  -- Test 37: constEval unary - and !, including -INT_MIN overflow
  let intMinExpr := mkBin .sub (.unop .neg (mkInt 2147483647)) (mkInt 1)
  expect 37
    (constEval (.unop .neg (mkInt 42)) == some (.int (-42)) &&
     constEval (.unop .not (.boolLit true)) == some (.bool false) &&
     constEval intMinExpr == some (.int (-2147483648)) &&
     constEval (.unop .neg intMinExpr) == none)
    "constEval unary operators and -INT_MIN overflow"

  -- Test 38: constEval binary arithmetic and C++ truncation toward zero
  expect 38
    (constEval (mkBin .add (mkInt 10) (mkInt 5)) == some (.int 15) &&
     constEval (mkBin .sub (mkInt 3) (mkInt 10)) == some (.int (-7)) &&
     constEval (mkBin .mul (mkInt 6) (mkInt 7)) == some (.int 42) &&
     constEval (mkBin .div (.unop .neg (mkInt 7)) (mkInt 2)) == some (.int (-3)) &&
     constEval (mkBin .mod (.unop .neg (mkInt 7)) (mkInt 2)) == some (.int (-1)))
    "constEval arithmetic and truncation toward zero"

  -- Test 39: constEval signed 32-bit overflow returns none
  expect 39
    (constEval (mkBin .add (mkInt 2147483647) (mkInt 1)) == none &&
     constEval (mkBin .sub (.unop .neg (mkInt 2147483647)) (mkInt 2)) == none &&
     constEval (mkBin .mul (mkInt 50000) (mkInt 50000)) == none)
    "constEval 32-bit overflow yields none"

  -- Test 40: constEval division/mod by zero and INT_MIN / -1, INT_MIN % -1
  expect 40
    (constEval (mkBin .div (mkInt 1) (mkInt 0)) == none &&
     constEval (mkBin .mod (mkInt 1) (mkInt 0)) == none &&
     constEval (mkBin .div intMinExpr (.unop .neg (mkInt 1))) == none &&
     constEval (mkBin .mod intMinExpr (.unop .neg (mkInt 1))) == none)
    "constEval div/mod by zero and INT_MIN / -1"

  -- Test 41: constEval relational and equality operators
  expect 41
    (constEval (mkBin .lt (mkInt 2) (mkInt 3)) == some (.bool true) &&
     constEval (mkBin .le (mkInt 3) (mkInt 3)) == some (.bool true) &&
     constEval (mkBin .gt (mkInt 2) (mkInt 3)) == some (.bool false) &&
     constEval (mkBin .ge (mkInt 3) (mkInt 2)) == some (.bool true) &&
     constEval (mkBin .eq (.boolLit true) (.boolLit false)) == some (.bool false) &&
     constEval (mkBin .ne (.boolLit true) (.boolLit false)) == some (.bool true) &&
     constEval (mkBin .eq .nullptr .nullptr) == some (.bool true) &&
     constEval (mkBin .ne .nullptr .nullptr) == some (.bool false))
    "constEval relational and equality"

  -- Test 42: constEval short-circuit && and ||
  let divZeroEq := mkBin .eq (mkBin .div (mkInt 1) (mkInt 0)) (mkInt 0)
  expect 42
    (constEval (.and (.boolLit false) divZeroEq) == some (.bool false) &&
     constEval (.or (.boolLit true) divZeroEq) == some (.bool true) &&
     constEval (.and (.boolLit true) divZeroEq) == none &&
     constEval (.or (.boolLit false) divZeroEq) == none)
    "constEval short-circuit && and ||"

  -- Test 43: constEval short-circuit conditional
  let divZero := mkBin .div (mkInt 1) (mkInt 0)
  expect 43
    (constEval (.cond (.boolLit true) (mkInt 5) divZero 0) == some (.int 5) &&
     constEval (.cond (.boolLit false) divZero (.unop .neg (mkInt 1)) 0) == some (.int (-1)) &&
     constEval (.cond (.boolLit true) divZero (mkInt 5) 0) == none)
    "constEval short-circuit conditional"

  -- Test 44: constEval returns none on non-constant expressions
  expect 44
    (constEval (.var "x") == none &&
     constEval .this == none &&
     constEval (.call "f" [] 0) == none &&
     constEval (.deref (.var "p")) == none &&
     constEval (.field (.var "o") "g") == none &&
     constEval (.index (.var "a") (mkInt 0) 0) == none &&
     constEval (.newObj (cTy "A") [] 0) == none &&
     constEval (.newArr .int (mkInt 1) 0) == none)
    "constEval rejects non-constant expressions"

  -- Test 45: computeInst on template-free program
  let noTmplProg : Program := [.fnDef .int "main" [] [.ret (mkInt 0)]]
  expect 45 (computeInst noTmplProg == some []) "computeInst empty"

  -- Test 46: computeInst single specialization
  let boxProg : Program :=
    [ .tmplDef ["T"] "Box" none [.field .pub (.tparam "T") "val"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Box" [.int])) "b" .nullptr, .ret (mkInt 0)] ]
  expect 46 (computeInst boxProg == some [ck "Box" [.int]]) "computeInst single specialization"

  -- Test 47: computeInst transitive closure A<int> -> B<int*> -> C<bool>
  let transProg : Program :=
    [ .tmplDef ["T"] "C" none [.field .pub (.tparam "T") "v"]
    , .tmplDef ["T"] "B" none [.field .pub (.ptr (cTy "C" [.bool])) "c"]
    , .tmplDef ["T"] "A" none [.field .pub (.ptr (cTy "B" [.ptr (.tparam "T")])) "b"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "A" [.int])) "a" .nullptr, .ret (mkInt 0)] ]
  expect 47
    (computeInst transProg == some [ck "A" [.int], ck "B" [.ptr .int], ck "C" [.bool]])
    "computeInst transitive closure"

  -- Test 48: computeInst self-referential finite closure Node<int> -> Node<int>*
  let selfProg : Program :=
    [ .tmplDef ["T"] "Node" none
        [.field .pub (.tparam "T") "val", .field .pub (.ptr (cTy "Node" [.tparam "T"])) "next"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Node" [.int])) "n" .nullptr, .ret (mkInt 0)] ]
  expect 48 (computeInst selfProg == some [ck "Node" [.int]]) "computeInst finite self-reference"

  -- Test 49: computeInst from base clause and nested template args
  let baseSpecProg : Program :=
    [ .tmplDef ["T"] "Tag" none [.field .pub (.tparam "T") "v"]
    , .tmplDef ["U"] "Base" none [.field .pub (.ptr (.tparam "U")) "u"]
    , .clsDef "Derived" (some (ck "Base" [cTy "Tag" [.int]])) []
    , .fnDef .int "main" [] [.ret (mkInt 0)] ]
  expect 49
    (computeInst baseSpecProg == some [ck "Base" [cTy "Tag" [.int]], ck "Tag" [.int]])
    "computeInst base clause and nested args"

  -- Test 50: computeInst fails on template arity mismatch
  let badArityProg : Program :=
    [ .tmplDef ["T"] "Box" none [.field .pub (.tparam "T") "val"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Box" [.int, .bool])) "b" .nullptr, .ret (mkInt 0)] ]
  expect 50 (computeInst badArityProg == none) "computeInst arity mismatch"

  -- Test 51: computeInst fails on non-template class with template args
  let nonTmplAppProg : Program :=
    [ .clsDef "Plain" none []
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Plain" [.int])) "p" .nullptr, .ret (mkInt 0)] ]
  expect 51 (computeInst nonTmplAppProg == none) "computeInst non-template application"

  -- Test 52: computeInst fails on undefined template
  let undefTmplProg : Program :=
    [ .fnDef .int "main" [] [.decl (.ptr (cTy "Missing" [.int])) "m" .nullptr, .ret (mkInt 0)] ]
  expect 52 (computeInst undefTmplProg == none) "computeInst undefined template"

  -- Test 53: computeInst fails on infinite diverging chain Loop<T> -> Loop<T*>
  let divergeProg : Program :=
    [ .tmplDef ["T"] "Loop" none [.field .pub (.ptr (cTy "Loop" [.ptr (.tparam "T")])) "next"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Loop" [.int])) "l" .nullptr, .ret (mkInt 0)] ]
  expect 53 (computeInst divergeProg == none) "computeInst diverging chain"

  -- Test 54: computeInst exact depth 32 succeeds, depth 33 fails (single & multi-seed)
  -- Chain of 33 templates T0..T32 has 32 instantiation steps; 34 templates has 33 steps.
  let multiSeed34 : Program :=
    match (mkTemplateChain 34).reverse with
    | (.fnDef .int "main" [] body) :: restRev =>
      restRev.reverse ++ [.fnDef .int "main" []
        (.decl (.ptr (cTy "T1" [.ptr .int])) "p1" .nullptr :: body)]
    | p => p
  expect 54
    ((computeInst (mkTemplateChain 33)).isSome &&
     (computeInst (mkTemplateChain 34)).isNone &&
     (computeInst multiSeed34).isNone)
    "computeInst exact depth bound 32 vs 33 (single and multi-seed)"

  -- Test 55: computeInst deduplicates repeated specializations
  let dupProg : Program :=
    [ .tmplDef ["T"] "Box" none [.field .pub (.tparam "T") "val"]
    , .clsDef "Holder" none
        [.field .pub (.ptr (cTy "Box" [.int])) "a", .field .pub (.ptr (cTy "Box" [.int])) "b"]
    , .fnDef .int "main" [] [.decl (.ptr (cTy "Box" [.int])) "c" .nullptr, .ret (mkInt 0)] ]
  expect 55 (computeInst dupProg == some [ck "Box" [.int]]) "computeInst deduplication"

  return 25

/-! ## Tests 56–70: Class table `𝒞(P)` and function table `Φ(P)` -/

def runTableTests : IO Nat := do
  -- Hierarchy Root <- Mid <- Leaf
  let hierProg : Program :=
    [ .clsDef "Root" none
        [ .field .pub .int "r"
        , .method .pub true (vPT .int) (.ident "f") [valP .int "x"] false [.ret (.var "x")]
        , .method .pub true (vPT .int) (.ident "f") [refP .int "x"] false [.ret (.var "x")]
        , .method .pub false (vPT .int) (.op .add) [valP .int "k"] false [.ret (.var "k")]
        , .dtor .pub true "Root" [] ]
    , .clsDef "Mid" (some (ck "Root"))
        [ .field .priv .bool "m"
        , .method .pub false (vPT .int) (.ident "f") [valP .int "x"] true [.ret (mkInt 1)] ]
    , .clsDef "Leaf" (some (ck "Mid"))
        [ .field .pub (.ptr .int) "l"
        , .method .pub false (vPT .int) (.ident "r") [] false [.ret (mkInt 2)]
        , .method .pub false (vPT .int) (.op .add) [valP .int "k"] false [.ret (mkInt 9)] ]
    , .fnDef .int "main" [] [.ret (mkInt 0)] ]
  let ct := buildClassTable hierProg []

  -- Test 56: chain and bases order (derived to root)
  expect 56
    (ct.chain (ck "Leaf") == [ck "Leaf", ck "Mid", ck "Root"] &&
     ct.bases (ck "Leaf") == [ck "Mid", ck "Root"] &&
     ct.bases (ck "Root") == [])
    "chain and bases order"

  -- Test 57: chainAcyclic on acyclic, 2-cycle and self-cycle
  let cycProg : Program :=
    [ .clsDef "A" (some (ck "B")) []
    , .clsDef "B" (some (ck "A")) []
    , .clsDef "Self" (some (ck "Self")) [] ]
  let ctCyc := buildClassTable cycProg []
  expect 57
    (ct.chainAcyclic (ck "Leaf") &&
     !ctCyc.chainAcyclic (ck "A") &&
     !ctCyc.chainAcyclic (ck "B") &&
     !ctCyc.chainAcyclic (ck "Self"))
    "chainAcyclic detects cycles"

  -- Test 58: fields orders root first with declaring class
  let leafFields := ct.fields (ck "Leaf")
  expect 58
    (leafFields.map (fun (fi, owner) => (fi.name, owner.qn.name)) ==
      [("r", "Root"), ("m", "Mid"), ("l", "Leaf")])
    "fields order root to derived"

  -- Test 59: init zero-initializes when no user-provided ctor
  expect 59
    (ct.init (ck "Leaf") == [("r", some .zero), ("m", some .fals), ("l", some .null)])
    "init zero-initializes without user ctor"

  -- Test 60: init yields none (⊥) when user-provided ctor exists
  let ctorProg : Program :=
    [ .clsDef "WithCtor" none
        [ .field .pub .int "x"
        , .field .pub .bool "b"
        , .ctor .priv "WithCtor" [] []
        , .dtor .priv false "WithCtor" [] ] ]
  let ctCtor := buildClassTable ctorProg []
  expect 60
    (ctCtor.init (ck "WithCtor") == [("x", none), ("b", none)])
    "init leaves fields indeterminate with user ctor"

  -- Test 61: virt detects direct and inherited virtual methods
  expect 61
    (ct.virt (ck "Root") (.ident "f") [vPT .int] &&
     ct.virt (ck "Mid") (.ident "f") [vPT .int] &&
     ct.virt (ck "Leaf") (.ident "f") [vPT .int] &&
     !ct.virt (ck "Leaf") (.ident "r") [])
    "virt propagates down chain"

  -- Test 62: finalOverrider selects most-derived overrider and keeps int vs int& distinct
  expect 62
    (ct.finalOverrider (ck "Leaf") (.ident "f") [vPT .int] ==
       some (.method (ck "Mid") (.ident "f") [vPT .int]) &&
     ct.finalOverrider (ck "Leaf") (.ident "f") [rPT .int] ==
       some (.method (ck "Root") (.ident "f") [rPT .int]))
    "finalOverrider by exact ParamTy list"

  -- Test 63: vdtor propagates from base to derived
  expect 63
    (ct.vdtor (ck "Root") && ct.vdtor (ck "Mid") && ct.vdtor (ck "Leaf") &&
     !ctCtor.vdtor (ck "WithCtor"))
    "vdtor propagation"

  -- Test 64: effectiveCtor and effectiveDtor implicit vs explicit
  let implCtor := ct.effectiveCtor (ck "Leaf")
  let implDtor := ct.effectiveDtor (ck "Leaf")
  let privCtor := ctCtor.effectiveCtor (ck "WithCtor")
  let privDtor := ctCtor.effectiveDtor (ck "WithCtor")
  expect 64
    ((match implCtor with | some c => c.vis == .pub && c.params.isEmpty | none => false) &&
     (match implDtor with | some d => d.vis == .pub && !d.isVirtual | none => false) &&
     (match privCtor with | some c => c.vis == .priv | none => false) &&
     (match privDtor with | some d => d.vis == .priv | none => false))
    "effectiveCtor and effectiveDtor"

  -- Test 65: memberLookup hiding (method r in Leaf hides field r in Root)
  expect 65
    (match ct.memberLookup (ck "Leaf") "r" with
     | some (.methods owner ms) => owner == ck "Leaf" && ms.length == 1
     | _ => false)
    "memberLookup derived method hides base field"

  -- Test 66: memberLookup finds inherited field when not hidden
  expect 66
    (match ct.memberLookup (ck "Mid") "r" with
     | some (.field owner fi) => owner == ck "Root" && fi.name == "r"
     | _ => false)
    "memberLookup finds inherited field"

  -- Test 67: opLookup stops at first class declaring operator+
  expect 67
    (match ct.opLookup (ck "Leaf") (.op .add), ct.opLookup (ck "Mid") (.op .add) with
     | some (ownerL, msL), some (ownerM, msM) =>
       ownerL == ck "Leaf" && msL.length == 1 &&
       ownerM == ck "Root" && msM.length == 1
     | _, _ => false)
    "opLookup hiding"

  -- Test 68: complete checks declaration position, complete-class context and cross-specialization
  let fwdProg : Program :=
    [ .clsFwd "A"                       -- pos 0
    , .fnDecl .void "before" []         -- pos 1
    , .clsDef "A" none []               -- pos 2
    , .fnDef .int "main" [] [.ret (mkInt 0)] ] -- pos 3
  let ctFwd := buildClassTable fwdProg []
  let xSpecProg : Program :=
    [ .tmplDef ["T"] "Box" none [.field .pub (.tparam "T") "v"]
    , .fnDef .int "main" []
        [ .decl (.ptr (cTy "Box" [.int])) "bi" .nullptr
        , .decl (.ptr (cTy "Box" [.bool])) "bb" .nullptr
        , .ret (mkInt 0) ] ]
  let ctXSpec := buildClassTable xSpecProg ((computeInst xSpecProg).getD [])
  expect 68
    (!ctFwd.complete (ck "A") 1 none &&
     !ctFwd.complete (ck "A") 2 none &&
     ctFwd.complete (ck "A") 2 (some (ck "A")) &&
     ctFwd.complete (ck "A") 3 none &&
     ctXSpec.complete (ck "Box" [.int]) 0 (some (ck "Box" [.bool])) &&
     !ctXSpec.complete (ck "Box" [.int]) 0 none)
    "complete respects pos, complete-class context and cross-specialization"

  -- Test 69: buildFunTable includes defs, methods, ctors, dtors, specs (not forward decls)
  let specProg : Program :=
    [ .tmplDef ["T"] "Box" none
        [ .field .pub (.tparam "T") "v"
        , .method .pub false (vPT (.tparam "T")) (.ident "get") [] false
            [.ret (.field (.deref .this) "v")] ]
    , .fnDecl .int "id" [valP .int "x"]
    , .fnDef .int "id" [valP .int "x"] [.ret (.var "x")]
    , .fnDef .int "main" []
        [ .decl (.ptr (cTy "Box" [.int])) "b" (.newObj (cTy "Box" [.int]) [] 1)
        , .ret (.methodCall (.deref (.var "b")) "get" [] 2) ] ]
  let insts := (computeInst specProg).getD []
  let ctSpec := buildClassTable specProg insts
  let φSpec := buildFunTable specProg ctSpec
  expect 69
    (φSpec.length == 5 && -- id, main, Box<int>::get, Box<int>::Box, Box<int>::~Box
     (φSpec.lookup (.fn "id" [vPT .int])).isSome &&
     (φSpec.lookup (.fn "main" [])).isSome &&
     (φSpec.lookup (.method (ck "Box" [.int]) (.ident "get") [])).isSome &&
     (φSpec.lookup (.ctor (ck "Box" [.int]) [])).isSome &&
     (φSpec.lookup (.dtor (ck "Box" [.int]))).isSome)
    "buildFunTable entries"

  -- Test 70: labelsOf distinguishes shared label ι across two specializations
  let twoSpecProg : Program :=
    [ .tmplDef ["T"] "Arr" none
        [ .method .pub false (vPT (.ptr (.tparam "T"))) (.ident "alloc") [] false
            [.ret (.newArr (.tparam "T") (mkInt 4) 10)] ]
    , .fnDef .int "main" []
        [ .decl (.ptr (cTy "Arr" [.int])) "a" .nullptr
        , .decl (.ptr (cTy "Arr" [.bool])) "b" .nullptr
        , .ret (mkInt 0) ] ]
  let insts2 := (computeInst twoSpecProg).getD []
  let φ2 := buildFunTable twoSpecProg (buildClassTable twoSpecProg insts2)
  let ls := labelsOf φ2
  expect 70
    (ls == [ (.method (ck "Arr" [.int]) (.ident "alloc") [], 10)
           , (.method (ck "Arr" [.bool]) (.ident "alloc") [], 10) ])
    "labelsOf keys shared template labels by specialization signature"

  return 15

/-! ## Proof helpers for kernel-checked tests 71–100 -/

private def emptyΔ : Delta := fun _ => none

private def mkΔ (entries : List ((Sig × Label) × Res)) : Delta :=
  fun k => (entries.find? (·.1 == k)).map (·.2)

private theorem mkΔ_isSome_iff (entries : List ((Sig × Label) × Res)) (k : Sig × Label) :
    (mkΔ entries k).isSome ↔ k ∈ entries.map (·.1) := by
  induction entries with
  | nil => simp [mkΔ]
  | cons hd tl ih =>
    unfold mkΔ at ih ⊢
    cases h : (hd.1 == k)
    · simp only [List.find?, h, List.map_cons, List.mem_cons]
      have hne : k ≠ hd.1 := fun heq => by subst heq; simp at h
      rw [ih]; simp [hne]
    · simp only [List.find?, h, Option.map_some, Option.isSome_some, List.map_cons, List.mem_cons, true_iff]
      left; exact (beq_iff_eq.mp h).symm

/-- Common unfolding rules for small `Program` well-formedness proofs. -/
macro "bare_wf" id:ident : tactic =>
  `(tactic| (constructor <;> simp [$id:ident, flattenProgram, flattenDecls, flattenDecl,
      buildClassTable, buildClassInfo, buildFunTable, FunTable.lookup, findTemplate,
      validFnRet, validParamTy, validMethodRet, isValidTy, isValidTyList, isValidValueTy,
      isDeclaredAt, isDeclaredAtList, FlatClsDef.types, FlatTmplDef.types, Member.types,
      Cmd.typesList, Cmd.types, Expr.types, Expr.typesList, ClassKey.toTy, mkInt,
      Ty.isValueTy, Ty.noVoid, Ty.noVoidList, Ty.isConcrete, Ty.isConcreteList,
      Ty.subst, Ty.substList, ParamTy.subst, Param.subst, ClassKey.subst,
      ClassTable.chainAcyclic, ClassTable.chainAcyclic.go, ClassTable.lookup,
      ClassTable.bases, ClassTable.chain, chainAux, ClassTable.virt, ClassTable.complete,
      ClassTable.effectiveCtor, ClassTable.effectiveDtor, MethodInfo.paramTys,
      countCtors, countDtors, ctorDtorNamesMatch, valP, refP, vPT, rPT, cTy, ck, qn] <;>
      try (intros; simp_all)))

/-- Common tactic for `dom Δ = labels(P)` when `Δ = mkΔ entries`. -/
macro "bare_dom" pId:ident dId:ident : tactic =>
  `(tactic| (intro F ι; simp [$dId:ident, mkΔ_isSome_iff, labelsOf, $pId:ident,
      buildFunTable, buildClassTable, buildClassInfo, findTemplate,
      flattenProgram, flattenDecls, flattenDecl, MethodInfo.paramTys,
      Cmd.labelsList, Cmd.labels, Expr.labels, Expr.labelsList,
      ParamTy.subst, Ty.subst, mkInt, valP, refP, vPT, rPT, cTy, ck, qn] <;>
      try grind))

/-- Start a `∃ Γ', CmdsCheck ...` proof by opening the existential and splitting `cons`. -/
macro "cmds_cons" : tactic => `(tactic| apply CmdsCheck.cons)
macro "cmds_nil" : tactic => `(tactic| exact CmdsCheck.nil _)

/-! ## Tests 71–85: Positive `ProgCheck` derivations -/

-- Test 71: minimal program `int main() { return 0; }`
def prog71 : Program :=
  [ .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test71 : ProgCheck prog71 emptyΔ := by
  refine ProgCheck.prog prog71 emptyΔ [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog71
  · intro entry hmem
    simp [prog71, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl] at hmem
    subst hmem
    refine ⟨[], CmdsCheck.cons _ _ _ _ _ ?_ (CmdsCheck.nil _)⟩
    exact CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide)
      (HasType.tIntLit _ 0 (by decide)) (Converts.refl .int rfl)
  · intro F ι
    simp [emptyΔ, labelsOf, prog71, buildFunTable, buildClassTable, flattenProgram,
      flattenDecls, flattenDecl, Cmd.labelsList, Cmd.labels, Expr.labels, mkInt]
  · exact ⟨_, rfl, rfl⟩

-- Test 72: overloading by `int` vs `bool` and pass-by-reference `int&`
def prog72' : Program :=
  [ .fnDef .int "f" [valP .int "x"] [.ret (.var "x")]
  , .fnDef .int "f" [valP .bool "b"] [.ret (mkInt 1)]
  , .fnDef .int "bump" [refP .int "x"] [.assign (.var "x") (mkInt 2), .ret (.var "x")]
  , .fnDef .int "main" []
      [ .decl .int "a" (mkInt 1)
      , .exprStmt (.call "f" [mkInt 2] 1)
      , .exprStmt (.call "f" [.boolLit true] 2)
      , .ret (.call "bump" [.var "a"] 3) ] ]

def Δ72' : Delta := mkΔ
  [ ((.fn "main" [], 1), .fnCall (.fn "f" [vPT .int]))
  , ((.fn "main" [], 2), .fnCall (.fn "f" [vPT .bool]))
  , ((.fn "main" [], 3), .fnCall (.fn "bump" [rPT .int])) ]

theorem test72 : ProgCheck prog72' Δ72' := by
  refine ProgCheck.prog prog72' Δ72' [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog72'
  · intro entry hmem
    simp [prog72', buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
          (HasType.tVar _ "x" .int rfl) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · refine ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide)
          (HasType.tIntLit _ 1 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · refine ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tAssign _ _ _ .int .int .pr
          (HasType.tVar _ "x" .int rfl) rfl
          (HasType.tIntLit _ 2 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.cons _ _ _ _ _
          (CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
            (HasType.tVar _ "x" .int rfl) (Converts.refl .int rfl))
          (CmdsCheck.nil _))⟩
    · apply Exists.intro
      cmds_cons
      · exact CmdCheck.tDecl _ .int .int .int "a" _ .pr rfl rfl rfl
          (HasType.tIntLit _ 1 (by decide)) (Converts.refl .int rfl)
      cmds_cons
      · refine CmdCheck.tExprStmt _ _ .int .pr ?_
        refine HasType.tCall _ "f" _ [(.int, .pr)] [vPT .int] .int 1 ?_ ?_ rfl
        · exact ExprsType.cons _ _ _ _ _ _ (HasType.tIntLit _ 2 (by decide)) (ExprsType.nil _)
        · refine ⟨⟨by decide, ⟨⟨[], 0, .int, "f", [valP .int "x"], some [.ret (.var "x")]⟩,
                    by simp [prog72', flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                  ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .pr rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
          intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ hacc
          simp [prog72', flattenProgram, flattenDecls, flattenDecl] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps
          · rfl
          · cases hacc with | cons _ _ _ _ _ ha _ => cases ha with | byVal _ _ _ _ hc => cases hc
      cmds_cons
      · refine CmdCheck.tExprStmt _ _ .int .pr ?_
        refine HasType.tCall _ "f" _ [(.bool, .pr)] [vPT .bool] .int 2 ?_ ?_ rfl
        · exact ExprsType.cons _ _ _ _ _ _ (HasType.tBoolLit _ true) (ExprsType.nil _)
        · refine ⟨⟨by decide, ⟨⟨[], 1, .int, "f", [valP .bool "b"], some [.ret (mkInt 1)]⟩,
                    by simp [prog72', flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                  ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .bool .bool .pr rfl (Converts.refl .bool rfl)) ArgsAccept.nil, ?_⟩
          intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ hacc
          simp [prog72', flattenProgram, flattenDecls, flattenDecl] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps
          · cases hacc with | cons _ _ _ _ _ ha _ => cases ha with | byVal _ _ _ _ hc => cases hc
          · rfl
      cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tCall _ "bump" _ [(.int, .lv)] [rPT .int] .int 3 ?_ ?_ rfl
        · exact ExprsType.cons _ _ _ _ _ _ (HasType.tVar _ "a" .int rfl) (ExprsType.nil _)
        · refine ⟨⟨by decide, ⟨⟨[], 2, .int, "bump", [refP .int "x"], some [.assign (.var "x") (mkInt 2), .ret (.var "x")]⟩,
                    by simp [prog72', flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                  ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byRef .int rfl) ArgsAccept.nil, ?_⟩
          intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
          simp [prog72', flattenProgram, flattenDecls, flattenDecl] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps
          rfl
      cmds_nil
  · bare_dom prog72' Δ72'
  · exact ⟨_, rfl, rfl⟩

-- Test 73: forward declaration enabling mutual recursion without ambiguity
def prog73 : Program :=
  [ .fnDecl .int "even" [valP .int "n"]
  , .fnDef .int "odd" [valP .int "n"] [.ret (.call "even" [.var "n"] 1)]
  , .fnDef .int "even" [valP .int "n"] [.ret (.call "odd" [.var "n"] 2)]
  , .fnDef .int "main" [] [.ret (.call "even" [mkInt 0] 3)] ]

def Δ73 : Delta := mkΔ
  [ ((.fn "odd" [vPT .int], 1), .fnCall (.fn "even" [vPT .int]))
  , ((.fn "even" [vPT .int], 2), .fnCall (.fn "odd" [vPT .int]))
  , ((.fn "main" [], 3), .fnCall (.fn "even" [vPT .int])) ]

theorem test73 : ProgCheck prog73 Δ73 := by
  refine ProgCheck.prog prog73 Δ73 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog73
  · intro entry hmem
    simp [prog73, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tCall _ "even" _ [(.int, .lv)] [vPT .int] .int 1
          (ExprsType.cons _ _ _ _ _ _ (HasType.tVar _ "n" .int rfl) (ExprsType.nil _)) ?_ rfl
        refine ⟨⟨by decide, ⟨⟨[], 0, .int, "even", [valP .int "n"], none⟩,
                  by simp [prog73, flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .lv rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
        intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
        simp [prog73, flattenProgram, flattenDecls, flattenDecl] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps <;> rfl
      cmds_nil
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tCall _ "odd" _ [(.int, .lv)] [vPT .int] .int 2
          (ExprsType.cons _ _ _ _ _ _ (HasType.tVar _ "n" .int rfl) (ExprsType.nil _)) ?_ rfl
        refine ⟨⟨by decide, ⟨⟨[], 1, .int, "odd", [valP .int "n"], some [.ret (.call "even" [.var "n"] 1)]⟩,
                  by simp [prog73, flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .lv rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
        intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
        simp [prog73, flattenProgram, flattenDecls, flattenDecl] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps <;> rfl
      cmds_nil
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tCall _ "even" _ [(.int, .pr)] [vPT .int] .int 3
          (ExprsType.cons _ _ _ _ _ _ (HasType.tIntLit _ 0 (by decide)) (ExprsType.nil _)) ?_ rfl
        refine ⟨⟨by decide, ⟨⟨[], 0, .int, "even", [valP .int "n"], none⟩,
                  by simp [prog73, flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .pr rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
        intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
        simp [prog73, flattenProgram, flattenDecls, flattenDecl] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps <;> rfl
      cmds_nil
  · bare_dom prog73 Δ73
  · exact ⟨_, rfl, rfl⟩

-- Test 74: class with field, ctor, dtor, `this`, `new`, `*p`, `(*p).x`, `delete`
def prog74 : Program :=
  [ .clsDef "Box" none
      [ .field .pub .int "x"
      , .ctor .pub "Box" [valP .int "v"] [.assign (.field (.deref .this) "x") (.var "v")]
      , .dtor .pub false "Box" [.retVoid] ]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Box")) "p" (.newObj (cTy "Box") [mkInt 7] 1)
      , .decl .int "r" (.field (.deref (.var "p")) "x")
      , .delete (.var "p") 2
      , .ret (.var "r") ] ]

def Δ74 : Delta := mkΔ
  [ ((.fn "main" [], 1), .newObj (ck "Box"))
  , ((.fn "main" [], 2), .deleteCls (ck "Box")) ]

theorem test74 : ProgCheck prog74 Δ74 := by
  refine ProgCheck.prog prog74 Δ74 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog74
  · intro entry hmem
    simp [prog74, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Box")) (.ptr (cTy "Box")) (.ptr (cTy "Box")) "p" _ .pr rfl rfl rfl ?_
          (Converts.refl (.ptr (cTy "Box")) rfl)
        exact HasType.tNewObj _ (cTy "Box") (ck "Box") ⟨.pub, [valP .int "v"], _⟩ _ [(.int, .pr)] 1
          rfl rfl rfl rfl (Or.inl rfl)
          (ExprsType.cons _ _ _ _ _ _ (HasType.tIntLit _ 7 (by decide)) (ExprsType.nil _))
          (ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .pr rfl (Converts.refl .int rfl)) ArgsAccept.nil)
          rfl
      cmds_cons
      · refine CmdCheck.tDecl _ .int .int .int "r" _ .lv rfl rfl rfl ?_ (Converts.refl .int rfl)
        exact HasType.tField _ _ (ck "Box") (ck "Box") .lv "x" ⟨.pub, .int, "x"⟩
          (HasType.tDeref _ _ (cTy "Box") .lv (HasType.tVar _ "p" (.ptr (cTy "Box")) rfl) rfl)
          rfl rfl (Or.inl rfl)
      cmds_cons
      · exact CmdCheck.tDelete _ _ (ck "Box") .lv ⟨.pub, false, [.retVoid]⟩ 2
          (HasType.tVar _ "p" (.ptr (cTy "Box")) rfl) rfl rfl (Or.inl rfl) rfl
      cmds_cons
      · exact CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
          (HasType.tVar _ "r" .int rfl) (Converts.refl .int rfl)
      cmds_nil
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tAssign _ _ _ .int .int .lv ?_ rfl
          (HasType.tVar _ "v" .int rfl) (Converts.refl .int rfl)
        exact HasType.tField _ _ (ck "Box") (ck "Box") .lv "x" ⟨.pub, .int, "x"⟩
          (HasType.tDeref _ _ (cTy "Box") .pr (HasType.tThis _ (ck "Box") rfl) rfl)
          rfl rfl (Or.inl rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _ (CmdCheck.tRetVoid _ rfl) (CmdsCheck.nil _)⟩
  · bare_dom prog74 Δ74
  · exact ⟨_, rfl, rfl⟩

-- Test 75: inheritance, derived-to-base conversion `D* ↝ B*`, virtual vs non-virtual call
def prog75 : Program :=
  [ .clsDef "Base" none
      [ .method .pub true (vPT .int) (.ident "v") [] false [.ret (mkInt 1)]
      , .method .pub false (vPT .int) (.ident "s") [] false [.ret (mkInt 2)] ]
  , .clsDef "Derived" (some (ck "Base"))
      [ .method .pub false (vPT .int) (.ident "v") [] true [.ret (mkInt 3)] ]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Derived")) "d" (.newObj (cTy "Derived") [] 1)
      , .decl (.ptr (cTy "Base")) "b" (.var "d")
      , .exprStmt (.methodCall (.deref (.var "b")) "v" [] 2)
      , .ret (.methodCall (.deref (.var "b")) "s" [] 3) ] ]

def Δ75 : Delta := mkΔ
  [ ((.fn "main" [], 1), .newObj (ck "Derived"))
  , ((.fn "main" [], 2), .methodVirtual (.method (ck "Base") (.ident "v") []))
  , ((.fn "main" [], 3), .methodStatic (.method (ck "Base") (.ident "s") [])) ]

theorem test75 : ProgCheck prog75 Δ75 := by
  refine ProgCheck.prog prog75 Δ75 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog75
  · intro entry hmem
    simp [prog75, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Derived")) (.ptr (cTy "Derived")) (.ptr (cTy "Derived")) "d" _ .pr rfl rfl rfl ?_
          (Converts.refl _ rfl)
        exact HasType.tNewObj _ (cTy "Derived") (ck "Derived") ⟨.pub, [], []⟩ [] [] 1
          rfl rfl rfl rfl (Or.inl rfl) (ExprsType.nil _) ArgsAccept.nil rfl
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Base")) (.ptr (cTy "Base")) (.ptr (cTy "Derived")) "b" _ .lv rfl rfl rfl
          (HasType.tVar _ "d" (.ptr (cTy "Derived")) rfl) ?_
        exact Converts.derivedToBase (ck "Derived") (ck "Base") (by decide) rfl
      cmds_cons
      · refine CmdCheck.tExprStmt _ _ .int .pr ?_
        refine HasType.tMethodCall _ _ (ck "Base") (ck "Base") .lv "v" [] [] _
          ⟨.pub, true, vPT .int, .ident "v", [], false, [.ret (mkInt 1)]⟩ 2
          (HasType.tDeref _ _ (cTy "Base") .lv (HasType.tVar _ "b" (.ptr (cTy "Base")) rfl) rfl)
          rfl (ExprsType.nil _) rfl ?_ (Or.inl rfl) rfl
        refine ⟨by simp [buildClassInfo, ParamTy.subst, Ty.subst, vPT], ArgsAccept.nil, ?_⟩
        intro md' hmd' _; simp [buildClassInfo, ParamTy.subst, Ty.subst, vPT] at hmd'; rw [hmd']; rfl
      cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tMethodCall _ _ (ck "Base") (ck "Base") .lv "s" [] [] _
          ⟨.pub, false, vPT .int, .ident "s", [], false, [.ret (mkInt 2)]⟩ 3
          (HasType.tDeref _ _ (cTy "Base") .lv (HasType.tVar _ "b" (.ptr (cTy "Base")) rfl) rfl)
          rfl (ExprsType.nil _) rfl ?_ (Or.inl rfl) rfl
        refine ⟨by simp [buildClassInfo, ParamTy.subst, Ty.subst, vPT], ArgsAccept.nil, ?_⟩
        intro md' hmd' _; simp [buildClassInfo, ParamTy.subst, Ty.subst, vPT] at hmd'; rw [hmd']; rfl
      cmds_nil
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) (HasType.tIntLit _ 1 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) (HasType.tIntLit _ 2 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) (HasType.tIntLit _ 3 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog75 Δ75
  · exact ⟨_, rfl, rfl⟩

-- Test 76: private member accessed inside owning class body
def prog76 : Program :=
  [ .clsDef "Secret" none
      [ .field .priv .int "code"
      , .method .pub false (vPT .int) (.ident "read") [] false
          [.ret (.field (.deref .this) "code")] ]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test76 : ProgCheck prog76 emptyΔ := by
  refine ProgCheck.prog prog76 emptyΔ [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog76
  · intro entry hmem
    simp [prog76, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) (HasType.tIntLit _ 0 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide) ?_ (Converts.refl .int rfl)
        exact HasType.tField _ _ (ck "Secret") (ck "Secret") .lv "code" ⟨.priv, .int, "code"⟩
          (HasType.tDeref _ _ (cTy "Secret") .pr (HasType.tThis _ (ck "Secret") rfl) rfl)
          rfl rfl (Or.inr rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · intro F ι
    simp [emptyΔ, labelsOf, prog76, buildFunTable, buildClassTable, buildClassInfo,
      flattenProgram, flattenDecls, flattenDecl, Cmd.labelsList, Cmd.labels, Expr.labels, mkInt]
  · exact ⟨_, rfl, rfl⟩

-- Test 77: operator+ and operator[] returning int& (assignable lvalue)
def prog77 : Program :=
  [ .clsDef "Cell" none
      [ .field .pub .int "v"
      , .method .pub false (vPT .int) (.op .add) [valP .int "k"] false [.ret (.var "k")]
      , .method .pub false (rPT .int) .index [valP .int "i"] false
          [.ret (.field (.deref .this) "v")] ]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Cell")) "c" (.newObj (cTy "Cell") [] 1)
      , .assign (.index (.deref (.var "c")) (mkInt 0) 2) (mkInt 5)
      , .ret (.binop .add (.deref (.var "c")) (mkInt 3) 3) ] ]

def Δ77 : Delta := mkΔ
  [ ((.fn "main" [], 1), .newObj (ck "Cell"))
  , ((.fn "main" [], 2), .subMember (.method (ck "Cell") .index [vPT .int]))
  , ((.fn "main" [], 3), .opMember (.method (ck "Cell") (.op .add) [vPT .int])) ]

theorem test77 : ProgCheck prog77 Δ77 := by
  refine ProgCheck.prog prog77 Δ77 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog77
  · intro entry hmem
    simp [prog77, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Cell")) (.ptr (cTy "Cell")) (.ptr (cTy "Cell")) "c" _ .pr rfl rfl rfl ?_
          (Converts.refl _ rfl)
        exact HasType.tNewObj _ (cTy "Cell") (ck "Cell") ⟨.pub, [], []⟩ [] [] 1
          rfl rfl rfl rfl (Or.inl rfl) (ExprsType.nil _) ArgsAccept.nil rfl
      cmds_cons
      · refine CmdCheck.tAssign _ _ _ .int .int .pr ?_ rfl
          (HasType.tIntLit _ 5 (by decide)) (Converts.refl .int rfl)
        refine HasType.tIndexMember _ _ _ (ck "Cell") (ck "Cell") .lv .pr .int _
          ⟨.pub, false, rPT .int, .index, [valP .int "i"], false, [.ret (.field (.deref .this) "v")]⟩ 2
          (HasType.tDeref _ _ (cTy "Cell") .lv (HasType.tVar _ "c" (.ptr (cTy "Cell")) rfl) rfl)
          rfl (HasType.tIntLit _ 0 (by decide)) rfl ?_ (Or.inl rfl) rfl
        refine ⟨by simp [buildClassInfo, ParamTy.subst, Param.subst, Ty.subst, rPT, valP],
          ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .pr rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
        intro md' hmd' _; simp [buildClassInfo, ParamTy.subst, Param.subst, Ty.subst, rPT, valP] at hmd'; rw [hmd']; rfl
      cmds_cons
      · refine CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) ?_ (Converts.refl .int rfl)
        refine HasType.tBinOpMember _ .add _ _ (ck "Cell") (ck "Cell") .lv .pr .int _
          ⟨.pub, false, vPT .int, .op .add, [valP .int "k"], false, [.ret (.var "k")]⟩ 3
          (HasType.tDeref _ _ (cTy "Cell") .lv (HasType.tVar _ "c" (.ptr (cTy "Cell")) rfl) rfl)
          rfl (HasType.tIntLit _ 3 (by decide)) rfl ?_ (Or.inl rfl) rfl
        refine ⟨by simp [buildClassInfo, ParamTy.subst, Param.subst, Ty.subst, vPT, valP],
          ArgsAccept.cons _ _ _ _ _ (ArgAccepts.byVal .int .int .pr rfl (Converts.refl .int rfl)) ArgsAccept.nil, ?_⟩
        intro md' hmd' _; simp [buildClassInfo, ParamTy.subst, Param.subst, Ty.subst, vPT, valP] at hmd'; rw [hmd']; rfl
      cmds_nil
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide) (HasType.tVar _ "k" .int rfl) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetRef _ _ .int rfl ?_
        exact HasType.tField _ _ (ck "Cell") (ck "Cell") .lv "v" ⟨.pub, .int, "v"⟩
          (HasType.tDeref _ _ (cTy "Cell") .pr (HasType.tThis _ (ck "Cell") rfl) rfl)
          rfl rfl (Or.inl rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog77 Δ77
  · exact ⟨_, rfl, rfl⟩

-- Test 78: built-in dynamic arrays (`new int[10]()`, `a[0] = 42`, `delete[] a`)
def prog78 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr .int) "a" (.newArr .int (mkInt 10) 1)
      , .assign (.index (.var "a") (mkInt 0) 2) (mkInt 42)
      , .decl .int "r" (.index (.var "a") (mkInt 0) 3)
      , .deleteArr (.var "a")
      , .ret (.var "r") ] ]

def Δ78 : Delta := mkΔ
  [ ((.fn "main" [], 1), .newArr .zero)
  , ((.fn "main" [], 2), .builtinSub)
  , ((.fn "main" [], 3), .builtinSub) ]

theorem test78 : ProgCheck prog78 Δ78 := by
  refine ProgCheck.prog prog78 Δ78 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog78
  · intro entry hmem
    simp [prog78, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl] at hmem
    subst hmem
    apply Exists.intro
    cmds_cons
    · refine CmdCheck.tDecl _ (.ptr .int) (.ptr .int) (.ptr .int) "a" _ .pr rfl rfl rfl ?_ (Converts.refl _ rfl)
      exact HasType.tNewArr _ .int .int .zero (mkInt 10) .pr 1 rfl rfl rfl rfl
        (HasType.tIntLit _ 10 (by decide))
        (by intro n hn; simp [constEval, mkInt] at hn; omega) rfl
    cmds_cons
    · exact CmdCheck.tAssign _ _ _ .int .int .pr
        (HasType.tIndexBuiltin _ _ _ .int .lv .pr 2
          (HasType.tVar _ "a" (.ptr .int) rfl) rfl (HasType.tIntLit _ 0 (by decide)) rfl)
        rfl (HasType.tIntLit _ 42 (by decide)) (Converts.refl .int rfl)
    cmds_cons
    · exact CmdCheck.tDecl _ .int .int .int "r" _ .lv rfl rfl rfl
        (HasType.tIndexBuiltin _ _ _ .int .lv .pr 3
          (HasType.tVar _ "a" (.ptr .int) rfl) rfl (HasType.tIntLit _ 0 (by decide)) rfl)
        (Converts.refl .int rfl)
    cmds_cons
    · exact CmdCheck.tDeleteArr _ _ .int .lv (HasType.tVar _ "a" (.ptr .int) rfl) rfl
    cmds_cons
    · exact CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
        (HasType.tVar _ "r" .int rfl) (Converts.refl .int rfl)
    cmds_nil
  · bare_dom prog78 Δ78
  · exact ⟨_, rfl, rfl⟩

-- Test 79: built-in pointer equality via CompositePtr (D* == B*, B* == nullptr, nullptr == nullptr)
def prog79 : Program :=
  [ .clsDef "Base" none []
  , .clsDef "Derived" (some (ck "Base")) []
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Derived")) "d" .nullptr
      , .decl (.ptr (cTy "Base")) "b" .nullptr
      , .decl .bool "c1" (.binop .eq (.var "d") (.var "b") 1)
      , .decl .bool "c2" (.binop .ne (.var "b") .nullptr 2)
      , .decl .bool "c3" (.binop .eq .nullptr .nullptr 3)
      , .ret (mkInt 0) ] ]

def Δ79 : Delta := mkΔ
  [ ((.fn "main" [], 1), .builtinOp .eq)
  , ((.fn "main" [], 2), .builtinOp .ne)
  , ((.fn "main" [], 3), .builtinOp .eq) ]

theorem test79 : ProgCheck prog79 Δ79 := by
  refine ProgCheck.prog prog79 Δ79 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog79
  · intro entry hmem
    simp [prog79, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Derived")) (.ptr (cTy "Derived")) .nullT "d" _ .pr rfl rfl rfl
          (HasType.tNullptr _) (Converts.nullPtr (cTy "Derived") rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Base")) (.ptr (cTy "Base")) .nullT "b" _ .pr rfl rfl rfl
          (HasType.tNullptr _) (Converts.nullPtr (cTy "Base") rfl)
      cmds_cons
      · refine CmdCheck.tDecl _ .bool .bool .bool "c1" _ .pr rfl rfl rfl ?_ (Converts.refl .bool rfl)
        exact HasType.tBinOpEqPtr _ .eq _ _ (.ptr (cTy "Derived")) (.ptr (cTy "Base")) (.ptr (cTy "Base")) .lv .lv 1
          rfl (HasType.tVar _ "d" (.ptr (cTy "Derived")) rfl) (HasType.tVar _ "b" (.ptr (cTy "Base")) rfl)
          (CompositePtr.derivedLeft (ck "Derived") (ck "Base") (by decide) rfl) rfl
      cmds_cons
      · refine CmdCheck.tDecl _ .bool .bool .bool "c2" _ .pr rfl rfl rfl ?_ (Converts.refl .bool rfl)
        exact HasType.tBinOpEqPtr _ .ne _ _ (.ptr (cTy "Base")) .nullT (.ptr (cTy "Base")) .lv .pr 2
          rfl (HasType.tVar _ "b" (.ptr (cTy "Base")) rfl) (HasType.tNullptr _)
          (CompositePtr.nullRight (cTy "Base") rfl) rfl
      cmds_cons
      · refine CmdCheck.tDecl _ .bool .bool .bool "c3" _ .pr rfl rfl rfl ?_ (Converts.refl .bool rfl)
        exact HasType.tBinOpEqBasic _ .eq _ _ .nullT .pr .pr 3
          rfl (Or.inr (Or.inr rfl)) (HasType.tNullptr _) (HasType.tNullptr _) rfl
      cmds_cons
      · exact CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide)
          (HasType.tIntLit _ 0 (by decide)) (Converts.refl .int rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog79 Δ79
  · exact ⟨_, rfl, rfl⟩

-- Test 80: conditional expression in all 4 modes (void, lvalue, prvalue basic, prvalue composite ptr)
def prog80 : Program :=
  [ .clsDef "Base" none []
  , .clsDef "Derived" (some (ck "Base")) []
  , .fnDef .void "noop" [] [.retVoid]
  , .fnDef .int "main" []
      [ .decl .int "x" (mkInt 1)
      , .decl .int "y" (mkInt 2)
      , .decl (.ptr (cTy "Derived")) "d" .nullptr
      , .decl (.ptr (cTy "Base")) "b" .nullptr
      , .exprStmt (.cond (.boolLit true) (.call "noop" [] 1) (.call "noop" [] 2) 3)
      , .assign (.cond (.boolLit true) (.var "x") (.var "y") 4) (mkInt 9)
      , .decl .int "z" (.cond (.boolLit false) (.var "x") (mkInt 3) 5)
      , .decl (.ptr (cTy "Base")) "p" (.cond (.boolLit true) (.var "d") (.var "b") 6)
      , .ret (.var "z") ] ]

def Δ80 : Delta := mkΔ
  [ ((.fn "main" [], 1), .fnCall (.fn "noop" []))
  , ((.fn "main" [], 2), .fnCall (.fn "noop" []))
  , ((.fn "main" [], 3), .condCat .pr)
  , ((.fn "main" [], 4), .condCat .lv)
  , ((.fn "main" [], 5), .condCat .pr)
  , ((.fn "main" [], 6), .condCat .pr) ]

theorem test80 : ProgCheck prog80 Δ80 := by
  refine ProgCheck.prog prog80 Δ80 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog80
  · intro entry hmem
    simp [prog80, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _ (CmdCheck.tRetVoid _ rfl) (CmdsCheck.nil _)⟩
    · have hNoop : UniqueViableFn (flattenProgram prog80) (buildClassTable prog80 []) 3 none "noop" [] [] .void := by
        refine ⟨⟨by decide, ⟨⟨[], 2, .void, "noop", [], some [.retVoid]⟩,
                  by simp [prog80, flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                ArgsAccept.nil, ?_⟩
        intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
        simp [prog80, flattenProgram, flattenDecls, flattenDecl] at hd
        rcases hd with rfl | rfl <;> simp at hname <;> subst hps <;> rfl
      apply Exists.intro
      cmds_cons
      · exact CmdCheck.tDecl _ .int .int .int "x" _ .pr rfl rfl rfl (HasType.tIntLit _ 1 (by decide)) (Converts.refl .int rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ .int .int .int "y" _ .pr rfl rfl rfl (HasType.tIntLit _ 2 (by decide)) (Converts.refl .int rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Derived")) (.ptr (cTy "Derived")) .nullT "d" _ .pr rfl rfl rfl
          (HasType.tNullptr _) (Converts.nullPtr (cTy "Derived") rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Base")) (.ptr (cTy "Base")) .nullT "b" _ .pr rfl rfl rfl
          (HasType.tNullptr _) (Converts.nullPtr (cTy "Base") rfl)
      cmds_cons
      · exact CmdCheck.tExprStmt _ _ .void .pr
          (HasType.tCondVoid _ _ _ _ .pr .pr .pr 3
            (HasType.tBoolLit _ true)
            (HasType.tCall _ "noop" [] [] [] .void 1 (ExprsType.nil _) hNoop rfl)
            (HasType.tCall _ "noop" [] [] [] .void 2 (ExprsType.nil _) hNoop rfl) rfl)
      cmds_cons
      · exact CmdCheck.tAssign _ _ _ .int .int .pr
          (HasType.tCondLval _ _ _ _ .int .pr 4
            (HasType.tBoolLit _ true) (HasType.tVar _ "x" .int rfl) (HasType.tVar _ "y" .int rfl)
            (by decide) rfl)
          rfl (HasType.tIntLit _ 9 (by decide)) (Converts.refl .int rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ .int .int .int "z" _ .pr rfl rfl rfl
          (HasType.tCondPrBasic _ _ _ _ .int .pr .lv .pr 5
            (HasType.tBoolLit _ false) (HasType.tVar _ "x" .int rfl) (HasType.tIntLit _ 3 (by decide))
            (Or.inl rfl) (by decide) rfl)
          (Converts.refl .int rfl)
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Base")) (.ptr (cTy "Base")) (.ptr (cTy "Base")) "p" _ .pr rfl rfl rfl
          (HasType.tCondPrPtr _ _ _ _ (.ptr (cTy "Derived")) (.ptr (cTy "Base")) (.ptr (cTy "Base")) .pr .lv .lv 6
            (HasType.tBoolLit _ true)
            (HasType.tVar _ "d" (.ptr (cTy "Derived")) rfl)
            (HasType.tVar _ "b" (.ptr (cTy "Base")) rfl)
            (CompositePtr.derivedLeft (ck "Derived") (ck "Base") (by decide) rfl)
            (by intro h; simp [cTy] at h) rfl)
          (Converts.refl _ rfl)
      cmds_cons
      · exact CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
          (HasType.tVar _ "z" .int rfl) (Converts.refl .int rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog80 Δ80
  · exact ⟨_, rfl, rfl⟩

-- Test 81: local declarations (`int`, `int&`, `auto`), block scoping, `if-else`, `while`
def prog81 : Program :=
  [ .fnDef .int "main" []
      [ .decl .int "x" (mkInt 1)
      , .declRef .int "r" (.var "x")
      , .declAuto "y" (.var "r")
      , .block [.decl .bool "x" (.boolLit true)]
      , .ite (.boolLit true) [.assign (.var "x") (mkInt 2)] [.assign (.var "y") (mkInt 3)]
      , .while (.boolLit false) [.assign (.var "x") (.var "y")]
      , .ret (.var "x") ] ]

theorem test81 : ProgCheck prog81 emptyΔ := by
  refine ProgCheck.prog prog81 emptyΔ [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog81
  · intro entry hmem
    simp [prog81, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl] at hmem
    subst hmem
    apply Exists.intro
    cmds_cons
    · exact CmdCheck.tDecl _ .int .int .int "x" _ .pr rfl rfl rfl (HasType.tIntLit _ 1 (by decide)) (Converts.refl .int rfl)
    cmds_cons
    · exact CmdCheck.tDeclRef _ .int .int "r" _ rfl rfl rfl (HasType.tVar _ "x" .int rfl)
    cmds_cons
    · exact CmdCheck.tDeclAuto _ "y" _ .int .lv (HasType.tVar _ "r" .int rfl) rfl
    cmds_cons
    · exact CmdCheck.tBlock _ _ _
        (CmdsCheck.cons _ _ _ _ _
          (CmdCheck.tDecl _ .bool .bool .bool "x" _ .pr rfl rfl rfl (HasType.tBoolLit _ true) (Converts.refl .bool rfl))
          (CmdsCheck.nil _))
    cmds_cons
    · exact CmdCheck.tIte _ _ _ _ .pr _ _ (HasType.tBoolLit _ true)
        (CmdsCheck.cons _ _ _ _ _
          (CmdCheck.tAssign _ _ _ .int .int .pr (HasType.tVar _ "x" .int rfl) rfl (HasType.tIntLit _ 2 (by decide)) (Converts.refl .int rfl))
          (CmdsCheck.nil _))
        (CmdsCheck.cons _ _ _ _ _
          (CmdCheck.tAssign _ _ _ .int .int .pr (HasType.tVar _ "y" .int rfl) rfl (HasType.tIntLit _ 3 (by decide)) (Converts.refl .int rfl))
          (CmdsCheck.nil _))
    cmds_cons
    · exact CmdCheck.tWhile _ _ _ .pr _ (HasType.tBoolLit _ false)
        (CmdsCheck.cons _ _ _ _ _
          (CmdCheck.tAssign _ _ _ .int .int .lv (HasType.tVar _ "x" .int rfl) rfl (HasType.tVar _ "y" .int rfl) (Converts.refl .int rfl))
          (CmdsCheck.nil _))
    cmds_cons
    · exact CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide) (HasType.tVar _ "x" .int rfl) (Converts.refl .int rfl)
    cmds_nil
  · intro F ι
    simp [emptyΔ, labelsOf, prog81, buildFunTable, buildClassTable, flattenProgram,
      flattenDecls, flattenDecl, Cmd.labelsList, Cmd.labels, Expr.labels, mkInt]
  · exact ⟨_, rfl, rfl⟩

-- Test 82: all return forms (`return;`, `return voidFn();`, `return d` converting `D* ↝ B*`, `return (*this).x` by ref)
def prog82 : Program :=
  [ .clsDef "Base" none
      [ .field .pub .int "x"
      , .method .pub false (rPT .int) (.ident "refX") [] false
          [.ret (.field (.deref .this) "x")] ]
  , .clsDef "Derived" (some (ck "Base")) []
  , .fnDef .void "noop" [] [.retVoid]
  , .fnDef .void "relay" [] [.ret (.call "noop" [] 1)]
  , .fnDef (.ptr (cTy "Base")) "upcast" [valP (.ptr (cTy "Derived")) "d"] [.ret (.var "d")]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

def Δ82 : Delta := mkΔ
  [ ((.fn "relay" [], 1), .fnCall (.fn "noop" [])) ]

theorem test82 : ProgCheck prog82 Δ82 := by
  refine ProgCheck.prog prog82 Δ82 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog82
  · intro entry hmem
    simp [prog82, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _ (CmdCheck.tRetVoid _ rfl) (CmdsCheck.nil _)⟩
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVoidExpr _ _ .pr rfl rfl ?_
        refine HasType.tCall _ "noop" [] [] [] .void 1 (ExprsType.nil _) ?_ rfl
        refine ⟨⟨by decide, ⟨⟨[], 2, .void, "noop", [], some [.retVoid]⟩,
                  by simp [prog82, flattenProgram, flattenDecls, flattenDecl], rfl, rfl, by decide, rfl, rfl⟩⟩,
                ArgsAccept.nil, ?_⟩
        intro ps' ret' ⟨_, d, hd, _, hname, _, hps, _⟩ _
        simp [prog82, flattenProgram, flattenDecls, flattenDecl] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> simp at hname <;> subst hps <;> rfl
      cmds_nil
    · apply Exists.intro; cmds_cons
      · exact CmdCheck.tRetVal _ _ (.ptr (cTy "Base")) (.ptr (cTy "Derived")) .lv rfl (by decide)
          (HasType.tVar _ "d" (.ptr (cTy "Derived")) rfl)
          (Converts.derivedToBase (ck "Derived") (ck "Base") (by decide) rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.cons _ _ _ _ _
        (CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide) (HasType.tIntLit _ 0 (by decide)) (Converts.refl .int rfl))
        (CmdsCheck.nil _)⟩
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetRef _ _ .int rfl ?_
        exact HasType.tField _ _ (ck "Base") (ck "Base") .lv "x" ⟨.pub, .int, "x"⟩
          (HasType.tDeref _ _ (cTy "Base") .pr (HasType.tThis _ (ck "Base") rfl) rfl)
          rfl rfl (Or.inl rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog82 Δ82
  · exact ⟨_, rfl, rfl⟩

-- Test 83: class template `Box<T>` instantiated at `int` and `bool` with distinct Δ entries per specialization
def prog83 : Program :=
  [ .tmplDef ["T"] "Box" none
      [ .field .pub (.ptr (.tparam "T")) "buf"
      , .method .pub false (vPT (.ptr (.tparam "T"))) (.ident "make") [] false
          [.ret (.newArr (.tparam "T") (mkInt 4) 1)] ]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Box" [.int])) "bi" (.newObj (cTy "Box" [.int]) [] 2)
      , .decl (.ptr (cTy "Box" [.bool])) "bb" (.newObj (cTy "Box" [.bool]) [] 3)
      , .ret (mkInt 0) ] ]

def Δ83 : Delta := mkΔ
  [ ((.method (ck "Box" [.int]) (.ident "make") [], 1), .newArr .zero)
  , ((.method (ck "Box" [.bool]) (.ident "make") [], 1), .newArr .fals)
  , ((.fn "main" [], 2), .newObj (ck "Box" [.int]))
  , ((.fn "main" [], 3), .newObj (ck "Box" [.bool])) ]

theorem test83 : ProgCheck prog83 Δ83 := by
  refine ProgCheck.prog prog83 Δ83 [ck "Box" [.int], ck "Box" [.bool]] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog83
  · intro entry hmem
    simp [prog83, buildFunTable, buildClassTable, buildClassInfo, findTemplate,
      flattenProgram, flattenDecls, flattenDecl, ParamTy.subst, Ty.subst, cTy, ck] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Box" [.int])) (.ptr (cTy "Box" [.int])) (.ptr (cTy "Box" [.int])) "bi" _ .pr rfl rfl rfl ?_
          (Converts.refl _ rfl)
        exact HasType.tNewObj _ (cTy "Box" [.int]) (ck "Box" [.int]) ⟨.pub, [], []⟩ [] [] 2
          rfl rfl rfl rfl (Or.inl rfl) (ExprsType.nil _) ArgsAccept.nil rfl
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "Box" [.bool])) (.ptr (cTy "Box" [.bool])) (.ptr (cTy "Box" [.bool])) "bb" _ .pr rfl rfl rfl ?_
          (Converts.refl _ rfl)
        exact HasType.tNewObj _ (cTy "Box" [.bool]) (ck "Box" [.bool]) ⟨.pub, [], []⟩ [] [] 3
          rfl rfl rfl rfl (Or.inl rfl) (ExprsType.nil _) ArgsAccept.nil rfl
      cmds_cons
      · exact CmdCheck.tRetVal _ _ .int .int .pr rfl (by decide)
          (HasType.tIntLit _ 0 (by decide)) (Converts.refl .int rfl)
      cmds_nil
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ (.ptr .int) (.ptr .int) .pr rfl (by decide) ?_ (Converts.refl _ rfl)
        exact HasType.tNewArr _ (.tparam "T") .int .zero (mkInt 4) .pr 1 rfl rfl rfl rfl
          (HasType.tIntLit _ 4 (by decide))
          (by intro n hn; simp [constEval, mkInt] at hn; omega) rfl
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · apply Exists.intro; cmds_cons
      · refine CmdCheck.tRetVal _ _ (.ptr .bool) (.ptr .bool) .pr rfl (by decide) ?_ (Converts.refl _ rfl)
        exact HasType.tNewArr _ (.tparam "T") .bool .fals (mkInt 4) .pr 1 rfl rfl rfl rfl
          (HasType.tIntLit _ 4 (by decide))
          (by intro n hn; simp [constEval, mkInt] at hn; omega) rfl
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog83 Δ83
  · exact ⟨_, rfl, rfl⟩

-- Test 84: namespaces and cross-namespace inheritance `::App::ColorPoint : public ::Geo::Point`
def prog84 : Program :=
  [ .ns "Geo" [ .clsDef "Point" none [.field .pub .int "x"] ]
  , .ns "App" [ .clsDef "ColorPoint" (some (ck "Point" [] ["Geo"])) [.field .pub .int "color"] ]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "ColorPoint" [] ["App"])) "cp" (.newObj (cTy "ColorPoint" [] ["App"]) [] 1)
      , .decl (.ptr (cTy "Point" [] ["Geo"])) "pt" (.var "cp")
      , .ret (.field (.deref (.var "pt")) "x") ] ]

def Δ84 : Delta := mkΔ
  [ ((.fn "main" [], 1), .newObj (ck "ColorPoint" [] ["App"])) ]

theorem test84 : ProgCheck prog84 Δ84 := by
  refine ProgCheck.prog prog84 Δ84 [] rfl ?wf ?bodies ?dom ?main
  · bare_wf prog84
  · intro entry hmem
    simp [prog84, buildFunTable, buildClassTable, buildClassInfo, flattenProgram, flattenDecls, flattenDecl] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · apply Exists.intro
      cmds_cons
      · refine CmdCheck.tDecl _ (.ptr (cTy "ColorPoint" [] ["App"])) (.ptr (cTy "ColorPoint" [] ["App"]))
          (.ptr (cTy "ColorPoint" [] ["App"])) "cp" _ .pr rfl rfl rfl ?_ (Converts.refl _ rfl)
        exact HasType.tNewObj _ (cTy "ColorPoint" [] ["App"]) (ck "ColorPoint" [] ["App"])
          ⟨.pub, [], []⟩ [] [] 1 rfl rfl rfl rfl (Or.inl rfl) (ExprsType.nil _) ArgsAccept.nil rfl
      cmds_cons
      · exact CmdCheck.tDecl _ (.ptr (cTy "Point" [] ["Geo"])) (.ptr (cTy "Point" [] ["Geo"]))
          (.ptr (cTy "ColorPoint" [] ["App"])) "pt" _ .lv rfl rfl rfl
          (HasType.tVar _ "cp" (.ptr (cTy "ColorPoint" [] ["App"])) rfl)
          (Converts.derivedToBase (ck "ColorPoint" [] ["App"]) (ck "Point" [] ["Geo"]) (by decide) rfl)
      cmds_cons
      · exact CmdCheck.tRetVal _ _ .int .int .lv rfl (by decide)
          (HasType.tField _ _ (ck "Point" [] ["Geo"]) (ck "Point" [] ["Geo"]) .lv "x" ⟨.pub, .int, "x"⟩
            (HasType.tDeref _ _ (cTy "Point" [] ["Geo"]) .lv (HasType.tVar _ "pt" (.ptr (cTy "Point" [] ["Geo"])) rfl) rfl)
            rfl rfl (Or.inl rfl))
          (Converts.refl .int rfl)
      cmds_nil
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
    · exact ⟨_, CmdsCheck.nil _⟩
  · bare_dom prog84 Δ84
  · exact ⟨_, rfl, rfl⟩

-- Test 85: uniqueness of Δ on a labelled program (`1 + 2`)
def prog85 : Program :=
  [ .fnDef .int "main" [] [.ret (.binop .add (mkInt 1) (mkInt 2) 1)] ]

theorem test85 : ∀ Δ₁ Δ₂, ProgCheck prog85 Δ₁ → ProgCheck prog85 Δ₂ →
    ∀ k, Δ₁ k = Δ₂ k := by
  intro Δ₁ Δ₂ h₁ h₂ k
  cases h₁ with
  | prog insts₁ hi₁ _ hbodies₁ hdom₁ _ =>
    cases h₂ with
    | prog insts₂ hi₂ _ hbodies₂ hdom₂ _ =>
      have : insts₁ = [] := Option.some.inj (by rw [← hi₁]; rfl)
      subst this
      have : insts₂ = [] := Option.some.inj (by rw [← hi₂]; rfl)
      subst this
      have hres : ∀ Δ,
          (∀ entry ∈ buildFunTable prog85 (buildClassTable prog85 []),
            ∃ Γ', CmdsCheck (flattenProgram prog85) (buildClassTable prog85 []) Δ entry (paramEnv entry.params) entry.body Γ') →
          Δ (.fn "main" [], 1) = some (.builtinOp .add) := by
        intro Δ hb
        obtain ⟨Γ', hcs⟩ := hb
          ⟨.fn "main" [], [], ⟨.int, false⟩, [.ret (.binop .add (mkInt 1) (mkInt 2) 1)], 0, none, [], false⟩
          (by simp [prog85, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
        cases hcs with | cons _ _ _ _ _ hc _ =>
        cases hc with
        | tRetVal _ _ _ _ _ hret _ ht _ =>
          simp at hret; subst hret
          cases ht with
          | tBinOpArith => assumption
          | tBinOpRel => simp_all [BinOp.isRel]
          | tBinOpEqBasic => simp_all [BinOp.isEq]
          | tBinOpEqPtr => simp_all [BinOp.isEq]
          | tBinOpMember =>
            rename_i ht1 _ _ _
            cases ht1
        | tRetRef _ _ _ hret => simp at hret
        | tRetVoidExpr _ _ _ hret => simp at hret
      by_cases hk : k = (.fn "main" [], 1)
      · rw [hk, hres Δ₁ hbodies₁, hres Δ₂ hbodies₂]
      · have hnone : ∀ (Δ : Delta), (∀ F ι, (Δ (F, ι)).isSome ↔ (F, ι) ∈ labelsOf (buildFunTable prog85 (buildClassTable prog85 []))) →
            Δ k = none := by
          intro Δ hd
          cases hdk : Δ k with
          | none => rfl
          | some r =>
            have hmem := (hd k.1 k.2).mp (by simp [hdk])
            simp [labelsOf, prog85, buildFunTable, buildClassTable, flattenProgram,
              flattenDecls, flattenDecl, Cmd.labelsList, Cmd.labels, Expr.labels, mkInt] at hmem
            exact absurd (Prod.ext hmem.1 hmem.2) hk
        rw [hnone Δ₁ hdom₁, hnone Δ₂ hdom₂]

/-! ## Tests 86–100: Negative refutations (`∀ Δ, ¬ ProgCheck P Δ`) -/

-- Test 86: missing `main()`
def prog86 : Program :=
  [ .fnDef .int "helper" [] [.ret (mkInt 0)] ]

theorem test86 : ∀ Δ, ¬ ProgCheck prog86 Δ := by
  intro Δ h
  cases h with | prog insts hi _ _ _ hmain =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  rcases hmain with ⟨e, he, _⟩
  simp [prog86, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl, FunTable.lookup] at he

-- Test 87: overloaded `main(int)`
def prog87 : Program :=
  [ .fnDef .int "main" [] [.ret (mkInt 0)]
  , .fnDef .int "main" [valP .int "x"] [.ret (.var "x")] ]

theorem test87 : ∀ Δ, ¬ ProgCheck prog87 Δ := by
  intro Δ h
  cases h with | prog insts hi hwf _ _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  have hmain := hwf.mainWellFormed.2
  have hbad := hmain ⟨[], 1, .int, "main", [valP .int "x"], some [.ret (.var "x")]⟩
    (by simp [prog87, flattenProgram, flattenDecls, flattenDecl]) rfl
  simp [valP] at hbad

-- Test 88: direct call to `main()`
def prog88 : Program :=
  [ .fnDef .int "main" [] [.ret (.call "main" [] 1)] ]

theorem test88 : ∀ Δ, ¬ ProgCheck prog88 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.ret (.call "main" [] 1)], 0, none, [], false⟩
    (by simp [prog88, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with
  | tRetVal _ _ _ _ _ _ _ ht _ =>
    cases ht with | tCall =>
    rename_i args ps _ _ _ _ huv
    exact huv.1.1 rfl
  | tRetRef _ _ _ hr => simp at hr
  | tRetVoidExpr _ _ _ hr => simp at hr

-- Test 89: `void*` pointer in local variable
def prog89 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr .void) "p" .nullptr
      , .ret (mkInt 0) ] ]

theorem test89 : ∀ Δ, ¬ ProgCheck prog89 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr .void) "p" .nullptr, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog89, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ _ hsub hval _ _ =>
  simp [Ty.subst] at hsub; subst hsub
  simp [isValidValueTy, isValidTy] at hval

-- Test 90: class object by value as local variable
def prog90 : Program :=
  [ .clsDef "Box" none []
  , .fnDef .int "main" []
      [ .decl (cTy "Box") "b" (.var "b")
      , .ret (mkInt 0) ] ]

theorem test90 : ∀ Δ, ¬ ProgCheck prog90 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (cTy "Box") "b" (.var "b"), .ret (mkInt 0)], 1, none, [], false⟩
    (by simp [prog90, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ _ hsub hval _ _ =>
  simp [Ty.subst, cTy] at hsub; subst hsub
  simp [isValidValueTy] at hval

-- Test 91: `auto x = nullptr;` (`nullptr_t` is not a value type)
def prog91 : Program :=
  [ .fnDef .int "main" []
      [ .declAuto "x" .nullptr
      , .ret (mkInt 0) ] ]

theorem test91 : ∀ Δ, ¬ ProgCheck prog91 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.declAuto "x" .nullptr, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog91, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDeclAuto _ _ _ _ _ ht hval =>
  cases ht
  simp [isValidValueTy] at hval

-- Test 92: reference bound to prvalue (`int& r = 1;`)
def prog92 : Program :=
  [ .fnDef .int "main" []
      [ .declRef .int "r" (mkInt 1)
      , .ret (mkInt 0) ] ]

theorem test92 : ∀ Δ, ¬ ProgCheck prog92 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.declRef .int "r" (mkInt 1), .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog92, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDeclRef _ _ _ _ _ _ _ _ ht =>
  cases ht

-- Test 93: negative constant array size `new int[-1]()`
def prog93 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr .int) "a" (.newArr .int (.unop .neg (mkInt 1)) 1)
      , .ret (mkInt 0) ] ]

theorem test93 : ∀ Δ, ¬ ProgCheck prog93 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr .int) "a" (.newArr .int (.unop .neg (mkInt 1)) 1), .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog93, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ _ _ _ ht _ =>
  cases ht with | tNewArr =>
  have hnonneg : ∀ n, constEval (.unop .neg (mkInt 1)) = some (.int n) → 0 ≤ n := by assumption
  have hge := hnonneg (-1) rfl
  omega

-- Test 94: `delete p` on `int*` (not a class pointer)
def prog94 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr .int) "p" .nullptr
      , .delete (.var "p") 1
      , .ret (mkInt 0) ] ]

theorem test94 : ∀ Δ, ¬ ProgCheck prog94 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr .int) "p" .nullptr, .delete (.var "p") 1, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog94, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc1 hcs1 =>
  cases hc1 with | tDecl _ _ _ _ _ _ _ _ hsub1 _ _ _ =>
  simp [Ty.subst] at hsub1; subst hsub1
  cases hcs1 with | cons _ _ _ _ _ hc2 _ =>
  cases hc2 with | tDelete _ _ κ _ _ _ ht _ _ _ _ =>
  cases ht with | tVar =>
  rename_i hlk
  simp [TyEnv.extend, TyEnv.lookup, ClassKey.toTy] at hlk

-- Test 95: `return voidFn();` inside a constructor
def prog95 : Program :=
  [ .fnDef .void "noop" [] [.retVoid]
  , .clsDef "Box" none [ .ctor .pub "Box" [] [.ret (.call "noop" [] 1)] ]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test95 : ∀ Δ, ¬ ProgCheck prog95 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.ctor (ck "Box") [], [], ⟨.void, false⟩, [.ret (.call "noop" [] 1)], 1, some (ck "Box"), [], true⟩
    (by simp [prog95, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo, CtorInfo.paramTys, ck])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with
  | tRetVal _ _ _ _ _ hret hne _ _ => simp at hret; exact hne hret.symm
  | tRetRef _ _ _ hret => simp at hret
  | tRetVoidExpr _ _ _ _ hnotcd _ => simp at hnotcd

-- Test 96: accessing a `private` field from outside its declaring class
def prog96 : Program :=
  [ .clsDef "Secret" none [.field .priv .int "pin"]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Secret")) "s" .nullptr
      , .ret (.field (.deref (.var "s")) "pin") ] ]

theorem test96 : ∀ Δ, ¬ ProgCheck prog96 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩,
      [.decl (.ptr (cTy "Secret")) "s" .nullptr, .ret (.field (.deref (.var "s")) "pin")], 1, none, [], false⟩
    (by simp [prog96, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc1 hcs1 =>
  cases hc1 with | tDecl _ _ _ _ _ _ _ _ hsub1 _ _ _ =>
  simp [Ty.subst, cTy] at hsub1; subst hsub1
  cases hcs1 with | cons _ _ _ _ _ hc2 _ =>
  cases hc2 with
  | tRetVal _ _ _ _ _ _ _ ht _ =>
    cases ht with | tField =>
    rename_i κ S k fi hcomp hacc hte hlk _
    cases hte with | tDeref =>
    rename_i htv
    cases htv with | tVar =>
    rename_i hvar
    simp [TyEnv.extend, TyEnv.lookup, ClassKey.toTy, Ty.substList] at hvar
    have hκ : κ = ck "Secret" := by
      cases κ; simp [ck] at hvar ⊢; exact ⟨hvar.1.symm, hvar.2⟩
    subst hκ
    simp [prog96, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
      ClassTable.memberLookup, ClassTable.chain, chainAux, ClassTable.lookup, ck] at hlk
    rcases hlk with ⟨rfl, rfl⟩
    cases hacc with
    | inl h => cases h
    | inr h => cases h
  | tRetRef _ _ _ hr => simp at hr
  | tRetVoidExpr _ _ _ hr => simp at hr

-- Test 97: `override` on a method that does not override a base `virtual` method
def prog97 : Program :=
  [ .clsDef "Base" none [ .method .pub false (vPT .int) (.ident "f") [] false [.ret (mkInt 0)] ]
  , .clsDef "Derived" (some (ck "Base"))
      [ .method .pub false (vPT .int) (.ident "f") [] true [.ret (mkInt 1)] ]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test97 : ∀ Δ, ¬ ProgCheck prog97 Δ := by
  intro Δ h
  cases h with | prog insts hi hwf _ _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  have hcv := hwf.classesValid
  have hd := hcv
    (buildClassInfo (ck "Derived") 1 (some (ck "Base")) []
      [.method .pub false (vPT .int) (.ident "f") [] true [.ret (mkInt 1)]])
    (by simp [prog97, buildClassTable, flattenProgram, flattenDecls, flattenDecl, ck])
  rcases hd with ⟨_, _, _, _, hm, _⟩
  have hmf := hm ⟨.pub, false, vPT .int, .ident "f", [], true, [.ret (mkInt 1)]⟩
    (by simp [buildClassInfo, ParamTy.subst, Ty.subst, vPT])
  rcases hmf with ⟨_, _, _, _, hover, _⟩
  obtain ⟨b, hb, hvirt, _⟩ := hover rfl
  simp [prog97, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
    ClassKey.subst, Ty.substList, ClassTable.bases, ClassTable.chain, chainAux, ClassTable.lookup, ck] at hb
  subst hb
  simp [prog97, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
    ClassKey.subst, Ty.substList, ClassTable.virt, ClassTable.chain, chainAux, ClassTable.lookup,
    MethodInfo.paramTys, ck] at hvirt

-- Test 98: field shadowing a base class field
def prog98 : Program :=
  [ .clsDef "Base" none [.field .pub .int "x"]
  , .clsDef "Derived" (some (ck "Base")) [.field .pub .int "x"]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test98 : ∀ Δ, ¬ ProgCheck prog98 Δ := by
  intro Δ h
  cases h with | prog insts hi hwf _ _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  have hd := hwf.classesValid
    (buildClassInfo (ck "Derived") 1 (some (ck "Base")) [] [.field .pub .int "x"])
    (by simp [prog98, buildClassTable, flattenProgram, flattenDecls, flattenDecl, ck])
  rcases hd with ⟨_, _, _, _, _, _, _, _, hnoShadow⟩
  exact hnoShadow ⟨.pub, .int, "x"⟩ (by simp [buildClassInfo, Ty.subst]) (ck "Base")
    (by simp [prog98, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
      ClassKey.subst, Ty.substList, ClassTable.bases, ClassTable.chain, chainAux, ClassTable.lookup, ck])
    (buildClassInfo (ck "Base") 0 none [] [.field .pub .int "x"])
    (by simp [prog98, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
      ClassTable.lookup, ck])
    ⟨.pub, .int, "x"⟩ (by simp [buildClassInfo, Ty.subst]) rfl

-- Test 99: unused class template with no specialization in `Inst(P)`
def prog99 : Program :=
  [ .tmplDef ["T"] "Unused" none [.field .pub (.tparam "T") "x"]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test99 : ∀ Δ, ¬ ProgCheck prog99 Δ := by
  intro Δ h
  cases h with | prog insts hi hwf _ _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  have ⟨s, hs, _⟩ := hwf.noUnusedTemplates
    ⟨qn "Unused", 0, ["T"], none, [.field .pub (.tparam "T") "x"]⟩
    (by simp [prog99, flattenProgram, flattenDecls, flattenDecl, qn])
  simp at hs

-- Test 100: accessing a field of an incomplete (forward-declared only) class before its definition
def prog100 : Program :=
  [ .clsFwd "Later"
  , .fnDef .int "peek" [valP (.ptr (cTy "Later")) "p"]
      [.ret (.field (.deref (.var "p")) "x")]
  , .clsDef "Later" none [.field .pub .int "x"]
  , .fnDef .int "main" [] [.ret (mkInt 0)] ]

theorem test100 : ∀ Δ, ¬ ProgCheck prog100 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "peek" [vPT (.ptr (cTy "Later"))], [valP (.ptr (cTy "Later")) "p"], ⟨.int, false⟩,
      [.ret (.field (.deref (.var "p")) "x")], 1, none, [], false⟩
    (by simp [prog100, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl, valP, vPT])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with
  | tRetVal _ _ _ _ _ _ _ ht _ =>
    cases ht with | tField =>
    rename_i κ S k fi hcomp hacc hte hlk _
    cases hte with | tDeref =>
    rename_i htv
    cases htv with | tVar =>
    rename_i hvar
    simp [paramEnv, TyEnv.lookup, valP, ClassKey.toTy, cTy] at hvar
    have hκ : κ = ck "Later" := by
      cases κ; simp [ck] at hvar ⊢; exact ⟨hvar.1.symm, hvar.2⟩
    subst hκ
    simp [prog100, buildClassTable, flattenProgram, flattenDecls, flattenDecl, buildClassInfo,
      ClassTable.complete, ClassTable.lookup, ck] at hcomp
  | tRetRef _ _ _ hr => simp at hr
  | tRetVoidExpr _ _ _ hr => simp at hr

-- Audit regressions 104–107: nonexistent class, namespace as type, unapplied template, use before decl
def prog104 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr (cTy "Ghost")) "p" .nullptr
      , .ret (mkInt 0) ] ]

theorem test104 : ∀ Δ, ¬ ProgCheck prog104 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr (cTy "Ghost")) "p" .nullptr, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog104, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ hdecl _ _ _ _ =>
  simp [prog104, flattenProgram, flattenDecls, flattenDecl, isDeclaredAt, cTy] at hdecl

def prog105 : Program :=
  [ .ns "N" []
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "N")) "p" .nullptr
      , .ret (mkInt 0) ] ]

theorem test105 : ∀ Δ, ¬ ProgCheck prog105 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr (cTy "N")) "p" .nullptr, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog105, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ hdecl _ _ _ _ =>
  simp [prog105, flattenProgram, flattenDecls, flattenDecl, isDeclaredAt, cTy] at hdecl

def prog106 : Program :=
  [ .tmplDef ["T"] "Box" none [.field .pub (.tparam "T") "v"]
  , .fnDef .int "main" []
      [ .decl (.ptr (cTy "Box" [.int])) "ok" .nullptr
      , .decl (.ptr (cTy "Box")) "bad" .nullptr
      , .ret (mkInt 0) ] ]

theorem test106 : ∀ Δ, ¬ ProgCheck prog106 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [ck "Box" [.int]] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩,
      [.decl (.ptr (cTy "Box" [.int])) "ok" .nullptr, .decl (.ptr (cTy "Box")) "bad" .nullptr, .ret (mkInt 0)],
      1, none, [], false⟩
    (by simp [prog106, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ _ hcs1 =>
  cases hcs1 with | cons _ _ _ _ _ hc2 _ =>
  cases hc2 with | tDecl _ _ _ _ _ _ _ hdecl _ _ _ _ =>
  simp [prog106, flattenProgram, flattenDecls, flattenDecl, isDeclaredAt, cTy] at hdecl

def prog107 : Program :=
  [ .fnDef .int "main" []
      [ .decl (.ptr (cTy "Later")) "p" .nullptr
      , .ret (mkInt 0) ]
  , .clsDef "Later" none [] ]

theorem test107 : ∀ Δ, ¬ ProgCheck prog107 Δ := by
  intro Δ h
  cases h with | prog insts hi _ hbodies _ _ =>
  have : insts = [] := Option.some.inj (by rw [← hi]; rfl)
  subst this
  obtain ⟨Γ', hcs⟩ := hbodies
    ⟨.fn "main" [], [], ⟨.int, false⟩, [.decl (.ptr (cTy "Later")) "p" .nullptr, .ret (mkInt 0)], 0, none, [], false⟩
    (by simp [prog107, buildFunTable, buildClassTable, flattenProgram, flattenDecls, flattenDecl])
  cases hcs with | cons _ _ _ _ _ hc _ =>
  cases hc with | tDecl _ _ _ _ _ _ _ hdecl _ _ _ _ =>
  simp [prog107, flattenProgram, flattenDecls, flattenDecl, isDeclaredAt, cTy] at hdecl

/-- Compile-time witness tying all 34 kernel-checked theorems together. -/
theorem allStaticTheorems :
    (ProgCheck prog71 emptyΔ) ∧
    (ProgCheck prog72' Δ72') ∧
    (ProgCheck prog73 Δ73) ∧
    (ProgCheck prog74 Δ74) ∧
    (ProgCheck prog75 Δ75) ∧
    (ProgCheck prog76 emptyΔ) ∧
    (ProgCheck prog77 Δ77) ∧
    (ProgCheck prog78 Δ78) ∧
    (ProgCheck prog79 Δ79) ∧
    (ProgCheck prog80 Δ80) ∧
    (ProgCheck prog81 emptyΔ) ∧
    (ProgCheck prog82 Δ82) ∧
    (ProgCheck prog83 Δ83) ∧
    (ProgCheck prog84 Δ84) ∧
    (∀ Δ₁ Δ₂, ProgCheck prog85 Δ₁ → ProgCheck prog85 Δ₂ → ∀ k, Δ₁ k = Δ₂ k) ∧
    (∀ Δ, ¬ ProgCheck prog86 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog87 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog88 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog89 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog90 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog91 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog92 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog93 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog94 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog95 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog96 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog97 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog98 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog99 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog100 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog104 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog105 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog106 Δ) ∧
    (∀ Δ, ¬ ProgCheck prog107 Δ) :=
  ⟨ test71, test72, test73, test74, test75
  , test76, test77, test78, test79, test80
  , test81, test82, test83, test84, test85
  , test86, test87, test88, test89, test90
  , test91, test92, test93, test94, test95
  , test96, test97, test98, test99, test100
  , test104, test105, test106, test107 ⟩

/-! ## Runner -/

#eval show IO Unit from do
  let n1 ← runGrammarTests
  let n2 ← runTyConstInstTests
  let n3 ← runTableTests
  let nTheorems := 34
  let total := n1 + n2 + n3 + nTheorems
  expect 107 (total == 107) s!"expected 107 tests, got {total}"
  IO.println s!"{total}/107 Bare Core C++ tests passed ({n1} grammar, {n2} types/constEval/Inst, {n3} tables, {nTheorems} static semantics theorems)"

end BareTest
