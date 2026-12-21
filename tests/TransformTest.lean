import CoreCpp

/-!
# Tests for Core C++ → Bare Core C++ (`B`) transformation

Covers:
1. Positive programs verifying parsing, transformation, strict preorder label
   uniqueness, `CoreCpp.Bare.Grammar` acceptance of the printed image, strict
   idempotence (`transform ∘ parse ∘ print ∘ transform = transform`), and
   differential exit-code agreement with `g++ -std=c++17`.
2. Lexer and parser rejections (block comments `/*`, removed legacy constructs,
   and C++17 precedence/syntax alignment).
3. All nine transformation failure classes and symbol-table integrity checks.

Run from the repository root with `lake env lean tests/TransformTest.lean`.
-/

namespace TransformTest

open LL1
open CoreCpp
open CoreCpp.Transform
open CoreCpp.Bare
open CoreCpp.Bare.Grammar

/-! ## Bare grammar acceptance checker (uses `CoreCpp.Bare.Grammar.table`) -/

private def tokenToBareTerm : Token → Option Term
  | .kw s     => some (.kw s)
  | .sym s    => some (.sym s)
  | .typeId _ => some .typeId
  | .varId _  => some .varId
  | .nsId _   => some .nsId
  | .intLit _ => some .intLit
  | .eof      => none

def parseBare (src : String) : Bool :=
  match CoreCpp.lex src with
  | .error _ => false
  | .ok toks =>
    let terms := toks.toList.filterMap tokenToBareTerm
    match grammar.parse table id terms with
    | .ok deriv => (grammar.tree terms deriv).isSome
    | .error _ => false

/-! ## All labels in a `Bare.Program` in preorder -/

def memberLabels : Bare.Member → List Label
  | .field .. => []
  | .method _ _ _ _ _ _ b => Cmd.labelsList b
  | .ctor _ _ _ b => Cmd.labelsList b
  | .dtor _ _ _ b => Cmd.labelsList b

mutual
def declLabels : Bare.Decl → List Label
  | .ns _ ds => declsLabels ds
  | .clsFwd _ => []
  | .clsDef _ _ ms | .tmplDef _ _ _ ms => ms.flatMap memberLabels
  | .fnDecl .. => []
  | .fnDef _ _ _ b => Cmd.labelsList b

def declsLabels : List Bare.Decl → List Label
  | [] => []
  | d :: ds => declLabels d ++ declsLabels ds
end

def labelsAreStrictPreorder (p : Bare.Program) : Bool :=
  let ls := declsLabels p
  ls == List.range ls.length

/-! ## Differential execution with `g++ -std=c++17` -/

def compileAndRunCpp (tag : String) (code : String) : IO UInt32 := do
  let srcPath := s!"/tmp/corecpp_tr_{tag}.cpp"
  let binPath := s!"/tmp/corecpp_tr_{tag}.out"
  IO.FS.writeFile srcPath code
  let comp ← IO.Process.output {
    cmd := "g++"
    args := #["-std=c++17", "-Wall", "-Wno-unused-variable", "-Wno-unused-but-set-variable",
              "-x", "c++", srcPath, "-o", binPath]
  }
  if comp.exitCode != 0 then
    throw (IO.userError s!"g++ failed on {tag}:\n{comp.stderr}\n--- code ---\n{code}")
  let run ← IO.Process.output { cmd := binPath, args := #[] }
  return run.exitCode

/-! ## Test harness -/

def checkPositive (idx : Nat) (desc : String) (src : String)
    (expectedExit : Option UInt32 := none) : IO Unit := do
  let prog ← match CoreCpp.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"Pos {idx} ({desc}): parse failed: {e}")
  let bare1 ← match transform prog with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"Pos {idx} ({desc}): transform failed: {e}")
  if !labelsAreStrictPreorder bare1 then
    throw (IO.userError s!"Pos {idx} ({desc}): labels not strict preorder: {declsLabels bare1}")
  let printed := Bare.Pretty.print bare1
  if !parseBare printed then
    throw (IO.userError s!"Pos {idx} ({desc}): printed B failed Bare.Grammar:\n{printed}")
  let prog2 ← match CoreCpp.parse printed with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"Pos {idx} ({desc}): re-parse of printed B failed: {e}\n{printed}")
  let bare2 ← match transform prog2 with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"Pos {idx} ({desc}): second transform failed: {e}\n{printed}")
  if reprStr bare1 != reprStr bare2 then
    throw (IO.userError s!"Pos {idx} ({desc}): transform not idempotent!\n--- printed ---\n{printed}")
  if let some want := expectedExit then
    let rcSrc ← compileAndRunCpp s!"src_{idx}" src
    let rcBare ← compileAndRunCpp s!"bare_{idx}" printed
    if rcSrc != want then
      throw (IO.userError s!"Pos {idx} ({desc}): g++ source exit {rcSrc} != expected {want}")
    if rcBare != rcSrc then
      throw (IO.userError s!"Pos {idx} ({desc}): g++ bare exit {rcBare} != source exit {rcSrc}\n{printed}")

def checkParseFail (idx : Nat) (desc : String) (src : String) : IO Unit := do
  match CoreCpp.parse src with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError s!"ParseFail {idx} ({desc}): unexpectedly parsed")

def checkTransformFail (idx : Nat) (desc : String) (src : String) : IO Unit := do
  let prog ← match CoreCpp.parse src with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"TrFail {idx} ({desc}): failed to parse (expected transform error): {e}")
  match transform prog with
  | .error _ => pure ()
  | .ok b => throw (IO.userError s!"TrFail {idx} ({desc}): unexpectedly transformed:\n{Bare.Pretty.print b}")

/-! ## Helper: build an inheritance chain of `n` classes -/

def mkClassChainSrc (n : Nat) : String :=
  let classes := (List.range n).map fun i =>
    if i == 0 then "class C0 { public: int f0; };"
    else s!"class C{i} : public C{i - 1} \{ public: int f{i}; };"
  "\n".intercalate classes ++ "\nint main() { return 0; }"

/-! ## Positive tests (rules, lookup edge cases, idempotence, g++ differential) -/

def runPositiveTests : IO Nat := do
  -- 1. Tr-If (without else and with else)
  checkPositive 1 "Tr-If with and without else" "
    int main() {
      int x = 1;
      if (x == 1) { x = 10; }
      if (x == 2) { x = 99; } else { x = x + 5; }
      return x;
    }" (some 15)

  -- 2. Tr-For (LocalDecl int/auto/ref, ExprStatement init, nested for shadowing)
  checkPositive 2 "Tr-For variants and nested shadowing" "
    int main() {
      int sum = 0;
      for (int i = 0; i < 4; i = i + 1) {
        for (auto i = 0; i < 3; i = i + 1) {
          sum = sum + 1;
        }
        { int i = 100; sum = sum + i - 100; }
      }
      int k = 0;
      for (k = 1; k <= 3; k = k + 1) {
        int k = 5;
        sum = sum + k;
      }
      int& r = k;
      for (int& i = r; i < 6; i = i + 1) {
        sum = sum + 1;
      }
      return sum;
    }" (some 29)

  -- 3. Tr-Arrow (field and method call, chained arrows)
  checkPositive 3 "Tr-Arrow chained field and method calls" "
    class Inner {
      public:
        int v;
        int add(int k) { return v + k; }
    };
    class Outer {
      public:
        Inner* inPtr;
        Inner* get() { return inPtr; }
    };
    int main() {
      Inner* i = new Inner();
      i->v = 7;
      Outer* o = new Outer();
      o->inPtr = i;
      int r = o->get()->add(o->inPtr->v);
      delete o;
      delete i;
      return r;
    }" (some 14)

  -- 4. Tr-Local vs Tr-Member, hiding, this->x, complete-class context
  checkPositive 4 "Tr-Local, Tr-Member, hiding and complete-class context" "
    class Counter {
      public:
        int get() { return read() + val; }
        int read() { return val; }
        int shadowParam(int val) { return val + this->val; }
        int shadowLocal() {
          int val = this->val + 1;
          return val;
        }
        int val;
    };
    int main() {
      Counter* c = new Counter();
      c->val = 5;
      int r = c->get() + c->shadowParam(2) + c->shadowLocal();
      delete c;
      return r;
    }" (some 23)

  -- 5. Tr-Function, forward declarations, mutual recursion and overloading
  checkPositive 5 "Tr-Function forward decls, mutual recursion and overloading" "
    int inc(int x);
    int inc(bool b);
    bool even(int n);
    bool odd(int n) {
      if (n == 0) { return false; }
      return even(n - 1);
    }
    bool even(int n) {
      if (n == 0) { return true; }
      return odd(n - 1);
    }
    int inc(int x) { return x + 1; }
    int inc(bool b) { return b ? 10 : 20; }
    int main() {
      return inc(4) + inc(even(6));
    }" (some 15)

  -- 6. Namespaces: nested, reopened, shadowing, partial vs global qualification
  checkPositive 6 "Namespaces reopened and shadowed with partial and global qual" "
    namespace A {
      class X { public: int v; };
    }
    namespace A {
      class Y : public X { public: int w; };
    }
    namespace B {
      namespace A {
        class Z { public: int z; };
      }
      class Holder {
        public:
          A::Z* localA;
          ::A::Y* globalA;
      };
    }
    int main() {
      B::Holder* h = new B::Holder();
      h->localA = new B::A::Z();
      h->globalA = new A::Y();
      h->localA->z = 3;
      h->globalA->v = 4;
      h->globalA->w = 5;
      int r = h->localA->z + h->globalA->v + h->globalA->w;
      delete h->localA;
      delete h->globalA;
      delete h;
      return r;
    }" (some 12)

  -- 7. [basic.lookup.qual] ¶1: locals, params, fields and methods do NOT hide namespaces before ::
  checkPositive 7 "lookupQualifier ignores locals, params, fields and methods" "
    namespace geo {
      class Point { public: int x; };
    }
    class Helper {
      public:
        int geo() { return 1; }
        geo::Point* wrap(int geo) {
          geo::Point* p = new geo::Point();
          p->x = geo + this->geo();
          return p;
        }
    };
    class Canvas {
      public:
        int geo;
        geo::Point* make(int v) {
          geo::Point* geo = new geo::Point();
          geo->x = v + this->geo;
          return geo;
        }
    };
    int main() {
      Helper* h = new Helper();
      geo::Point* p1 = h->wrap(2);
      Canvas* c = new Canvas();
      c->geo = p1->x;
      geo::Point* geo = c->make(7);
      int r = geo->x;
      delete geo;
      delete c;
      delete p1;
      delete h;
      return r;
    }" (some 10)

  -- 8. Templates: injected-class-name with/without args, multi-param, nested < ::
  checkPositive 8 "Template injected-class-name, multi-param, nested specializations" "
    template <typename T>
    class Node {
      public:
        T val;
        Node* next;
        Node<int>* meta;
        Node(T v, Node* n) {
          val = v;
          next = n;
          meta = nullptr;
        }
    };
    template <typename K, typename V>
    class Pair {
      public:
        K first;
        V second;
        Pair(K a, V b) { first = a; second = b; }
    };
    int main() {
      Node<int>* n1 = new Node<int>(10, nullptr);
      Node<int>* n2 = new Node<int>(20, n1);
      Pair<Node<int>*, Node<Node<int>*>*>* p =
        new Pair<Node<int>*, Node<Node<int>*>*>(n2, new Node<Node<int>*>(n1, nullptr));
      int r = p->first->val + p->second->val->val;
      delete p->second;
      delete p;
      delete n2;
      delete n1;
      return r;
    }" (some 30)

  -- 9. Multi-level template base substitution and inherited injected-class-name
  checkPositive 9 "Non-dependent template base chain and inherited injected-class-name" "
    namespace Lib {
      template <typename U>
      class Grand {
        public:
          U g;
      };
    }
    template <typename T>
    class Mid : public Lib::Grand<T*> {
      public:
        T m;
    };
    class Leaf : public Mid<int> {
      public:
        Grand* asGrand() { return this; }
        Grand<bool>* other;
        int read() { return *g + m; }
    };
    int main() {
      int* a = new int[1]();
      a[0] = 11;
      Leaf* l = new Leaf();
      l->g = a;
      l->m = 7;
      l->other = nullptr;
      Lib::Grand<int*>* gr = l->asGrand();
      int r = l->read() + *(gr->g);
      delete l;
      delete[] a;
      return r;
    }" (some 29)

  -- 10. Base clause of class template referencing self via enclosing namespace (classChain = [])
  checkPositive 10 "Template base clause referencing template via enclosing namespace" "
    template <typename U>
    class Base {
      public:
        U link;
    };
    template <typename T>
    class Box : public Base<Box<T>*> {
      public:
        T v;
        Box(T x) { v = x; this->link = nullptr; }
    };
    int main() {
      Box<int>* b = new Box<int>(42);
      int r = b->v;
      delete b;
      return r;
    }" (some 42)

  -- 11. Dependent base with explicit this->x vs non-dependent base with unqualified x
  checkPositive 11 "Dependent base with this->x and non-dependent base unqualified" "
    template <typename U>
    class Base {
      public:
        int x;
    };
    template <typename T>
    class DepSub : public Base<T> {
      public:
        int get() { return this->x; }
    };
    template <typename T>
    class NonDepSub : public Base<int> {
      public:
        int get() { return x; }
    };
    int main() {
      DepSub<bool>* d = new DepSub<bool>();
      d->x = 13;
      NonDepSub<bool>* n = new NonDepSub<bool>();
      n->x = 17;
      int r = d->get() + n->get();
      delete n;
      delete d;
      return r;
    }" (some 30)

  -- 12. Virtual dispatch, override, virtual dtor, operator+, operator[] returning ref
  checkPositive 12 "Virtual dispatch, override, virtual dtor and operators" "
    class Shape {
      public:
        virtual ~Shape() { }
        virtual int area() { return 0; }
    };
    class Rect : public Shape {
      private:
        int w;
        int h;
      public:
        Rect(int a, int b) { w = a; h = b; }
        int area() override { return w * h; }
    };
    class Vec {
      private:
        int* data;
      public:
        Vec(int n) { data = new int[n](); }
        ~Vec() { delete[] data; }
        int& operator[](int i) { return data[i]; }
        int operator+(int k) { return data[0] + k; }
    };
    int main() {
      Shape* s = new Rect(3, 4);
      Vec* v = new Vec(2);
      (*v)[0] = s->area();
      int r = (*v) + 5;
      delete v;
      delete s;
      return r;
    }" (some 17)

  -- 13. Multi-level pointers and arrays of pointers
  checkPositive 13 "Multi-level pointers and pointer arrays" "
    class Item { public: int x; };
    int main() {
      Item** arr = new Item*[2]();
      arr[0] = new Item();
      arr[0]->x = 25;
      int** rows = new int*[1]();
      rows[0] = new int[2]();
      rows[0][1] = 17;
      int r = arr[0]->x + rows[0][1];
      delete[] rows[0];
      delete[] rows;
      delete arr[0];
      delete[] arr;
      return r;
    }" (some 42)

  -- 14. Precedence, associativity, -(-x), (c ? a : b) = v, (new ...)[0]
  checkPositive 14 "Pretty-printer precedence and associativity preservation" "
    int main() {
      int a = 1 - (2 - 3);
      int b = (1 + 2) * (3 - 1);
      int c = -(-4);
      int x = 10;
      int y = 20;
      (true ? x : y) = 7;
      int d = (false ? true : false) ? 1 : 2;
      int* p = new int[2]();
      p[0] = 3;
      int e = (p)[0];
      delete[] p;
      return a + b + c + x + d + e;
    }" (some 24)

  -- 15. Forward-declared class and redundant forward declaration after definition
  checkPositive 15 "Forward declarations before and after class definition" "
    class B;
    class A { public: B* b; };
    class B { public: A* a; int v; };
    class A;
    int main() {
      A* a = new A();
      B* b = new B();
      a->b = b;
      b->a = a;
      b->v = 9;
      int r = a->b->v;
      delete b;
      delete a;
      return r;
    }" (some 9)

  -- 16. Cross-namespace inheritance with same short class name
  checkPositive 16 "Cross-namespace inheritance with same short class name" "
    namespace A {
      class Foo { public: int a; };
    }
    namespace B {
      class Foo : public A::Foo {
        public:
          int b;
          Foo* self() { return this; }
          A::Foo* asBase() { return this; }
      };
    }
    int main() {
      B::Foo* f = new B::Foo();
      f->a = 3;
      f->b = 8;
      int r = f->self()->b + f->asBase()->a;
      delete f;
      return r;
    }" (some 11)

  -- 17. new T() and new T[n]() inside class templates
  checkPositive 17 "new T() and new T[n]() inside templates" "
    class Cell { public: int v; Cell() { v = 6; } };
    template <typename T>
    class Maker {
      public:
        T* one() { return new T(); }
    };
    template <typename T>
    class Buf {
      public:
        T* alloc(int n) { return new T[n](); }
    };
    int main() {
      Maker<Cell>* m = new Maker<Cell>();
      Cell* c = m->one();
      Buf<int>* b = new Buf<int>();
      int* a = b->alloc(2);
      a[1] = c->v + 4;
      int r = a[1];
      delete[] a;
      delete b;
      delete c;
      delete m;
      return r;
    }" (some 10)

  -- 18. Exact non-dependent base chain length 32 succeeds
  checkPositive 18 "Non-dependent base chain length 32 succeeds" (mkClassChainSrc 32) (some 0)

  return 18

/-! ## Lexer & parser rejection tests -/

def runParseRejectTests : IO Nat := do
  checkParseFail 1 "block comment /*" "int main() { int a = 1; int* p = nullptr; int x = a/*p; return x; }"
  checkParseFail 2 "lambda expression" "int main() { auto f = [=](int x) -> int { return x; }; return 0; }"
  checkParseFail 3 "function type in template args" "template <typename T> class F {}; int main() { F<int(int)>* f = nullptr; return 0; }"
  checkParseFail 4 "function inside namespace" "namespace N { int f() { return 0; } } int main() { return 0; }"
  checkParseFail 5 "c ? a : b = 5 divergence" "int main() { int b = 1; int c = 2; true ? b : c = 5; return b; }"
  checkParseFail 6 "new Box()->x without parens" "class Box { public: int x; }; int main() { return new Box()->x; }"
  checkParseFail 7 "new int[5]()[0] without parens" "int main() { return new int[5]()[0]; }"
  checkParseFail 8 "reference field int& x;" "class A { public: int& x; }; int main() { return 0; }"
  checkParseFail 9 "virtual operator member" "class A { public: virtual int operator+(int k) { return k; } }; int main() { return 0; }"
  checkParseFail 10 "override on operator member" "class A { public: int operator+(int k) override { return k; } }; int main() { return 0; }"
  checkParseFail 11 "override on destructor" "class A { public: ~A() override { } }; int main() { return 0; }"
  checkParseFail 12 "function object call (*f)(1)" "int main() { int* f = nullptr; return (*f)(1); }"
  return 12

/-! ## Transformation failure tests (all 9 classes + symbol table integrity) -/

def runTransformFailTests : IO Nat := do
  -- Failure 1: lookup errors
  checkTransformFail 1 "1a: undeclared variable" "int main() { return x; }"
  checkTransformFail 2 "1a: undeclared type" "int main() { Ghost* p = nullptr; return 0; }"
  checkTransformFail 3 "1a: undeclared function" "int main() { return missing(); }"
  checkTransformFail 4 "1b: function used before declaration" "int f() { return g(); } int g() { return 1; } int main() { return 0; }"
  checkTransformFail 5 "1b: class used before declaration" "int main() { Later* p = nullptr; return 0; } class Later {};"
  checkTransformFail 6 "1b: template used before declaration" "int main() { Box<int>* p = nullptr; return 0; } template <typename T> class Box {};"
  checkTransformFail 7 "1c: namespace used as type" "namespace N {} int main() { N* p = nullptr; return 0; }"
  checkTransformFail 8 "1d: class used as namespace" "class C {}; int main() { C::X* p = nullptr; return 0; }"
  checkTransformFail 9 "1d: template param used as namespace" "namespace M { class X {}; } template <typename M> class C { public: M::X* p; }; int main() { return 0; }"
  checkTransformFail 10 "1e: template without args outside scope" "template <typename T> class Box {}; int main() { Box* p = nullptr; return 0; }"
  checkTransformFail 11 "1e: qualified N::Box without args inside Box" "namespace N { template <typename T> class Box { public: N::Box* p; }; } int main() { return 0; }"
  checkTransformFail 12 "1e: globally qualified ::Box without args inside Box" "template <typename T> class Box { public: ::Box* p; }; int main() { return 0; }"
  checkTransformFail 13 "1e: Box without args in Box's own base clause" "template <typename U> class Base {}; template <typename T> class Box : public Base<Box*> {}; int main() { return 0; }"
  checkTransformFail 14 "1f: template args on non-template class" "class Plain {}; int main() { Plain<int>* p = nullptr; return 0; }"
  checkTransformFail 15 "1f: template args on type parameter" "template <typename T> class Box { public: T<int>* p; }; int main() { return 0; }"
  checkTransformFail 16 "1g: wrong template arity" "template <typename K, typename V> class Pair {}; int main() { Pair<int>* p = nullptr; return 0; }"

  -- Failure 2: entity kind errors & this outside member
  checkTransformFail 17 "2a: call names local variable" "int main() { int f = 1; return f(); }"
  checkTransformFail 18 "2a: call names field hiding global fn" "int f() { return 1; } class B { public: int f; }; class D : public B { public: int m() { return f(); } }; int main() { return 0; }"
  checkTransformFail 19 "2b: non-call names function" "int f() { return 1; } int main() { return f; }"
  checkTransformFail 20 "2b: non-call names method hiding base field" "class B { public: int f; }; class D : public B { public: int f() { return 1; } int m() { return f; } }; int main() { return 0; }"
  checkTransformFail 21 "2c: this outside member body" "int main() { auto p = this; return 0; }"

  -- Failure 3: local variable in its own initializer
  checkTransformFail 22 "3a: local var in own initializer" "int main() { int x = 1; { int x = x + 1; } return 0; }"
  checkTransformFail 23 "3b: local var hides field in own initializer" "class C { public: int x; int f() { int x = x; return x; } }; int main() { return 0; }"
  checkTransformFail 24 "3c: for-init var in own initializer" "int main() { for (int i = i; i < 3; i = i + 1) { } return 0; }"

  -- Failure 4: base class errors
  checkTransformFail 25 "4a: self-inheritance plain class" "class A : public A {}; int main() { return 0; }"
  checkTransformFail 26 "4a: self-inheritance template class" "template <typename T> class A : public A<T> {}; int main() { return 0; }"
  checkTransformFail 27 "4b: non-dependent base chain exceeds 32" (mkClassChainSrc 33)
  checkTransformFail 28 "4c: forward-declared base" "class B; class D : public B {}; class B {}; int main() { return 0; }"
  checkTransformFail 29 "4d: bare template param as base" "template <typename T> class D : public T {}; int main() { return 0; }"
  checkTransformFail 30 "4e: unqualified member in dependent base" "template <typename T> class B { public: int x; }; template <typename T> class D : public B<T> { public: int f() { return x; } }; int main() { return 0; }"

  -- Failure 5: for body redeclares init variable at outermost level
  checkTransformFail 31 "5a: for body redeclares int init var" "int main() { for (int i = 0; i < 3; i = i + 1) { int i = 5; } return 0; }"
  checkTransformFail 32 "5b: for body redeclares auto init var" "int main() { for (auto i = 0; i < 3; i = i + 1) { int i = 5; } return 0; }"
  checkTransformFail 33 "5c: for body redeclares ref init var" "int main() { int k = 0; for (int& i = k; i < 3; i = i + 1) { int i = 5; } return 0; }"

  -- Failure 6: duplicate local in one block
  checkTransformFail 34 "6: duplicate local in block" "int main() { int x = 1; int x = 2; return x; }"

  -- Failure 7: outermost block redeclares parameter
  checkTransformFail 35 "7a: function outermost block redeclares param" "int f(int x) { int x = 2; return x; } int main() { return 0; }"
  checkTransformFail 36 "7b: method outermost block redeclares param" "class C { public: int f(int x) { int x = 2; return x; } }; int main() { return 0; }"

  -- Failure 8: template parameter errors
  checkTransformFail 37 "8a: duplicate template params" "template <typename T, typename T> class C {}; int main() { return 0; }"
  checkTransformFail 38 "8b: template param named after class" "template <typename Box> class Box {}; int main() { return 0; }"

  -- Failure 9: ctor/dtor name mismatch
  checkTransformFail 39 "9a: ctor name mismatch" "class A { public: B() {} }; int main() { return 0; }"
  checkTransformFail 40 "9b: dtor name mismatch" "class A { public: ~B() {} }; int main() { return 0; }"

  -- Failure 10: symbol table integrity
  checkTransformFail 41 "10a: duplicate class definition" "class A {}; class A {}; int main() { return 0; }"
  checkTransformFail 42 "10b: namespace and class clash" "namespace A {} class A {}; int main() { return 0; }"
  checkTransformFail 43 "10c: namespace and function clash" "namespace f {} int f() { return 0; } int main() { return 0; }"
  checkTransformFail 44 "10d: class fwd then template clash" "class A; template <typename T> class A {}; int main() { return 0; }"
  checkTransformFail 45 "10e: duplicate parameter name on fnDecl" "int f(int x, int x); int main() { return 0; }"
  checkTransformFail 46 "10f: same-class field and method clash" "class A { public: int x; int x() { return 0; } }; int main() { return 0; }"

  return 46

#eval show IO Unit from do
  let nPos ← runPositiveTests
  let nParseFail ← runParseRejectTests
  let nTrFail ← runTransformFailTests
  let total := nPos + nParseFail + nTrFail
  IO.println s!"{total}/{total} Transform tests passed ({nPos} positive with Bare.Grammar + idempotence + g++ -std=c++17, {nParseFail} lex/parse rejections, {nTrFail} transform rejections)"

end TransformTest
