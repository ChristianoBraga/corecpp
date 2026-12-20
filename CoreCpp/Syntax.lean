/-!
# Core C++ abstract syntax

Basic types, class and pointer types, types of the library, function types,
expressions, lambdas, commands, classes with fields, methods, constructors,
destructors and single inheritance, and functions. A statement is a command or an expression
followed by `;`. Assignment and `delete` are commands. One inductive type per
class of nonterminals of the grammar of the blueprint, section 1.2. Namespaces
are flattened by the parser into qualified class names, `N::C`.
-/

namespace CoreCpp

/-- Types. `cls` is a class type, reached only through a pointer, `ptr` a
pointer type, `lib n args` an instance of a class template `n` of the library,
such as `std::vector<int>`, `fn ret params` the function type `ret(params)`, the
argument of `std::function`, and `nullT` the type of `nullptr`, which converts to any pointer type
and never names a variable. -/
inductive Ty where
  | int | bool | void
  | cls (name : String)
  | ptr (t : Ty)
  | lib (name : String) (args : List Ty)
  | fn (ret : Ty) (params : List Ty)
  | nullT
  deriving Repr, Inhabited

/-! The equality of types, by structural recursion so that the kernel reduces
it. The handler of `deriving BEq` gives an opaque function on a nested
inductive type, and `deriving DecidableEq` does not apply to one. -/

mutual
/-- The equality of two types. -/
def Ty.beq : Ty → Ty → Bool
  | .int, .int | .bool, .bool | .void, .void | .nullT, .nullT => true
  | .cls a, .cls b => a == b
  | .ptr a, .ptr b => Ty.beq a b
  | .lib n as, .lib m bs => n == m && Ty.beqList as bs
  | .fn r as, .fn s bs => Ty.beq r s && Ty.beqList as bs
  | _, _ => false

/-- The equality of two lists of types, element by element. -/
def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false
end

mutual
theorem Ty.eq_of_beq : ∀ {a b : Ty}, Ty.beq a b = true → a = b
  | .int, .int, _ | .bool, .bool, _ | .void, .void, _ | .nullT, .nullT, _ => rfl
  | .cls a, .cls b, h => by simp [Ty.beq] at h; rw [h]
  | .ptr a, .ptr b, h => by simp [Ty.beq] at h; rw [Ty.eq_of_beq h]
  | .lib n as, .lib m bs, h => by
    simp [Ty.beq] at h; rw [h.1, Ty.eqList_of_beqList h.2]
  | .fn r as, .fn s bs, h => by
    simp [Ty.beq] at h; rw [Ty.eq_of_beq h.1, Ty.eqList_of_beqList h.2]
  | .int, .bool, h | .int, .void, h | .int, .cls _, h | .int, .ptr _, h
  | .int, .lib .., h | .int, .fn .., h | .int, .nullT, h
  | .bool, .int, h | .bool, .void, h | .bool, .cls _, h | .bool, .ptr _, h
  | .bool, .lib .., h | .bool, .fn .., h | .bool, .nullT, h
  | .void, .int, h | .void, .bool, h | .void, .cls _, h | .void, .ptr _, h
  | .void, .lib .., h | .void, .fn .., h | .void, .nullT, h
  | .cls _, .int, h | .cls _, .bool, h | .cls _, .void, h | .cls _, .ptr _, h
  | .cls _, .lib .., h | .cls _, .fn .., h | .cls _, .nullT, h
  | .ptr _, .int, h | .ptr _, .bool, h | .ptr _, .void, h | .ptr _, .cls _, h
  | .ptr _, .lib .., h | .ptr _, .fn .., h | .ptr _, .nullT, h
  | .lib .., .int, h | .lib .., .bool, h | .lib .., .void, h | .lib .., .cls _, h
  | .lib .., .ptr _, h | .lib .., .fn .., h | .lib .., .nullT, h
  | .fn .., .int, h | .fn .., .bool, h | .fn .., .void, h | .fn .., .cls _, h
  | .fn .., .ptr _, h | .fn .., .lib .., h | .fn .., .nullT, h
  | .nullT, .int, h | .nullT, .bool, h | .nullT, .void, h | .nullT, .cls _, h
  | .nullT, .ptr _, h | .nullT, .lib .., h | .nullT, .fn .., h => by simp [Ty.beq] at h

theorem Ty.eqList_of_beqList : ∀ {as bs : List Ty}, Ty.beqList as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp [Ty.beqList] at h; rw [Ty.eq_of_beq h.1, Ty.eqList_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beqList] at h
end

mutual
theorem Ty.beq_refl : ∀ a : Ty, Ty.beq a a = true
  | .int | .bool | .void | .nullT => rfl
  | .cls a => by simp [Ty.beq]
  | .ptr a => by simp [Ty.beq, Ty.beq_refl a]
  | .lib n as => by simp [Ty.beq, Ty.beqList_refl as]
  | .fn r as => by simp [Ty.beq, Ty.beq_refl r, Ty.beqList_refl as]

theorem Ty.beqList_refl : ∀ as : List Ty, Ty.beqList as as = true
  | [] => rfl
  | a :: as => by simp [Ty.beqList, Ty.beq_refl a, Ty.beqList_refl as]
end

instance : BEq Ty := ⟨Ty.beq⟩

instance : LawfulBEq Ty where
  eq_of_beq := Ty.eq_of_beq
  rfl := Ty.beq_refl _

instance : DecidableEq Ty := fun a b =>
  if h : Ty.beq a b then isTrue (Ty.eq_of_beq h) else isFalse fun e => h (e ▸ Ty.beq_refl a)

/-- The type as the design writes it, which is also the name a template
instantiation carries, `Stack<int>`, so the source and the expanded class
agree. -/
partial def Ty.toString : Ty → String
  | .int => "int" | .bool => "bool" | .void => "void"
  | .cls c => c
  | .ptr t => s!"{t.toString}*"
  | .lib n ts => s!"{n}<{", ".intercalate (ts.map Ty.toString)}>"
  | .fn r ps => s!"{r.toString}({", ".intercalate (ps.map Ty.toString)})"
  | .nullT => "nullptr_t"

instance : ToString Ty := ⟨Ty.toString⟩

/-- Class types are object types. Their values live in the store and are
never copied, so no variable, parameter or result has an object type. A type
of the library is an object type when its module gives `new` a signature, see
`Std.isObject`. -/
def Ty.isObject : Ty → Bool
  | .cls _ => true
  | _ => false

/-- Function types `τ(τ₁, …, τₖ)`, the types of lambdas and the template
argument of `std::function`. No variable has a function type. -/
def Ty.isFn : Ty → Bool
  | .fn .. => true
  | _ => false

/-- The type `std::function<τ(τ₁, …, τₖ)>` of the object that holds a closure
of result τ and parameters τ₁, …, τₖ. -/
def Ty.function (r : Ty) (ps : List Ty) : Ty := .lib "std::function" [.fn r ps]

/-- Whether a type is a `std::function`. -/
def Ty.isFunction : Ty → Bool
  | .lib "std::function" _ => true
  | _ => false

/-- The unary operators. -/
inductive UnOp where
  /-- Logical negation, `!e`. -/
  | not
  /-- Arithmetic negation, `-e`. -/
  | neg
  deriving Repr, BEq, DecidableEq

/-- The binary operators. -/
inductive BinOp where
  /-- Addition, `+`. -/
  | add
  /-- Subtraction, `-`. -/
  | sub
  /-- Multiplication, `*`. -/
  | mul
  /-- Division, `/`, truncated toward zero. -/
  | div
  /-- Remainder, `%`, with the sign of the dividend. -/
  | mod
  /-- Equality, `==`. -/
  | eq
  /-- Inequality, `!=`. -/
  | ne
  /-- Less than, `<`. -/
  | lt
  /-- Less than or equal, `<=`. -/
  | le
  /-- Greater than, `>`. -/
  | gt
  /-- Greater than or equal, `>=`. -/
  | ge
  /-- Conjunction, `&&`, with short circuit. -/
  | and
  /-- Disjunction, `||`, with short circuit. -/
  | or
  deriving Repr, BEq, DecidableEq

/-- A parameter. `byRef` marks a `τ&` parameter, bound to the location of the
argument instead of to a fresh copy. -/
structure Param where
  ty    : Ty
  name  : String
  byRef : Bool := false
  deriving Repr, BEq, Inhabited

mutual

/-- Expressions.

The forms a program writes. `field` is `e.f`, `arrow` is `e->f`, `deref` is
`*e` and `index` is `e[i]`. `newObj C args` is `new C(args)`, which allocates
the object and runs the constructor, and `newLib τ args` is `new τ(args)` for
a type of the library, `new std::vector<int>(3)` for instance. `this` is the
location of the receiver inside a method.

`call f args` calls the function named `f`, or the `std::function` that a
reference `f` in scope names, or the method `f` of `this` inside a class.
`callFn e args` calls the `std::function` that `e` denotes, as in `(*f)(ē)`.
Function call is a form of `Expr` because `Args` is part of `PostfixExpr`.

`methodCall e arrow m args static sig` is `e.m(args)` when `arrow` is false
and `e->m(args)` when it is true. `lambda ps τ c` is `[=](ps) -> τ { c }`,
which the grammar admits only as an argument of `new`, and the type checker
only as the argument of `new std::function<F>(λ)`.

Two fields carry what the type checker learns and the evaluator needs. The
field `static` of `methodCall` is the class of the receiver as the type
checker sees it, which tells a dispatched call from a static one.

The field `sig` of `call` and of `methodCall` is the parameter type list of
the overload it chose, which picks one function or method out of an overload
set. Both fields are `none` as the parser leaves them, and `Typing.annotate`
fills them. -/
inductive Expr where
  | intLit  (n : Int)
  | boolLit (b : Bool)
  | nullptr
  | var     (x : String)
  | unop    (op : UnOp) (e : Expr)
  | binop   (op : BinOp) (l r : Expr)
  | cond    (c t e : Expr)
  | call    (f : String) (args : List Expr) (sig : Option (List Ty))
  | newObj  (c : String) (args : List Expr)
  | newLib  (t : Ty) (args : List Expr)
  | this
  | methodCall (recv : Expr) (arrow : Bool) (m : String) (args : List Expr) (static : Option String) (sig : Option (List Ty))
  | field   (e : Expr) (f : String)
  | arrow   (e : Expr) (f : String)
  | deref   (e : Expr)
  | index   (e i : Expr)
  | lambda  (params : List Param) (ret : Ty) (body : List Cmd)
  | callFn  (f : Expr) (args : List Expr)
  deriving Repr, BEq, Inhabited

/-- Commands. A block is a list of commands. `exprStmt` is the statement that
evaluates an expression and discards its value. `declRef` is the local
reference `τ& x = e`, a second name for the location `e` denotes. `delete e
static` is `delete e;`, with `static` the class of the pointer as the type
checker sees it, filled by `Typing.annotate`. -/
inductive Cmd where
  | block    (cs : List Cmd)
  | ite      (c : Expr) (t : List Cmd) (e : List Cmd)
  | while    (c : Expr) (body : List Cmd)
  | for      (init : Cmd) (c : Expr) (step : Cmd) (body : List Cmd)
  | ret      (e : Option Expr)
  | decl     (ty : Ty) (x : String) (init : Expr)
  | declRef  (ty : Ty) (x : String) (init : Expr)
  | declAuto (x : String) (init : Expr)
  | assign   (lhs rhs : Expr)
  | exprStmt (e : Expr)
  | delete   (e : Expr) (static : Option String)
  deriving Repr, BEq, Inhabited

end

mutual

/-- The variables an expression mentions, the candidates for capture by a
lambda. A nested lambda contributes its own free variables, its parameters
excluded. -/
partial def Expr.vars : Expr → List String
  | .var x => [x]
  | .this => ["this"]
  | .unop _ e | .deref e | .field e _ | .arrow e _ => e.vars
  | .binop _ a b | .index a b => a.vars ++ b.vars
  | .cond a b c => a.vars ++ b.vars ++ c.vars
  | .call _ es _ | .newObj _ es | .newLib _ es => es.flatMap Expr.vars
  | .callFn f es => f.vars ++ es.flatMap Expr.vars
  | .methodCall f _ _ es _ _ => f.vars ++ es.flatMap Expr.vars
  | .lambda ps _ b => (b.flatMap Cmd.vars).filter fun x => !(ps.any (·.name == x))
  | .intLit _ | .boolLit _ | .nullptr => []

partial def Cmd.vars : Cmd → List String
  | .block cs => cs.flatMap Cmd.vars
  | .ite c t e => c.vars ++ t.flatMap Cmd.vars ++ e.flatMap Cmd.vars
  | .while c b => c.vars ++ b.flatMap Cmd.vars
  | .for i c s b => i.vars ++ c.vars ++ s.vars ++ b.flatMap Cmd.vars
  | .ret none => []
  | .ret (some e) | .exprStmt e | .decl _ _ e | .declRef _ _ e | .declAuto _ e | .delete e _ => e.vars
  | .assign l r => l.vars ++ r.vars

end

structure Fun where
  ret    : Ty
  name   : String
  params : List Param
  body   : List Cmd
  deriving Repr, BEq, Inhabited

/-- Visibility of a member. Members before any section label are private, as
in C++. -/
inductive Vis where
  /-- A public member, visible to every expression. -/
  | pub
  /-- A private member, visible only inside a member body of the class that
  declares it. -/
  | priv
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A field of a class. -/
structure Field where
  /-- The type of the field. -/
  ty   : Ty
  /-- The name of the field. -/
  name : String
  /-- The visibility of the field. -/
  vis  : Vis := .pub
  deriving Repr, BEq, Inhabited

/-- A method, defined inside the class. `isVirtual` marks `virtual`, which
makes the call dispatch by the dynamic type of the receiver, and `isOverride`
marks `override`, required on a method that redefines a `virtual` one. An
operator member is a method whose name is `operator` followed by the
operator, `operator+` or `operator[]`, which the type checker reaches by
rewriting the infix form. -/
structure Method where
  /-- The name of the method. -/
  name       : String
  /-- The result type. -/
  ret        : Ty
  /-- The parameters. -/
  params     : List Param
  /-- The body, run with `this` bound to the receiver. -/
  body       : List Cmd
  /-- The visibility of the method. -/
  vis        : Vis := .pub
  /-- Whether the method is declared `virtual`. -/
  isVirtual  : Bool := false
  /-- Whether the method is declared `override`. -/
  isOverride : Bool := false
  /-- Whether the method returns a reference, `τ& m(…)`, so that a call to it
  denotes the location the body returns. -/
  retRef     : Bool := false
  deriving Repr, BEq, Inhabited

/-- Whether the method is virtual, declared `virtual` or marked `override`.
A method that overrides a virtual method is virtual whether or not it is
declared `virtual` (N4659 §13.3 paragraph 2), and `override` marks exactly
the methods that override one, by the rule T-Class. So a call through a
pointer to a middle class of a chain dispatches, and a third class may
override the method again. -/
def Method.virtual (m : Method) : Bool := m.isVirtual || m.isOverride

/-- The constructor of a class, named after the class and run by `new` after
the fields are allocated. -/
structure Ctor where
  /-- The parameters of the constructor. -/
  params : List Param
  /-- The body, run by `new C(args)` after the fields are allocated. -/
  body   : List Cmd
  deriving Repr, BEq, Inhabited

/-- The destructor of a class, `~C()`, run by `delete` before the locations of
the object leave the store. -/
structure Dtor where
  /-- The body, run by `delete` before the object leaves the store. -/
  body      : List Cmd
  /-- Whether the destructor is declared `virtual`, which makes `delete`
  through a pointer to the base well defined. -/
  isVirtual : Bool := false
  deriving Repr, BEq, Inhabited

/-- A class, with an optional base class, fields, methods, at most one
constructor and at most one destructor. Names are qualified by their
namespace, `N::C`. -/
structure ClassDecl where
  /-- The name of the class, qualified by its namespace when it has one. -/
  name    : String
  /-- The base class, when the class derives from one. -/
  base    : Option String := none
  /-- The fields declared by the class itself. -/
  fields  : List Field
  /-- The methods declared by the class itself. -/
  methods : List Method := []
  /-- The constructor, when the class declares one. -/
  ctor    : Option Ctor := none
  /-- The destructor, when the class declares one. -/
  dtor    : Option Dtor := none
  deriving Repr, BEq, Inhabited

/-- Top level declarations. A `tmpl T C` is a class template, the class `C`
with the type parameter `T`, which is never checked and never run. Only its
instantiations are, and `Templates.instantiate` adds one class per
instantiation the program mentions. A `libTmpl L Ts` is a class template of the
library and a `libFn f τ ps` a function of the library, both declared without a
body and given their semantics by a module, `CoreCpp.Std`. -/
inductive Decl where
  | cls  (c : ClassDecl)
  | fn   (f : Fun)
  | tmpl (param : String) (c : ClassDecl)
  | libTmpl (name : String) (params : List String)
  | libFn (name : String) (ret : Ty) (params : List Param)
  deriving Repr, BEq, Inhabited

/-- A program is a list of declarations. There are no global variables. -/
abbrev Program := List Decl

/-- The functions of the program, every overload included, in order. -/
def Program.funs (p : Program) : List Fun :=
  p.filterMap fun | .fn f => some f | _ => none

/-- The class table, the classes of the program in order. Templates are not
in it, only their instantiations. -/
def Program.classes (p : Program) : List ClassDecl :=
  p.filterMap fun | .cls c => some c | _ => none

/-- The class templates of the program, each with its type parameter. -/
def Program.templates (p : Program) : List (String × ClassDecl) :=
  p.filterMap fun | .tmpl t c => some (t, c) | _ => none

/-- The declarations of the library, the templates of `namespace std` and the
functions without a body, each with its number of parameters. -/
def Program.libDecls (p : Program) : List (String × Nat) :=
  p.filterMap fun
    | .libTmpl n ps => some (n, ps.length)
    | .libFn n _ ps => some (n, ps.length)
    | _ => none

/-- The template named c, with its type parameter. -/
def Program.lookupTemplate (p : Program) (c : String) : Option (String × ClassDecl) :=
  p.templates.find? (·.2.name == c)

/-- The declaration of the class named c. -/
def Program.lookupClass (p : Program) (c : String) : Option ClassDecl :=
  p.classes.find? (·.name == c)

/-- The chain of a class, the class itself, its base, the base of the base
and so on. A cycle or an unknown base ends the chain, and the type checker
rejects both. The fuel bounds the length of the chain at 64 classes, and the
recursion is structural on it. -/
def Program.chain (p : Program) (c : String) (fuel : Nat := 64) : List ClassDecl :=
  match fuel, p.lookupClass c with
  | 0, _ | _, none => []
  | fuel + 1, some cd =>
    match cd.base with
    | none => [cd]
    | some b => cd :: p.chain b fuel

/-- Every field of a class, the fields of the root base first, each with the
class that declares it. -/
def Program.allFields (p : Program) (c : String) : List (Field × String) :=
  (p.chain c).reverse.flatMap fun cd => cd.fields.map fun f => (f, cd.name)

/-- The field f as seen from class c, with the class that declares it. -/
def Program.findField (p : Program) (c f : String) : Option (Field × String) :=
  (p.allFields c).find? (·.1.name == f)

/-- The method m as seen from class c, the nearest declaration in the chain,
with the class that declares it. With m overloaded it is the first of the
overload set, and `findMethods` gives them all. -/
def Program.findMethod (p : Program) (c m : String) : Option (Method × String) :=
  (p.chain c).findSome? fun cd => (cd.methods.find? (·.name == m)).map (·, cd.name)

/-- The signature of a list of parameters, the types alone, which names one
member of an overload set. -/
def sigOf (ps : List Param) : List Ty := ps.map (·.ty)

/-- The overload set of the method m as seen from class c, one method per
signature, the nearest in the chain of c, each with the class that declares
it. A method of a derived class replaces the one of a base with the same
signature, and a different signature is another overload, without the name
hiding of C++. -/
def Program.findMethods (p : Program) (c m : String) : List (Method × String) :=
  ((p.chain c).flatMap fun cd => (cd.methods.filter (·.name == m)).map (·, cd.name)).foldl
    (fun acc (md, k) =>
      if acc.any fun (md', _) => sigOf md'.params == sigOf md.params then acc else acc ++ [(md, k)]) []

/-- The overload set of the functions named f. -/
def Program.funsNamed (p : Program) (f : String) : List Fun :=
  p.funs.filter (·.name == f)

/-- d is c or derives from c. -/
def Program.subclass (p : Program) (d c : String) : Bool :=
  (p.chain d).any (·.name == c)

/-- Some class in the chain of c declares a virtual destructor, so `delete`
through a pointer to c reaches the destructor of the dynamic type. -/
def Program.hasVirtualDtor (p : Program) (c : String) : Bool :=
  (p.chain c).any fun cd => cd.dtor.any (·.isVirtual)

end CoreCpp
