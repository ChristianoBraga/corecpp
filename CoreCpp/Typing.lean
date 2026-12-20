import CoreCpp.Syntax
import CoreCpp.Pretty
import CoreCpp.Templates
import CoreCpp.Std

/-!
# Static semantics of Core C++

The judgment Γ ⊢ e : τ for expressions, Γ ⊢ₗ e : τ for the expressions that
denote a location, and Γ ⊢ c ⊣ Γ' for commands, where Γ' is Γ extended by the
declarations of c, so that a declaration reaches the following commands of a
sequence and a block discards the extension. Functions are checked against
their declared return type. The class table of the program is a parameter of
every judgment. Each rule is in the comment of the case that implements it.

Object types, classes, `std::vector` and `std::function`, have no values. No
variable, by value parameter, result or field has an object type, and a
reference parameter or a local reference may have one. An expression of object type, such as `*p`,
never stands where a value is expected. It occurs as the left operand of
`.`, as the operand of `[]` or of an operator member, as the callee of
`(*f)(ē)`, as the argument of a reference parameter and as the initialiser
of a local reference.

A lambda expression has no type of its own. It is checked against the
function type expected where it occurs, the argument of
`new std::function<F>(λ)`, by the judgment Γ ⊢ e ◁ τ, "e is acceptable at
type τ", which for every other expression is Γ ⊢ e : τ' with Compat(τ', τ). A
`std::function<F>` is an object, created with `new`, reached by pointer and
called as `(*f)(ē)`. Inside a lambda body the captured variables are read
only, recorded by the `const` mark of their bindings in Γ.

Classes have sections, fields, methods, a constructor and a destructor, and
single inheritance. Inside a method the binding `this ↦ C*` of Γ tells the
current class, so a private member is reachable exactly when `this` has the
declaring class, and an unqualified field or method name denotes the member
of `this`. A pointer to a derived class is accepted where a pointer to its
base is expected, subsumption, the only conversion between class types. A
derived class redefines a method only when the base declares it `virtual`,
and then marks it `override`, so the method reached from the static type and
the one reached from the dynamic type coincide for every non virtual method.

Functions and methods are overloaded by the type of the arguments. A name
denotes an overload set, and a call selects the candidate that accepts the
arguments, the exact one when several accept. Two overloads of one name
differ in arity or in a parameter of a type other than `std::function`. An infix operator on an operand of
class type, and the indexing of an object, are the calls of the members
`operator⊕` and `operator[]`, which the type checker rewrites. A member may
return `τ&`, and then a call to it denotes a location, which is what makes
`v[i] = x` work on a class of Core C++.

Class templates are expanded before checking, by `Templates.instantiate`. A
template is never checked, only its instantiations are.

A use of the library, `new std::vector<τ>(n)`, `v[i]`, `delete v` and
`assert(e)`, is judged by the module its header declares, `CoreCpp.Std`,
whose static functions give the signatures of the uses, the premises of the
rules T-NewLib, T-IndexLib, T-LocIndexLib, T-DeleteLib and T-CallLib.

After checking, `annotate` fills in the static type of every method call,
the signature of the overload every call selects and the `delete`s, the data
the evaluator needs for dispatch and for the destructor check, since ρ and σ
carry no types.

Not checked here, and left to the evaluator as `missingReturn`, is that every
path of a non-void function ends in a return.
-/

namespace CoreCpp

/-- A binding of Γ. `const` marks a variable captured by copy in a lambda body,
which the body may read and not write. -/
structure TBind where
  /-- The type of the identifier. -/
  ty    : Ty
  /-- Whether the binding is read only, a copy captured by a lambda. -/
  const : Bool := false
  deriving Repr, BEq, Inhabited

/-- Typing context Γ, a finite map from identifiers to types. -/
abbrev TEnv := List (String × TBind)

/-- Γ(x), the type of the most recent binding of x. -/
def TEnv.lookup (Γ : TEnv) (x : String) : Option Ty :=
  (Γ.find? (·.1 == x)).map (·.2.ty)

/-- Whether the most recent binding of x is read only, a copy captured by a
lambda. -/
def TEnv.isConst (Γ : TEnv) (x : String) : Bool :=
  ((Γ.find? (·.1 == x)).map (·.2.const)).getD false

/-- Γ[x ↦ τ] -/
def TEnv.bind (Γ : TEnv) (x : String) (t : Ty) : TEnv := (x, ⟨t, false⟩) :: Γ

/-- Γ with every binding marked read only, the context of a lambda body. -/
def TEnv.captured (Γ : TEnv) : TEnv := Γ.map fun (x, b) => (x, { b with const := true })

/-- The current class, the class of `this` when Γ binds it, inside a method,
a constructor or a destructor. -/
def TEnv.self (Γ : TEnv) : Option String :=
  match Γ.lookup "this" with
  | some (.ptr (.cls c)) => some c
  | _ => none

/-- The type errors, one per way a static judgment fails. The type checker
stops at the first one. -/
inductive TypeError where
  /-- A variable that Γ does not bind. -/
  | undeclaredVariable (x : String)
  /-- A function the program does not declare. -/
  | undeclaredFunction (f : String)
  /-- Two functions with the same name and signature. -/
  | duplicateFunction (f : String)
  /-- Two classes or templates with the same name. -/
  | duplicateClass (c : String)
  /-- A type that names an undeclared class. -/
  | unknownClass (c : String)
  /-- A field that the class and its bases do not declare. -/
  | unknownField (c f : String)
  /-- A call with a number of arguments other than the expected one. -/
  | arity (f : String) (expected got : Nat)
  /-- A type other than the one the context expects. -/
  | mismatch (context : String) (expected got : Ty)
  /-- An expression that does not denote a location where one is required. -/
  | notLvalue (e : Expr)
  /-- An expression of type `void` used as a value. -/
  | voidValue (e : Expr)
  /-- An expression of object type used as a value. -/
  | objectValue (e : Expr) (t : Ty)
  /-- A variable, parameter, result or field of object type or of type
  `nullptr_t`. -/
  | objectByValue (context : String) (t : Ty)
  /-- A function type where only a storable type is admitted. -/
  | functionStored (context : String) (t : Ty)
  /-- A pointer operation on an expression that is not a pointer. -/
  | notPointer (e : Expr) (t : Ty)
  /-- A member access on an expression that is not an object. -/
  | notObject (e : Expr) (t : Ty)
  /-- An index on an expression that is not indexable. -/
  | notVector (e : Expr) (t : Ty)
  /-- A call of a value that is not a `std::function`. -/
  | notFunction (e : Expr) (t : Ty)
  /-- A lambda outside the argument, initialiser and `return` positions. -/
  | lambdaPosition (e : Expr)
  /-- A lambda checked at a type that is not its `std::function` type. -/
  | lambdaMismatch (expected : Ty)
  /-- A write to a copy captured by a lambda. -/
  | constCapture (x : String)
  /-- An argument of a reference parameter that does not denote a location. -/
  | refArgument (f x : String) (e : Expr)
  /-- An operator applied to an operand of the wrong type. -/
  | badOperand (op : String) (t : Ty)
  /-- A `return` outside a function. -/
  | returnOutside
  /-- A program without `int main()`. -/
  | missingMain
  /-- A method that the class and its bases do not declare. -/
  | unknownMethod (c m : String)
  /-- A name after `.` or `->` with an argument list is a method call, so a
  field of function type is not called in place. -/
  | calledField (c m : String)
  /-- A private member reached from outside the class that declares it. -/
  | privateMember (c m : String)
  /-- A `new` whose arguments no constructor of the class accepts. -/
  | noConstructor (c : String)
  /-- A base whose constructor takes parameters, without an initialiser list. -/
  | baseConstructorParams (c b : String)
  /-- A redefinition of a method that is not virtual in the base. -/
  | redefinesNonVirtual (c m : String)
  /-- A method that redefines a virtual one without `override`, or the
  converse. -/
  | overrideWithoutVirtual (c m : String)
  /-- An override with a signature other than the one it redefines. -/
  | signatureMismatch (c m : String)
  /-- A base class that the program does not declare. -/
  | unknownBase (c b : String)
  /-- A chain of bases that returns to the class. -/
  | cyclicInheritance (c : String)
  /-- Two members of a class with the same name and signature. -/
  | duplicateMember (c m : String)
  /-- A function, a member or a lambda that declares a parameter name twice. -/
  | duplicateParameter (who x : String)
  /-- A field that repeats a field of a base. -/
  | fieldRedeclared (c f : String)
  /-- A field of type `void`, which has no values. -/
  | voidField (c f : String)
  /-- A `this` outside a member body. -/
  | thisOutside
  /-- A `delete` of an expression that is not a pointer to an object. -/
  | notDeletable (e : Expr) (t : Ty)
  /-- A call that no overload of the name accepts. -/
  | noOverload (f : String)
  /-- A call that two or more overloads accept, without exactly one exact
  candidate. -/
  | ambiguousCall (f : String)
  /-- Two overloads that no parameter of a type other than `std::function`
  tells apart. -/
  | indistinguishable (f : String)
  /-- A `return` of a member returning `τ&` whose expression denotes no
  location. -/
  | refReturnNotLvalue (m : String) (e : Expr)
  /-- An operator member with a number of parameters other than one. -/
  | operatorArity (c m : String)
  /-- An error of template instantiation. -/
  | instantiation (msg : String)
  /-- An error that a static rule of `CoreCpp.Std` gives. -/
  | library (msg : String)
  /-- A use of the library whose header is missing. -/
  | undeclaredLibrary (name : String)
  /-- A derivation deeper than the fuel. -/
  | outOfFuel
  deriving Repr

def TypeError.toString : TypeError → String
  | .undeclaredVariable x => s!"undeclared variable {x}"
  | .undeclaredFunction f => s!"undeclared function {f}"
  | .duplicateFunction f  => s!"function {f} declared twice"
  | .duplicateClass c     => s!"class {c} declared twice"
  | .unknownClass c       => s!"unknown class {c}"
  | .unknownField c f     => s!"class {c} has no field {f}"
  | .arity f e g          => s!"call to {f} with {g} arguments, expected {e}"
  | .mismatch c e g       => s!"{c}: expected {e}, got {g}"
  | .notLvalue e          => s!"expression does not denote a location: {e}"
  | .voidValue e          => s!"void expression used as a value: {e}"
  | .voidField c f        => s!"field {f} of {c} has type void, which has no values"
  | .objectValue e t      => s!"object of type {t} used as a value: {e}"
  | .objectByValue c t    => s!"{c} has the object type {t}, objects live behind pointers"
  | .functionStored c t   => s!"{c} has the function type {t}, which is the template argument of std::function only"
  | .notPointer e t       => s!"{e} has type {t}, not a pointer"
  | .notObject e t        => s!"{e} has type {t}, not a class"
  | .notVector e t        => s!"{e} has type {t}, not a vector"
  | .notFunction e t      => s!"{e} has type {t}, not a std::function"
  | .lambdaPosition e     => s!"a lambda occurs only as the argument of new std::function<F>(λ): {e}"
  | .lambdaMismatch t     => s!"a lambda is acceptable only at its function type, expected {t}"
  | .constCapture x       => s!"{x} is captured by copy and read only inside the lambda"
  | .refArgument f x e    => s!"argument for the reference parameter {x} of {f} does not denote a location: {e}"
  | .badOperand op t      => s!"operator {op} applied to {t}"
  | .returnOutside        => "return outside a function"
  | .missingMain          => "no function int main()"
  | .unknownMethod c m    => s!"class {c} has no method {m}"
  | .calledField c m      =>
    s!"{m} is a field of {c} and not a method, so it is not called in place, call it through its pointer"
  | .privateMember c m    => s!"{m} is a private member of {c}"
  | .noConstructor c      => s!"class {c} has no constructor for these arguments"
  | .baseConstructorParams c b => s!"the base {b} of {c} has a constructor with parameters, and there is no initialiser list"
  | .redefinesNonVirtual c m => s!"{c} redefines the method {m}, which is not virtual in the base"
  | .overrideWithoutVirtual c m => s!"{c} marks {m} override, but no base declares a virtual {m}"
  | .signatureMismatch c m => s!"the method {m} of {c} has a signature different from the one it overrides"
  | .unknownBase c b      => s!"class {c} derives from the unknown class {b}"
  | .cyclicInheritance c  => s!"the inheritance chain of {c} is cyclic"
  | .duplicateMember c m  => s!"class {c} declares {m} twice"
  | .duplicateParameter w x => s!"{w} declares the parameter {x} twice"
  | .fieldRedeclared c f  => s!"class {c} redeclares the field {f} of a base"
  | .thisOutside          => "this outside a class"
  | .notDeletable e t     => s!"delete of {e} of type {t}, not a pointer to an object"
  | .noOverload f         => s!"no overload of {f} accepts these arguments"
  | .ambiguousCall f      => s!"the call of {f} is ambiguous, more than one overload accepts these arguments"
  | .indistinguishable f  => s!"two declarations of {f} are not distinguished by a parameter of a type other than std::function"
  | .refReturnNotLvalue m e => s!"{m} returns a reference, and {e} does not denote a location"
  | .operatorArity c m    => s!"the operator {m} of {c} does not have the arity of the operator"
  | .instantiation msg    => msg
  | .library msg          => msg
  | .undeclaredLibrary n  => s!"{n} is not declared, its header is missing"
  | .outOfFuel            => "the derivation is deeper than the fuel of the type checker"

instance : ToString TypeError := ⟨TypeError.toString⟩

/-- The result of a static judgment, a value or a type error. -/
abbrev T (α : Type) := Except TypeError α

namespace Typing

/-- Requires a type that has values, neither void nor an object type. -/
def value (e : Expr) (t : Ty) : T Ty :=
  if t == .void then .error (.voidValue e)
  else if Std.isObject t then .error (.objectValue e t)
  else .ok t

/-- The relation Compat(τ, τ') holds when a value of type τ is accepted where
τ' is expected. Equal types, nullptr and a pointer type in either order, or, by subsumption, a
pointer to a derived class where a pointer to its base is expected. These are
the only implicit conversions.

```
──────────── (C-Refl)    ───────────────────── (C-Null)    ───────────────────── (C-NullR)
Compat(τ, τ)              Compat(nullptr_t, τ*)             Compat(τ*, nullptr_t)

D ⊑ B
────────────── (C-Sub)      D derives from B, or D = B
Compat(D*, B*)
```

```
Γ ⊢ e : D*    D derives from B
────────────────────────────── (T-Sub)      subsumption where a value is
Γ ⊢ e : B*                                  used, wherever Compat is required
```
-/
def compat (p : Program) : Ty → Ty → Bool
  | .nullT, .ptr _ => true
  | .ptr _, .nullT => true
  | .ptr (.cls d), .ptr (.cls b) => d == b || p.subclass d b
  | t₁, t₂ => t₁ == t₂

/-- τ′ ⊑ τ, a location of type τ′ binds a reference of type τ. Equal types, or
a class and one of its bases, as C++ binds a reference to a base to an object
of a derived class (N4659 §11.6.3 ¶5). -/
def refCompat (p : Program) : Ty → Ty → Bool
  | .cls d, .cls b => p.subclass d b
  | t', t => t' == t

/-- The type of a conditional whose branches denote locations of types τ₂ and
τ₃. Equal types give that type, and a class and one of its bases give the
base, as C++ binds the derived object as an lvalue of its base
(N4659 §8.16 ¶4). -/
def locJoin (p : Program) : Ty → Ty → Option Ty
  | .cls d, .cls b =>
    if d == b || p.subclass d b then some (.cls b)
    else if p.subclass b d then some (.cls d) else none
  | t₂, t₃ => if t₂ == t₃ then some t₂ else none

/--Two overloads of one name are declared together only when they differ in
arity or in a parameter of a type other than `std::function`, the check 5 of
the design. The restriction keeps a lambda argument from deciding a call,
which would ask for the type of the lambda before the candidate is known.

```
arities differ, or ∃ i. pᵢ ≠ qᵢ and neither pᵢ nor qᵢ is std::function
──────────────────────────────────────────────────────────────────── (Distinguishable)
the two declarations are overloads
```
-/
def distinguishable (ps qs : List Param) : Bool :=
  ps.length != qs.length ||
    (ps.zip qs).any fun (a, b) => a.ty != b.ty && !a.ty.isFunction && !b.ty.isFunction

/-- The relation Compat(τ₁, τ₂) in either direction, for comparison and for the branches of `?:`. -/
def related (p : Program) (t₁ t₂ : Ty) : Bool := compat p t₁ t₂ || compat p t₂ t₁

/-- Requires that a variable, parameter or result type has values. A `τ&`
parameter and a local reference bind the location of their argument, so an
object type is admissible there and nowhere else, which is how a member takes
an object without copying it. -/
def storable (context : String) (t : Ty) : T Unit :=
  if Std.isObject t || t == .nullT then .error (.objectByValue context t)
  else if t.isFn then .error (.functionStored context t)
  else .ok ()

/-- Requires a type a binding may have, an object type included when the
binding is a reference. -/
def bindable (context : String) (byRef : Bool) (t : Ty) : T Unit :=
  if byRef && Std.isObject t then .ok () else storable context t

/-- Requires that the parameters have distinct names, as C++ does
(redefinition of a parameter). -/
def distinctParams (who : String) (ps : List Param) : T Unit :=
  let names := ps.map (·.name)
  match names.find? fun x => (names.filter (· == x)).length > 1 with
  | some x => .error (.duplicateParameter who x)
  | none => .ok ()

/-- The static functions of the module of a name of the library, which a
header must declare. -/
def staticsOf (p : Program) (n : String) : T Std.StaticFns := do
  unless p.libDecls.any (·.1 == n) do throw (.undeclaredLibrary n)
  let some S := Std.staticFnsOf n | throw (.library s!"{n} has no semantics in Core C++")
  return S

/-- The fuel of the type checker, a bound on the depth of a derivation that no
program reaches. -/
def typingFuel : Nat := 1000000

/-- A type mentioned in a declaration names only declared classes and declared
templates of the library, an instance of the library is well formed by its
module, Γ ⊢_L L⟨τ̄⟩ ok, and a function type has a storable or void result and
storable parameters. -/
def wellFormed (fuel : Nat) (p : Program) (t : Ty) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match t with
  | .cls c => if (p.lookupClass c).isSome then .ok () else .error (.unknownClass c)
  | .ptr t => wellFormed fuel p t
  | .lib n ts => do
    let S ← staticsOf p n
    let some k := p.libDecls.lookup n | throw (.undeclaredLibrary n)
    if ts.length != k then throw (.library s!"{n} has {k} template arguments, not {ts.length}")
    (S.wf ts).mapError TypeError.library
    for t in ts do wellFormed fuel p t
  | .fn r ps => do
    if r != .void then storable "result of a function type" r
    wellFormed fuel p r
    for t in ps do
      storable "parameter of a function type" t
      wellFormed fuel p t
  | _ => .ok ()

mutual

/-- Γ ⊢ e : τ, the type of an expression, one or more rules per constructor
of `Expr`. A lambda has no type of its own, and `accept` checks it at the
type its position expects. -/
def expr (fuel : Nat) (p : Program) (Γ : TEnv) (e : Expr) : T Ty :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match e with
    /-  ─────────────── (T-Lit)      ─────────────── (T-BoolLit)      ───────────────────── (T-Null)
        Γ ⊢ n : int                  Γ ⊢ b : bool                     Γ ⊢ nullptr : nullptr_t   -/
    | .intLit _  => .ok .int
    | .boolLit _ => .ok .bool
    | .nullptr   => .ok .nullT
    /-  Γ(x) = τ                     x ∉ Γ    Γ(this) = C*    Γ ⊢ this->x : τ
        ─────────── (T-Var)          ─────────────────────────────────────── (T-VarField)
        Γ ⊢ x : τ                    Γ ⊢ x : τ                                   -/
    | .var x =>
      match Γ.lookup x with
      | some t => .ok t
      | none   =>
        match Γ.self with
        | some c => if (p.findField c x).isSome then fieldType fuel p Γ c x else .error (.undeclaredVariable x)
        | none => .error (.undeclaredVariable x)
    /-  Γ(this) = C*
        ──────────────── (T-This)      only inside a method, a constructor or a destructor
        Γ ⊢ this : C*                                                                -/
    | .this =>
      match Γ.lookup "this" with
      | some t => .ok t
      | none => .error .thisOutside
    /-  Γ ⊢ e : bool                 Γ ⊢ e : int
        ────────────── (T-Not)       ────────────── (T-Neg)                           -/
    | .unop .not e => do
      let t ← expr fuel p Γ e
      if t == .bool then .ok .bool else .error (.badOperand "!" t)
    | .unop .neg e => do
      let t ← expr fuel p Γ e
      if t == .int then .ok .int else .error (.badOperand "-" t)
    /-  Γ ⊢ e₁ : bool    Γ ⊢ e₂ : bool
        ──────────────────────────────── (T-Logic, ⊙ ∈ {&&, ||})
        Γ ⊢ e₁ ⊙ e₂ : bool                                                           -/
    | .binop op e₁ e₂ => do
      let t₁ ← expr fuel p Γ e₁
      /-  Γ ⊢ e₁ : C    C has operator⊕ visible from Γ    Γ ⊢ e₁.operator⊕(e₂) : τ
          ──────────────────────────────────────────────────────────────────── (T-OpBin)
          Γ ⊢ e₁ ⊕ e₂ : τ

          The left operand decides, so no operator on int or bool changes
          meaning, and && and || are not overloaded.                           -/
      if op != .and && op != .or then
        if let .cls _ := t₁ then
          return ← methodCall fuel p Γ e₁ false s!"operator{op.toString}" [e₂]
      let t₂ ← expr fuel p Γ e₂
      match op with
      | .and | .or =>
        if t₁ == .bool && t₂ == .bool then .ok .bool
        else .error (.badOperand op.toString (if t₁ != .bool then t₁ else t₂))
      /-  Γ ⊢ e₁ : int    Γ ⊢ e₂ : int
          ──────────────────────────── (T-Arith, ⊕ ∈ {+, -, *, /, %})
          Γ ⊢ e₁ ⊕ e₂ : int                                                          -/
      | .add | .sub | .mul | .div | .mod =>
        if t₁ == .int && t₂ == .int then .ok .int
        else .error (.badOperand op.toString (if t₁ != .int then t₁ else t₂))
      /-  Γ ⊢ e₁ : τ₁    Γ ⊢ e₂ : τ₂    Compat(τ₁, τ₂) or Compat(τ₂, τ₁)    τ₁, τ₂ ∈ {int, bool, τ*, nullptr_t}
          ──────────────────────────────────────────────────────────────────── (T-Eq, ⋈ ∈ {==, !=})
          Γ ⊢ e₁ ⋈ e₂ : bool                                                         -/
      | .eq | .ne =>
        if related p t₁ t₂ && t₁ != .void && !Std.isObject t₁ && !(t₁ matches .lib .. | .fn ..) then .ok .bool
        else .error (.mismatch s!"operands of {op.toString}" t₁ t₂)
      /-  Γ ⊢ e₁ : int    Γ ⊢ e₂ : int
          ──────────────────────────── (T-Rel, ⋈ ∈ {<, <=, >, >=})
          Γ ⊢ e₁ ⋈ e₂ : bool                                                         -/
      | .lt | .le | .gt | .ge =>
        if t₁ == .int && t₂ == .int then .ok .bool
        else .error (.badOperand op.toString (if t₁ != .int then t₁ else t₂))
    /-  Γ ⊢ e₁ : bool    Γ ⊢ e₂ : τ₂    Γ ⊢ e₃ : τ₃    HasValues(τ₂)    HasValues(τ₃)    τ = join(τ₂, τ₃)
        ──────────────────────────────────────────────────────────────────────── (T-Cond)
        Γ ⊢ e₁ ? e₂ : e₃ : τ

        The join is τ₂ when the types are equal or τ₂ is a pointer and τ₃ is
        nullptr_t, τ₃ when Compat(τ₂, τ₃), and τ₂ when Compat(τ₃, τ₂), as `Ty.join` states.

        Γ ⊢ₗ e₁ ? e₂ : e₃ : τ    IsObject(τ)
        ─────────────────────────────────────── (T-CondObj)      two objects of one type
        Γ ⊢ e₁ ? e₂ : e₃ : τ                                      denote a location, no copy -/
    | e@(.cond e₁ e₂ e₃) => do
      let t₁ ← expr fuel p Γ e₁
      if t₁ != .bool then throw (.mismatch "condition" .bool t₁)
      let t₂ ← expr fuel p Γ e₂
      let t₃ ← expr fuel p Γ e₃
      if Std.isObject t₂ || Std.isObject t₃ then return ← lval fuel p Γ e
      let t₂ ← value e₂ t₂
      let t₃ ← value e₃ t₃
      if t₂ == t₃ then .ok t₂
      else if t₃ == .nullT && t₂ matches .ptr _ then .ok t₂
      else if compat p t₂ t₃ then .ok t₃
      else if compat p t₃ t₂ then .ok t₂
      else .error (.mismatch "branches of ?:" t₂ t₃)
    /-  Γ(f) = std::function<τ(τ₁, …, τₖ)>    Γ ⊢ eᵢ ◁ τᵢ for each i
        ─────────────────────────────────────────────────────────── (T-CallFn)     a reference f to a
        Γ ⊢ f(e₁, …, eₖ) : τ                                                        std::function hides the
                                                                                   function named f
        f ∉ Γ    f no method of Γ(this)    f ↦ (τ f (τ₁ x₁, …, τₖ xₖ) { c }), the overload T-Overload selects
        Γ ⊢ eᵢ ◁ τᵢ for each parameter by value    Γ ⊢ₗ eⱼ : τⱼ for each parameter τⱼ& xⱼ
        ────────────────────────────────────────────────────────────────────────────── (T-Call)
        Γ ⊢ f(e₁, …, eₖ) : τ                                                         -/
    | .call f es _ => do
      match Γ.lookup f with
      | some t => callValue fuel p Γ (.var f) t es
      | none =>
        /-  f ∉ Γ    Γ(this) = C*    C has a method f    Γ ⊢ this->f(e₁, …, eₖ) : τ
            ──────────────────────────────────────────────────────────────── (T-CallThis)
            Γ ⊢ f(e₁, …, eₖ) : τ

            Inside a member body a method of the class, or of a base, hides a
            function of the program and a function of a header of one name,
            as unqualified lookup searches the class before the namespace
            (N4659 §6.4.1 ¶8, p. 52) and a class member found leaves no set
            for argument dependent lookup (N4659 §6.4.2 ¶3, p. 55).          -/
        let member := match Γ.self with
          | some c => !(p.findMethods c f).isEmpty
          | none => false
        if member then methodCall fuel p Γ .this true f es
        else if (p.funsNamed f).isEmpty && p.libDecls.any (·.1 == f) then
          /-  f no method of Γ(this), declared by a header    Γ ⊢_f f : τ₁ × … × τₖ → τ    Γ ⊢ eᵢ ◁ τᵢ
              ──────────────────────────────────────────────────────── (T-CallLib)
              Γ ⊢ f(e₁, …, eₖ) : τ                                                          -/
          let S ← staticsOf p f
          let some (ps, r) := S.call | throw (.library s!"{f} is not a function of the library")
          acceptArgs fuel p Γ f ps es
          return r
        else return (← resolveFun fuel p Γ f es).ret
    /-  Γ ⊢ e : std::function<τ(τ₁, …, τₖ)>    Γ ⊢ eᵢ ◁ τᵢ for each i
        ─────────────────────────────────────────────────────────── (T-CallFn)
        Γ ⊢ e(e₁, …, eₖ) : τ                                                         -/
    | .callFn fe es => do
      let t ← expr fuel p Γ fe
      callValue fuel p Γ fe t es
    /-  A lambda has no type of its own. It is acceptable only at its function
        type, as the argument of new std::function<F>(λ), see `lambdaAt` for
        Γ ⊢ [=](…) -> τ { c } ◁ τ(τ₁, …, τₖ).                                         -/
    | e@(.lambda ..) => .error (.lambdaPosition e)
    /-  Γ ⊢ₗ e : τ
        ────────────── (T-LocOf)      internal, the annotation of the return of a
        Γ ⊢ &e : τ                    member that returns a reference              -/
    /-  p(C) = cd    cd.ctor = C(p₁ x₁, …, pₖ xₖ) { c }    arguments as in T-Call
        ──────────────────────────────────────────────────────────────── (T-New)
        Γ ⊢ new C(e₁, …, eₖ) : C*

        p(C) = cd    cd.ctor = ⊥
        ───────────────────────── (T-New)      without a constructor, no arguments
        Γ ⊢ new C() : C*                                                              -/
    | .newObj c es => do
      let some cd := p.lookupClass c | throw (.unknownClass c)
      match cd.ctor with
      | none => if es.isEmpty then pure () else throw (.noConstructor c)
      | some k =>
        if k.params.length != es.length then throw (.noConstructor c)
        checkArgs fuel p Γ c k.params es
      return .ptr (.cls c)
    /-  Γ ⊢ e : C    C has τ m(p₁ x₁, …, pₖ xₖ), visible from Γ    arguments as in T-Call
        ────────────────────────────────────────────────────────────────────────── (T-Method)
        Γ ⊢ e.m(e₁, …, eₖ) : τ

        Γ ⊢ e : C*    C has τ m(…), visible from Γ    arguments as in T-Call
        ──────────────────────────────────────────────────────────────── (T-MethodArrow)
        Γ ⊢ e->m(e₁, …, eₖ) : τ

        A private method is visible only when Γ(this) is the class that
        declares it. The method is the nearest one in the chain of C.              -/
    | .methodCall recv arrow m es _ _ => methodCall fuel p Γ recv arrow m es
    /-  Γ ⊢ L⟨τ̄⟩ ok    Γ ⊢_L new : τ₁ × … × τₖ → τ    Γ ⊢ eᵢ ◁ τᵢ
        ─────────────────────────────────────────────────────── (T-NewLib)
        Γ ⊢ new L⟨τ̄⟩(e₁, …, eₖ) : τ

        The signature of new is a premise of the module, TV-New for a vector,
        TF-New and TF-Empty for a std::function, whose argument is a lambda
        at its function type, or nothing for the function with no target.       -/
    | .newLib t es => do
      let .lib n ts := t | throw (.library s!"{t} is not a type of the library")
      wellFormed fuel p t
      let S ← staticsOf p n
      if (S.new ts).isEmpty then throw (.library s!"{t} is not created with new")
      let some (ps, r) := (S.new ts).find? (·.1.length == es.length)
        | throw (.arity s!"new {t}" (S.new ts).head!.1.length es.length)
      acceptArgs fuel p Γ s!"new {t}" ps es
      return r
    /-  Γ ⊢ e : C    field_Γ(C, f) = τ
        ──────────────────────────────────── (T-Field)
        Γ ⊢ e.f : τ                                                                  -/
    | .field e f => do
      let t ← expr fuel p Γ e
      let .cls c := t | throw (.notObject e t)
      fieldType fuel p Γ c f
    /-  Γ ⊢ e : C*    field_Γ(C, f) = τ
        ────────────────────────────────────── (T-Arrow)      e->f abbreviates (*e).f
        Γ ⊢ e->f : τ                                                                 -/
    | .arrow e f => do
      let t ← expr fuel p Γ e
      let .ptr (.cls c) := t | throw (.notPointer e t)
      fieldType fuel p Γ c f
    /-  Γ ⊢ e : τ*
        ──────────── (T-Deref)
        Γ ⊢ *e : τ                                                                   -/
    | .deref e => do
      let t ← expr fuel p Γ e
      let .ptr t' := t | throw (.notPointer e t)
      return t'
    /-  Γ ⊢ e : L⟨τ̄⟩    Γ ⊢_L operator[] : τ₁ → τ    Γ ⊢ i ◁ τ₁
        ─────────────────────────────────────────────────── (T-IndexLib)
        Γ ⊢ e[i] : τ                                                                 -/
    /-  Γ ⊢ e : C    C has operator[] visible from Γ    Γ ⊢ e.operator[](i) : τ
        ──────────────────────────────────────────────────────────────────── (T-OpIndex)
        Γ ⊢ e[i] : τ                                                                 -/
    | .index e i => do
      let t ← expr fuel p Γ e
      match t with
      | .lib n ts =>
        let S ← staticsOf p n
        let some (τ₁, τ) := S.index ts | throw (.notVector e t)
        accept fuel p Γ s!"index of {e}" i τ₁
        return τ
      | .cls _ => methodCall fuel p Γ e false "operator[]" [i]
      | _ => throw (.notVector e t)

  /--The call of a value of type t with the arguments es, shared by `T-CallFn`
  on a reference and on any other expression. The value is a `std::function`
  object, `*f` for a pointer f, whose template argument is the function type.

  ```
  Γ ⊢ e : std::function<τ(τ₁, …, τₖ)>    Γ ⊢ eᵢ ◁ τᵢ
  ───────────────────────────────────────────────── (T-CallFn)
  Γ ⊢ e(e₁, …, eₖ) : τ
  ```
  -/
def callValue (fuel : Nat) (p : Program) (Γ : TEnv) (fe : Expr) (t : Ty) (es : List Expr) : T Ty :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let .lib "std::function" [.fn r ps] := t | throw (.notFunction fe t)
    acceptArgs fuel p Γ fe.toString ps es
    return r

  /-- The arguments of a use of the library against the parameter types of its
  signature, each by Γ ⊢ eᵢ ◁ τᵢ. -/
def acceptArgs (fuel : Nat) (p : Program) (Γ : TEnv) (context : String) (ps : List Ty) (es : List Expr) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    if ps.length != es.length then throw (.arity context ps.length es.length)
    for (τ, e) in ps.zip es do
      accept fuel p Γ s!"argument of {context}" e τ

  /--Γ ⊢ e ◁ τ, e is acceptable at type τ. For a lambda, `lambdaAt`. For any
  other expression, Γ ⊢ e : τ' with Compat(τ', τ) and τ' with values.

  ```
  Γ ⊢ e : τ'    Compat(τ', τ)    τ' has values
  ───────────────────────────────────── (Accept)
  Γ ⊢ e ◁ τ
  ```
  -/
def accept (fuel : Nat) (p : Program) (Γ : TEnv) (context : String) (e : Expr) (τ : Ty) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    match e with
    | .lambda ps r b => lambdaAt fuel p Γ ps r b τ
    | _ =>
      let t ← value e (← expr fuel p Γ e)
      if !compat p t τ then throw (.mismatch context τ t)

  /--Γ ⊢ [=](τ₁ x₁, …, τₖ xₖ) -> τ { c } ◁ τ(τ₁, …, τₖ), a lambda where its
  function type is expected, the argument of `new std::function<F>(λ)`.

  ```
  Γ' = Γ marked read only, [x₁ ↦ τ₁, …, xₖ ↦ τₖ]    Γ' ⊢ c ⊣ Γ''
  τ, τᵢ storable, well formed    x₁, …, xₖ distinct
  ──────────────────────────────────────────────────────────── (T-Lambda)
  Γ ⊢ [=](τ₁ x₁, …, τₖ xₖ) -> τ { c } ◁ τ(τ₁, …, τₖ)
  ```

  The body is checked under Γ with every variable of the enclosing scope
  marked read only, the copies of `[=]`, and with the parameters of the lambda
  as ordinary variables.
  -/
def lambdaAt (fuel : Nat) (p : Program) (Γ : TEnv) (ps : List Param) (r : Ty) (b : List Cmd) (τ : Ty) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let .fn r' ps' := τ | throw (.lambdaMismatch τ)
    unless r == r' && ps.map (·.ty) == ps' do throw (TypeError.lambdaMismatch τ)
    distinctParams "the lambda" ps
    if r != .void then storable "result of the lambda" r
    wellFormed fuel p r
    for q in ps do
      storable s!"parameter {q.name} of the lambda" q.ty
      wellFormed fuel p q.ty
    let Γ' := ps.reverse.foldl (fun Γ q => Γ.bind q.name q.ty) Γ.captured
    let _ ← cmds fuel p r Γ' b

  /-- The arguments of a call against the parameters, by value with ◁ and by
  reference with ⊢ₗ, shared by T-Call, T-New and T-Method. -/
def checkArgs (fuel : Nat) (p : Program) (Γ : TEnv) (f : String) (ps : List Param) (es : List Expr) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    for (q, e) in ps.zip es do
      if q.byRef then
        let t ← match lval fuel p Γ e with
          | .ok t => pure t
          | .error _ => throw (.refArgument f q.name e)
        if t != q.ty then throw (.mismatch s!"argument {q.name} of {f}" q.ty t)
      else
        accept fuel p Γ s!"argument {q.name} of {f}" e q.ty

  /--The candidate of an overload set that a call selects, by its index. The
  candidates that accept the arguments are collected, and the choice is the
  exact one when several accept.

  ```
  A = the candidates of cand(f, k) that accept e₁, …, eₖ
  A has one element whose parameters are exactly the types of the arguments, or A is a singleton
  ─────────────────────────────────────────────────────────────────────────────── (T-Overload)
  the call of f selects that candidate
  ```

  With A empty the error is the one of the single candidate of that arity,
  when there is one, and `no overload` otherwise. With two or more in A and
  no exact one the call is ambiguous. Core C++ does not rank conversion
  sequences, so the rule fits in one line on the board.
  -/
def pickOverload (fuel : Nat) (p : Program) (Γ : TEnv) (who : String)
    (cands : List (List Param)) (es : List Expr) : T Nat :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let idx := (List.range cands.length).filter fun i => (cands[i]!).length == es.length
    if idx.isEmpty then
      let some ps := cands.head? | throw (.undeclaredFunction who)
      throw (.arity who ps.length es.length)
    let fits := idx.filter fun i => (checkArgs fuel p Γ who (cands[i]!) es).toOption.isSome
    match fits with
    | [i] => return i
    | [] =>
      match idx with
      | [i] => do checkArgs fuel p Γ who (cands[i]!) es; return i
      | _ => throw (.noOverload who)
    | _ =>
      let exact := fits.filter fun i =>
        ((cands[i]!).zip es).all fun (q, e) => (expr fuel p Γ e).toOption == some q.ty
      match exact with
      | [i] => return i
      | _ => throw (.ambiguousCall who)

  /-- The function a call selects out of the overload set of its name. -/
def resolveFun (fuel : Nat) (p : Program) (Γ : TEnv) (f : String) (es : List Expr) : T Fun :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let cands := p.funsNamed f
    if cands.isEmpty then throw (.undeclaredFunction f)
    let i ← pickOverload fuel p Γ f (cands.map (·.params)) es
    return cands[i]!

  /-- The method a call selects, with the class that declares it, the rules
  T-Method and T-MethodArrow with the overload set of the name. -/
def resolveMethod (fuel : Nat) (p : Program) (Γ : TEnv) (recv : Expr) (arrow : Bool) (m : String)
    (es : List Expr) : T (Method × String) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let t ← expr fuel p Γ recv
    let c ← if arrow then
        match t with
        | .ptr (.cls c) => pure c
        | _ => throw (.notPointer recv t)
      else
        match t with
        | .cls c => pure c
        | _ => throw (.notObject recv t)
    let cands := p.findMethods c m
    if cands.isEmpty then
      -- A name after `.` or `->` followed by an argument list is a method call,
      -- by the grammar, so a field of function type is not callable in place.
      if (p.findField c m).isSome then throw (.calledField c m)
      else throw (.unknownMethod c m)
    let i ← pickOverload fuel p Γ m (cands.map (·.1.params)) es
    let (md, k) := cands[i]!
    if md.vis == .priv && Γ.self != some k then throw (.privateMember k m)
    return (md, k)

  /-- The rules T-Method and T-MethodArrow, see `expr`. -/
def methodCall (fuel : Nat) (p : Program) (Γ : TEnv) (recv : Expr) (arrow : Bool) (m : String) (es : List Expr) : T Ty :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    return (← resolveMethod fuel p Γ recv arrow m es).1.ret

  /--The type of field f of class C as seen from Γ, or the error. A private
  field is visible only when Γ(this) is the class that declares it.

  ```
  C has τ f declared in K    f public or Γ(this) = K*
  ──────────────────────────────────────────────────── (Visible)
  ```
  -/
def fieldType (fuel : Nat) (p : Program) (Γ : TEnv) (c f : String) : T Ty :=
  match fuel with
  | 0 => throw .outOfFuel
  | _ + 1 => do
    if (p.lookupClass c).isNone then throw (.unknownClass c)
    let some (fd, k) := p.findField c f | throw (.unknownField c f)
    if fd.vis == .priv && Γ.self != some k then throw (.privateMember k f)
    return fd.ty

  /--Γ ⊢ₗ e : τ, the expressions that denote a location, with their type. A
  variable, an unqualified field of `this`, a dereferenced pointer, a field of
  an object, a field through a pointer, an element of a vector and a call of a
  member that gives a location. A variable captured by copy inside a lambda
  denotes no writable location.

  ```
  Γ(x) = τ    x ∉ const(Γ)
  ──────────────────────── (T-LocVar)
  Γ ⊢ₗ x : τ

  Γ ⊢ e : τ*
  ─────────── (T-LocDeref)
  Γ ⊢ₗ *e : τ

  Γ ⊢ e : C    field_Γ(C, f) = τ
  ────────────────────────────── (T-LocField)
  Γ ⊢ₗ e.f : τ

  Γ ⊢ e : C*    field_Γ(C, f) = τ
  ─────────────────────────────── (T-LocArrow)
  Γ ⊢ₗ e->f : τ

  Γ ⊢ e : L⟨τ̄⟩    Γ ⊢_L operator[] : τ₁ → τ, a location    Γ ⊢ i ◁ τ₁
  ─────────────────────────────────────────────────────────────────── (T-LocIndexLib)
  Γ ⊢ₗ e[i] : τ

  The signature of operator[] is a premise of the module, TV-Index for a vector.
  ```
  -/
def lval (fuel : Nat) (p : Program) (Γ : TEnv) (e : Expr) : T Ty :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match e with
    /-  Γ(x) = τ    x ∉ const(Γ)
        ──────────────────────── (T-LocVar)     otherwise an unqualified field
        Γ ⊢ₗ x : τ                              of this, as in T-VarField          -/
    | .var x =>
      match Γ.lookup x with
      | some t => if Γ.isConst x then .error (.constCapture x) else .ok t
      | none   =>
        match Γ.self with
        | some c => if (p.findField c x).isSome then fieldType fuel p Γ c x else .error (.undeclaredVariable x)
        | none => .error (.undeclaredVariable x)
    /-  Γ ⊢ e : τ*       Γ ⊢ e : C, field_Γ(C, f) = τ    Γ ⊢ e : C*, field_Γ(C, f) = τ
        ─────────── (T-LocDeref)  ──────────── (T-LocField)  ──────────── (T-LocArrow)
        Γ ⊢ₗ *e : τ      Γ ⊢ₗ e.f : τ                    Γ ⊢ₗ e->f : τ

        The premises are those of T-Deref, T-Field and T-Arrow, so `expr`
        decides.                                                                 -/
    | e@(.deref _) | e@(.field ..) | e@(.arrow ..) => expr fuel p Γ e
    /-  Γ ⊢ e : C    C has τ& operator[] visible from Γ
        ───────────────────────────────────────────────── (T-LocOpIndex)
        Γ ⊢ₗ e[i] : τ

        Γ ⊢ e : C    C has τ& m(…) visible from Γ
        ───────────────────────────────────────────── (T-LocMethod)
        Γ ⊢ₗ e.m(e₁, …, eₖ) : τ

        Indexing a vector denotes a location as before. Indexing an object, and
        calling a member, denote one exactly when the member returns τ&.        -/
    | e@(.index recv i) => do
      let t ← expr fuel p Γ recv
      match t with
      | .lib n ts =>
        let S ← staticsOf p n
        let some _ := S.index ts | throw (.notLvalue e)
        expr fuel p Γ e
      | .cls _ =>
        let (md, _) ← resolveMethod fuel p Γ recv false "operator[]" [i]
        if md.retRef then return md.ret else throw (.notLvalue e)
      | _ => throw (.notVector recv t)
    | e@(.methodCall recv arrow m es _ _) => do
      let (md, _) ← resolveMethod fuel p Γ recv arrow m es
      if md.retRef then return md.ret else throw (.notLvalue e)
    /-  Γ ⊢ e₁ : bool    Γ ⊢ₗ e₂ : τ₂    Γ ⊢ₗ e₃ : τ₃    τ = locJoin(τ₂, τ₃)
        ───────────────────────────────────────────────────────────── (T-LocCond)
        Γ ⊢ₗ e₁ ? e₂ : e₃ : τ                  a derived and a base class join at the base -/
    | .cond e₁ e₂ e₃ => do
      let t₁ ← expr fuel p Γ e₁
      if t₁ != .bool then throw (.mismatch "condition" .bool t₁)
      let t₂ ← lval fuel p Γ e₂
      let t₃ ← lval fuel p Γ e₃
      let some t := locJoin p t₂ t₃ | throw (.mismatch "branches of ?:" t₂ t₃)
      return t
    | e => .error (.notLvalue e)

  /-- Γ ⊢ c ⊣ Γ', under the return type τᵣ of the enclosing function. -/
def cmd (fuel : Nat) (p : Program) (τᵣ : Ty) (Γ : TEnv) (c : Cmd) : T TEnv :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match c with
    /-  Γ ⊢ c₁ … cₙ ⊣ Γ'
        ──────────────────── (T-Block)      the block discards Γ'
        Γ ⊢ { c₁ … cₙ } ⊣ Γ                                                         -/
    | .block cs => do
      let _ ← cmds fuel p τᵣ Γ cs
      return Γ
    /-  Γ ⊢ e : bool    Γ ⊢ {c₁} ⊣ Γ    Γ ⊢ {c₂} ⊣ Γ
        ──────────────────────────────────────────── (T-If)
        Γ ⊢ if (e) {c₁} else {c₂} ⊣ Γ                                               -/
    | .ite e t f => do
      let te ← expr fuel p Γ e
      if te != .bool then throw (.mismatch "condition of if" .bool te)
      let _ ← cmd fuel p τᵣ Γ (.block t)
      let _ ← cmd fuel p τᵣ Γ (.block f)
      return Γ
    /-  Γ ⊢ e : bool    Γ ⊢ {c} ⊣ Γ
        ──────────────────────────── (T-While)
        Γ ⊢ while (e) {c} ⊣ Γ                                                       -/
    | .while e b => do
      let te ← expr fuel p Γ e
      if te != .bool then throw (.mismatch "condition of while" .bool te)
      let _ ← cmd fuel p τᵣ Γ (.block b)
      return Γ
    /-  Γ ⊢ c₀ ⊣ Γ₀    Γ₀ ⊢ e : bool    Γ₀ ⊢ cₛ ⊣ Γₛ    Γ₀ ⊢ {c} ⊣ Γ₀
        ─────────────────────────────────────────────────────────── (T-For)      the context Γₛ of the step is discarded
        Γ ⊢ for (c₀; e; cₛ) {c} ⊣ Γ                                                 -/
    | .for c₀ e cₛ b => do
      let Γ₀ ← cmd fuel p τᵣ Γ c₀
      let te ← expr fuel p Γ₀ e
      if te != .bool then throw (.mismatch "condition of for" .bool te)
      let _ ← cmd fuel p τᵣ Γ₀ cₛ
      let _ ← cmd fuel p τᵣ Γ₀ (.block b)
      return Γ
    /-  τᵣ = void                      Γ ⊢ e ◁ τᵣ    τᵣ ≠ void
        ──────────────── (T-RetVoid)   ────────────────────────── (T-Ret)
        Γ ⊢ return ⊣ Γ                 Γ ⊢ return e ⊣ Γ                                                  -/
    | .ret none =>
      if τᵣ == .void then .ok Γ else .error (.mismatch "return without value" τᵣ .void)
    | .ret (some e) => do
      if τᵣ == .void then throw (.mismatch "return value" τᵣ (← expr fuel p Γ e))
      accept fuel p Γ "return value" e τᵣ
      return Γ
    /-  Storable(τ)    Γ ⊢ τ ok    Γ ⊢ e ◁ τ
        ───────────────────────────────────────── (T-Decl)      the context Γ[x ↦ τ] reaches the following commands
        Γ ⊢ τ x = e ⊣ Γ[x ↦ τ]                                                             -/
    | .decl t x e => do
      storable s!"variable {x}" t
      wellFormed fuel p t
      accept fuel p Γ s!"initialiser of {x}" e t
      return Γ.bind x t
    /-  Bindable_true(τ)    Γ ⊢ τ ok    Γ ⊢ₗ e : τ′    τ′ ⊑ τ
        ──────────────────────────────────────────────────────── (T-DeclRef)      the initialiser denotes a location,
        Γ ⊢ τ& x = e ⊣ Γ[x ↦ τ]                                        of τ or of a class derived from τ -/
    | .declRef t x e => do
      bindable s!"reference {x}" true t
      wellFormed fuel p t
      let te ← lval fuel p Γ e
      if !refCompat p te t then throw (.mismatch s!"referent of {x}" t te)
      return Γ.bind x t
    /-  Γ ⊢ e : τ    HasValues(τ)    Storable(τ)
        ─────────────────────────────────────────── (T-Auto)      a lambda has no type for auto to copy
        Γ ⊢ auto x = e ⊣ Γ[x ↦ τ]                                                    -/
    | .declAuto x e => do
      let te ← value e (← expr fuel p Γ e)
      storable s!"variable {x}" te
      return Γ.bind x te
    /-  Γ ⊢ₗ e₁ : τ    HasValues(τ)    Γ ⊢ e₂ : τ'    HasValues(τ')    Compat(τ', τ)
        ───────────────────────────────────────────────────────────────────── (T-Assign)
        Γ ⊢ e₁ = e₂ ⊣ Γ                                                              -/
    | .assign e₁ e₂ => do
      let t₁ ← lval fuel p Γ e₁
      let _ ← value e₁ t₁
      let t₂ ← value e₂ (← expr fuel p Γ e₂)
      if !compat p t₂ t₁ then throw (.mismatch s!"assignment to {e₁}" t₁ t₂)
      return Γ
    /-  Γ ⊢ e : τ
        ────────────── (T-ExprStmt)      any τ, void included
        Γ ⊢ e; ⊣ Γ                                                                   -/
    | .exprStmt e => do
      let _ ← expr fuel p Γ e
      return Γ
    /-  Γ ⊢ e : C*                    Γ ⊢ e : L⟨τ̄⟩*    L⟨τ̄⟩ an object type    Γ ⊢_L delete ok
        ──────────────── (T-Delete)   ────────────────────────────────────────── (T-DeleteLib)
        Γ ⊢ delete e ⊣ Γ              Γ ⊢ delete e ⊣ Γ                              -/
    | .delete e _ => do
      let t ← expr fuel p Γ e
      match t with
      | .ptr (.cls _) => return Γ
      | .ptr t'@(.lib n ts) =>
        if !Std.isObject t' then throw (.notDeletable e t)
        let S ← staticsOf p n
        unless S.delete ts do throw (.notDeletable e t)
        return Γ
      | _ => throw (.notDeletable e t)

  /--Γ ⊢ c₁ … cₙ ⊣ Γₙ, threading the context through the sequence.

  ```
  ──────────── (T-Seq-Empty)      Γ ⊢ c ⊣ Γ₁    Γ₁ ⊢ cs ⊣ Γ₂
  Γ ⊢ ε ⊣ Γ                       ──────────────────────────── (T-Seq)
                                  Γ ⊢ c cs ⊣ Γ₂
  ```
  -/
def cmds (fuel : Nat) (p : Program) (τᵣ : Ty) (Γ : TEnv) (cs : List Cmd) : T TEnv :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match cs with
    | [] => .ok Γ
    | c :: cs => do
      let Γ₁ ← cmd fuel p τᵣ Γ c
      cmds fuel p τᵣ Γ₁ cs

end

/--Every `return` of a member that returns a reference is a `return e` with
`e` denoting a location. The walk does not enter the body of a lambda, whose
`return` is the lambda's own.

```
τ has values    every return of c is return e with Γ ⊢ₗ e : τ
─────────────────────────────────────────────────────────────── (T-RetRef)
⊢ τ& m(…) { c } in C
```
-/
def refReturns (fuel : Nat) (p : Program) (Γ : TEnv) (m : String) (cs : List Cmd) : T Unit :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match cs with
  | [] => .ok ()
  | c :: cs => do
    match c with
    | .ret (some e) => let _ ← (lval fuel p Γ e).mapError fun _ => TypeError.refReturnNotLvalue m e
    | .ret none => pure ()
    | .block b | .while _ b => refReturns fuel p Γ m b
    | .ite _ t f => do refReturns fuel p Γ m t; refReturns fuel p Γ m f
    | .for _ _ _ b => refReturns fuel p Γ m b
    | _ => pure ()
    refReturns fuel p Γ m cs

/--A function is well typed when its parameter and return types have values
and are well formed, and its body is, under the context of its parameters and
its return type. A reference parameter has in Γ the type of its referent, as a
local reference does.

```
τ, τᵢ storable and well formed    x₁, …, xₖ distinct    [x₁ ↦ τ₁, …, xₖ ↦ τₖ] ⊢ c ⊣ Γ'
──────────────────────────────────────────────────────────────── (T-Fun)
⊢ τ f (τ₁ x₁, …, τₖ xₖ) { c }
```
-/
def fn (p : Program) (f : Fun) : T Unit := do
  distinctParams f.name f.params
  if f.ret != .void then storable s!"result of {f.name}" f.ret
  wellFormed typingFuel p f.ret
  for q in f.params do
    bindable s!"parameter {q.name} of {f.name}" q.byRef q.ty
    wellFormed typingFuel p q.ty
  let Γ : TEnv := f.params.reverse.map fun q => (q.name, ⟨q.ty, false⟩)
  let _ ← cmds typingFuel p f.ret Γ f.body

/-- The context of a member body, `this` bound to a pointer to the class and
the parameters as variables. -/
def memberEnv (c : String) (ps : List Param) : TEnv :=
  (ps.reverse.map fun q => (q.name, ⟨q.ty, false⟩)) ++ [("this", ⟨.ptr (.cls c), false⟩)]

/--A class is well formed when the conditions below hold.

Its base exists and the chain of bases has no cycle. Its fields have types
that carry values, are themselves well formed, and repeat no field of a base.

Its members have distinct names, and each method redefines only a method the
base declares virtual, carrying override and the same signature. The
constructor of the base, if the base has one, takes no parameters.

Every member body is well typed under `this`.

```
B exists, chain acyclic    fields not void, storable, well formed, new in the chain
for each method m of C. if some base has m then that m is virtual,
    m is override and the signatures agree
for each override m of C. some base has a virtual m
B has no constructor or one with no parameters
the parameter names of each method and of the constructor distinct
[this ↦ C*, params] ⊢ body ⊣ Γ' for each member body
──────────────────────────────────────────────────────────────── (T-Class)
⊢ class C : public B { … }
```
-/
def cls (p : Program) (c : ClassDecl) : T Unit := do
  if let some b := c.base then
    if (p.lookupClass b).isNone then throw (.unknownBase c.name b)
  let chain := p.chain c.name
  if chain.isEmpty || (chain.map (·.name)).eraseDups.length != chain.length
     || (chain.getLast?.bind (·.base)).isSome then throw (.cyclicInheritance c.name)
  let baseFields : List String := match c.base with
    | some b => (p.allFields b).map fun (f, _) => f.name
    | none => []
  -- A field name is unique, and two methods of one name are overloads when
  -- they differ in arity or in a parameter of a type other than std::function.
  let fieldNames := c.fields.map (·.name)
  for n in fieldNames do
    if (fieldNames.filter (· == n)).length > 1 then throw (.duplicateMember c.name n)
  for m in c.methods do
    if fieldNames.contains m.name then throw (.duplicateMember c.name m.name)
    for m' in c.methods do
      if m.name == m'.name && sigOf m.params != sigOf m'.params && !distinguishable m.params m'.params then
        throw (.indistinguishable s!"{c.name}::{m.name}")
    if (c.methods.filter fun m' => m'.name == m.name && sigOf m'.params == sigOf m.params).length > 1 then
      throw (.duplicateMember c.name m.name)
  for f in c.fields do
    if baseFields.contains f.name then throw (TypeError.fieldRedeclared c.name f.name)
    if f.ty == .void then throw (.voidField c.name f.name)
    storable s!"field {f.name} of {c.name}" f.ty
    wellFormed typingFuel p f.ty
  for m in c.methods do
    -- Every operator of Core C++ is binary, the receiver and one parameter.
    if m.name.startsWith "operator" && m.params.length != 1 then
      throw (.operatorArity c.name m.name)
    if m.retRef then
      if m.ret == .void then throw (.mismatch s!"result of {c.name}::{m.name}" m.ret .void)
      refReturns typingFuel p (memberEnv c.name m.params) s!"{c.name}::{m.name}" m.body
    let inherited := c.base.bind fun b =>
      (p.findMethods b m.name).find? fun (bm, _) => sigOf bm.params == sigOf m.params
    match inherited with
    | some (bm, _) =>
      if !bm.virtual then throw (.redefinesNonVirtual c.name m.name)
      if !m.isOverride then throw (.overrideWithoutVirtual c.name m.name)
      if bm.ret != m.ret || bm.params.map (fun q => (q.ty, q.byRef)) != m.params.map (fun q => (q.ty, q.byRef)) then
        throw (.signatureMismatch c.name m.name)
    | none => if m.isOverride then throw (.overrideWithoutVirtual c.name m.name)
    distinctParams s!"{c.name}::{m.name}" m.params
    if m.ret != .void then storable s!"result of {c.name}::{m.name}" m.ret
    wellFormed typingFuel p m.ret
    for q in m.params do
      bindable s!"parameter {q.name} of {c.name}::{m.name}" q.byRef q.ty
      wellFormed typingFuel p q.ty
    let _ ← cmds typingFuel p m.ret (memberEnv c.name m.params) m.body
  if let some b := c.base then
    if let some bd := p.lookupClass b then
      if bd.ctor.any (!·.params.isEmpty) then throw (.baseConstructorParams c.name b)
  if let some k := c.ctor then
    distinctParams s!"the constructor of {c.name}" k.params
    for q in k.params do
      bindable s!"parameter {q.name} of the constructor of {c.name}" q.byRef q.ty
      wellFormed typingFuel p q.ty
    let _ ← cmds typingFuel p .void (memberEnv c.name k.params) k.body
  if let some d := c.dtor then
    let _ ← cmds typingFuel p .void (memberEnv c.name []) d.body

end Typing

/-- The program with one class per template instantiation it mentions, the
expansion that precedes every other judgment. Idempotent. -/
def expand (p : Program) : Except TypeError Program :=
  (Templates.instantiate p).mapError TypeError.instantiation

/--A program is well typed when class and function names are distinct up to
overloading, every class and function is well typed and `int main()` exists.
A template is not checked, only its instantiations are.

```
names distinct up to overloading    ⊢ Cᵢ for each class    ⊢ fᵢ for each function
main ↦ (int main() { c })
────────────────────────────────────────────────────────────────────────────── (T-Program)
⊢ p
```
-/
def check (p₀ : Program) : Except TypeError Unit := do
  let p ← expand p₀
  for f in p.funs do
    for g in p.funs do
      if f.name == g.name && sigOf f.params != sigOf g.params
         && !Typing.distinguishable f.params g.params then
        throw (.indistinguishable f.name)
    if (p.funsNamed f.name |>.filter fun g => sigOf g.params == sigOf f.params).length > 1 then
      throw (.duplicateFunction f.name)
  -- every declaration of a header has a module that agrees with it
  for d in p do
    match d with
    | .libTmpl n _ =>
      let some _ := Std.staticFnsOf n | throw (.library s!"{n} has no semantics in Core C++")
    | .libFn f r ps =>
      let some S := Std.staticFnsOf f | throw (.library s!"{f} has no semantics in Core C++")
      if S.call != some (ps.map (·.ty), r) then throw (.library s!"the declaration of {f} disagrees with its semantics")
    | _ => pure ()
  let cnames := p.classes.map (·.name) ++ p.templates.map (·.2.name)
  for c in cnames do
    if (cnames.filter (· == c)).length > 1 then throw (.duplicateClass c)
  for c in p.classes do Typing.cls p c
  for f in p.funs do Typing.fn p f
  match FunEnv.lookup p "main" with
  | some m => if m.ret == .int && m.params.isEmpty then pure () else throw .missingMain
  | none => throw .missingMain

namespace Typing

/-! ## Static types and chosen overloads, for the evaluator

The evaluator dispatches a method call by the dynamic type of the receiver when
the method is virtual, and otherwise runs the method of the static type of
the receiver, and `delete` through a pointer needs the static type to check
that the destructor is virtual when the dynamic type differs. A call also needs the
signature of the overload the type checker selected, since a name may denote
several functions or methods. Neither ρ nor σ carries types, so `annotate`
writes the static type and the signature into the tree after the program has
been checked, and rewrites an operator on a class operand and the indexing of an
object into the call of the member. -/

/-- The class a receiver expression has, `C` for `e.m` with `e : C` and for
`e->m` with `e : C*`, and for `delete e` with `e : C*`. -/
def staticClass (t : Ty) (arrow : Bool) : Option String :=
  match arrow, t with
  | true, .ptr (.cls c) => some c
  | false, .cls c => some c
  | _, _ => none

mutual

/-- The annotated call of the member m on the receiver recv, the form every
method call, operator and object indexing takes after annotation. -/
def annMethod (fuel : Nat) (p : Program) (Γ : TEnv) (recv : Expr) (arrow : Bool) (m : String)
    (es : List Expr) : T Expr :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 => do
    let t ← expr fuel p Γ recv
    let (md, _) ← resolveMethod fuel p Γ recv arrow m es
    return .methodCall recv arrow m es (staticClass t arrow) (some (sigOf md.params))

def annExpr (fuel : Nat) (p : Program) (Γ : TEnv) (e : Expr) : T Expr :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match e with
    | .unop op e => return .unop op (← annExpr fuel p Γ e)
    | .binop op a b => do
      let a' ← annExpr fuel p Γ a
      let b' ← annExpr fuel p Γ b
      if op != .and && op != .or then
        if let .cls _ ← expr fuel p Γ a' then
          return ← annMethod fuel p Γ a' false s!"operator{op.toString}" [b']
      return .binop op a' b'
    | .cond a b c => return .cond (← annExpr fuel p Γ a) (← annExpr fuel p Γ b) (← annExpr fuel p Γ c)
    | .call f es _ => do
      let es' ← es.mapM (annExpr fuel p Γ)
      if (Γ.lookup f).isNone then
        if let some c := Γ.self then
          if !(p.findMethods c f).isEmpty then return ← annMethod fuel p Γ .this true f es'
      if (Γ.lookup f).isSome then return .call f es' none
      if (p.funsNamed f).isEmpty && p.libDecls.any (·.1 == f) then return .call f es' none
      return .call f es' (some (sigOf (← resolveFun fuel p Γ f es').params))
    | .callFn f es => return .callFn (← annExpr fuel p Γ f) (← es.mapM (annExpr fuel p Γ))
    | .newObj c es => return .newObj c (← es.mapM (annExpr fuel p Γ))
    | .newLib t es => return .newLib t (← es.mapM (annExpr fuel p Γ))
    | .field e f => return .field (← annExpr fuel p Γ e) f
    | .arrow e f => return .arrow (← annExpr fuel p Γ e) f
    | .deref e => return .deref (← annExpr fuel p Γ e)
    | .index e i => do
      let e' ← annExpr fuel p Γ e
      let i' ← annExpr fuel p Γ i
      match ← expr fuel p Γ e' with
      | .cls _ => annMethod fuel p Γ e' false "operator[]" [i']
      | _ => return .index e' i'
    | .lambda ps r b =>
      let Γ' := ps.reverse.foldl (fun Γ q => Γ.bind q.name q.ty) Γ.captured
      return .lambda ps r (← annCmds fuel p r Γ' b)
    | .methodCall recv arrow m es _ _ => do
      annMethod fuel p Γ (← annExpr fuel p Γ recv) arrow m (← es.mapM (annExpr fuel p Γ))
    | e => return e

def annCmd (fuel : Nat) (p : Program) (τᵣ : Ty) (Γ : TEnv) (c : Cmd) : T Cmd :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match c with
    | .block cs => return .block (← annCmds fuel p τᵣ Γ cs)
    | .ite e t f => return .ite (← annExpr fuel p Γ e) (← annCmds fuel p τᵣ Γ t) (← annCmds fuel p τᵣ Γ f)
    | .while e b => return .while (← annExpr fuel p Γ e) (← annCmds fuel p τᵣ Γ b)
    | .for c₀ e cₛ b => do
      let c₀' ← annCmd fuel p τᵣ Γ c₀
      let Γ₀ ← cmd fuel p τᵣ Γ c₀'
      return .for c₀' (← annExpr fuel p Γ₀ e) (← annCmd fuel p τᵣ Γ₀ cₛ) (← annCmds fuel p τᵣ Γ₀ b)
    | .ret none => return .ret none
    | .ret (some e) => return .ret (some (← annExpr fuel p Γ e))
    | .decl t x e => return .decl t x (← annExpr fuel p Γ e)
    | .declRef t x e => return .declRef t x (← annExpr fuel p Γ e)
    | .declAuto x e => return .declAuto x (← annExpr fuel p Γ e)
    | .assign l r => return .assign (← annExpr fuel p Γ l) (← annExpr fuel p Γ r)
    | .exprStmt e => return .exprStmt (← annExpr fuel p Γ e)
    | .delete e _ => do
      let e' ← annExpr fuel p Γ e
      return .delete e' (staticClass (← expr fuel p Γ e') true)

def annCmds (fuel : Nat) (p : Program) (τᵣ : Ty) (Γ : TEnv) (cs : List Cmd) : T (List Cmd) :=
  match fuel with
  | 0 => throw .outOfFuel
  | fuel + 1 =>
  match cs with
    | [] => return []
    | c :: cs => do
      let c' ← annCmd fuel p τᵣ Γ c
      let Γ' ← cmd fuel p τᵣ Γ c'
      return c' :: (← annCmds fuel p τᵣ Γ' cs)

end

/-- The program with the static types and the chosen overloads filled
in. Fails only on an ill typed program, which
`check` rejects first. -/
def annotate (p₀ : Program) : T Program := do
  let p ← expand p₀
  p.mapM fun
    | .fn f => do
      let Γ : TEnv := f.params.reverse.map fun q => (q.name, ⟨q.ty, false⟩)
      return .fn { f with body := ← annCmds typingFuel p f.ret Γ f.body }
    | .tmpl t c => return .tmpl t c
    | d@(.libTmpl ..) | d@(.libFn ..) => return d
    | .cls c => do
      let methods ← c.methods.mapM fun m => do
        return { m with body := ← annCmds typingFuel p m.ret (memberEnv c.name m.params) m.body }
      let ctor ← c.ctor.mapM fun k => do
        return { k with body := ← annCmds typingFuel p .void (memberEnv c.name k.params) k.body }
      let dtor ← c.dtor.mapM fun d => do
        return { d with body := ← annCmds typingFuel p .void (memberEnv c.name []) d.body }
      return .cls { c with methods, ctor, dtor }

end Typing

end CoreCpp
