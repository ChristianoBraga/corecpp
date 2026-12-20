# Bare Core C++

Design note, 2026-12-20, branch `bare-core-cpp`. This note defines Bare Core
C++, written B below, the abstract language on which both the static and the
dynamic semantics of Core C++ are stated. Its Lean namespace is
`CoreCpp.Bare`. The implementation is written anew. It reuses only the
grammar of Core C++, `grammar/core-cpp.ebnf`, with the extension that this
note defines. No new module imports a current module. The work ships as three
pull requests, the transformation into B, the static semantics on B and the
dynamic semantics on B.

## Sources

The labels in brackets, such as `[stmt.for]`, name sections of ISO/IEC
14882:2017, working draft N4659, the only reference of this note. The first
pull request starts only after every label and paragraph number of this note
has been checked against that draft.

## Overview

1. A new parser of the grammar builds the abstract syntax tree of Core C++.
2. The transformation ⟦·⟧ maps the tree to B. It resolves every unqualified
   name by the lookup of C++17, and it gives a label ι to every node whose
   evaluation depends on a resolution by the static semantics. It uses no
   typing judgment. It is a partial function, and its failure is a static
   error.
3. The static semantics states ⊢ P ⇒ Δ. The static semantic object Δ maps each
   label to its resolution.
4. The dynamic semantics states ⊢ P ⇓ o, with ⊢ P ⇒ Δ as a premise. The
   outcome o is a value v or `err ε`.

Every program of B, with its labels and origins erased, is a Core C++ program.
B uses no construction outside Core C++. The static semantics never rewrites
the program. The dynamic semantics runs the same terms that the static
semantics checks.

## Language decisions

The design follows C++17. Each item below fixes a point where Core C++
restricts C++17 or where an earlier choice of Core C++ departed from it.
Every restriction goes in the direction that the subset permits. Core C++ rejects
a program that `g++` accepts, or gives `err` where C++17 leaves the behaviour
undefined.

| Item | Decision | N4659 |
|---|---|---|
| Library | Core C++ has no library. `std::vector`, `std::function`, lambdas and `assert` leave the language until the design of the modules | |
| Arrays | `new τ[e]()`, `e[e]` and `delete[] e` replace `std::vector`. The element type is `int`, `bool` or a pointer type | `[expr.new]`, `[expr.sub]`, `[expr.delete]` |
| Namespaces | a namespace holds classes, class templates and namespaces, never a function, as the grammar requires | `[basic.namespace]` |
| Declaration before use | a function or class is visible from its declaration on. `τ f(π̄);` and `class C;` declare ahead of the definition | `[basic.scope.pdecl]`, `[basic.lookup.unqual]` ¶4 |
| Unqualified lookup | the innermost scope that declares the name decides, whatever the kind of entity | `[basic.lookup.unqual]` ¶1 |
| Point of declaration | a variable is in scope in its own initializer, and an occurrence of it there is rejected | `[basic.scope.pdecl]` ¶1 |
| Member lookup | lookup stops at the first class of the chain that declares the name, so a member hides the members of one name in the bases | `[class.member.lookup]` |
| Dependent base | unqualified lookup in a class template skips a base that depends on a type parameter | `[temp.dep]` ¶3 |
| Name of a `for` | the body may not redeclare a name of the `init-statement` at its outermost level | `[stmt.for]` ¶1, `[basic.scope.block]` |
| Overloading | a call is accepted only when exactly one candidate is viable, so `[over.match]` selects it without a ranking of conversion sequences | `[over.match.viable]` |
| Signatures | the parameter-type-list identifies a function, so `f(int)` and `f(int&)` are distinct | `[defns.signature]` |
| Indeterminate fields | an object of a class with a user-provided constructor starts with indeterminate fields, and reading one gives `err` | `[dcl.init]` ¶7, ¶8, ¶12 |
| Complete types | member access, a method call, an operator member, `new`, `delete` and a base clause need the definition of the class before them, or lie in a member body of that class | `[basic.def.odr]` ¶5, `[class.mem]` ¶6 |
| Access | a private member, constructor or destructor is accessible only in the member bodies of its class | `[class.access]` ¶1 |
| Virtual operators | an `operator` member is never `virtual` | |
| Pointer comparison | `<`, `<=`, `>` and `>=` apply to `int` only, since their result on pointers is unspecified | `[expr.rel]` ¶3 |
| Unused templates | a class template with no specialization in the program is rejected | `[temp.res]` ¶8 |
| Deletion in a constructor or destructor | `delete` of an object under destruction, or under construction with a nontrivial destructor, gives `err` | `[basic.life]` ¶1, ¶6 |
| Calls in a constructor | a virtual call inside a constructor or destructor of C selects the overrider in C | `[class.cdtor]` ¶4 |
| Object lifetime | a method call on an object whose lifetime has ended gives `err` | `[basic.life]` ¶6 |
| End of a body | control that reaches the end of `main` returns 0. In any other function with a result other than `void` it gives `err` | `[basic.start.main]` ¶5, `[stmt.return]` ¶2 |
| Instantiation | every member of every specialization is checked, and the chain of instantiations that one specialization starts has length at most 32 | `[temp.inst]`, Annex B `[implimits]` |

Objects stay off the stack. No parameter, variable, field or result by value
has a class type, and `auto` never deduces one. Every object is created with
`new`, as the language decisions of Core C++ state.

A namespace holds no function, so every function is a member of the global
namespace. Argument-dependent lookup, `[basic.lookup.argdep]`, then adds no
candidate. The associated namespaces of a class hold no function, and the
global namespace is already searched.

The implicit conversions of Core C++ are the lvalue-to-rvalue conversion
`[conv.lval]`, the null pointer conversion and the derived-to-base pointer
conversion `[conv.ptr]` ¶1 and ¶3. Core C++ has no conversion between `int`
and `bool`.

C++17 instantiates a member definition only when the program requires it,
`[temp.inst]` ¶1 to ¶3. Core C++ checks every member eagerly. The depth bound
is a choice of Core C++, which Annex B permits. `[implimits]` recommends at
least 1024 and bounds depth only. The eager closure rejects
`template <typename T> class A { public: A<T*>* next; };` with any
specialization, which `g++` accepts, since `A<int>` mentions `A<int*>`, then
`A<int**>`, without end.

`[expr.new]` ¶7 makes a new-expression ill-formed when its size is a core
constant expression with a negative value. Otherwise a negative size throws
`std::bad_array_new_length`. The static semantics evaluates every size that
is a core constant expression by `[expr.const]` ¶2 and rejects a negative
value. Any other negative size
gives `err`, since Core C++ has no exceptions and the program ends as
`std::terminate` ends it. Every other `err` stands for undefined behaviour.

## Transformation

The transformation ⟦·⟧ maps every construction of Core C++ to B. A
construction that B has maps to itself with its subterms transformed. The
rules below map the others. No rule uses a typing judgment.

| Rule | Core C++ | B | N4659 |
|---|---|---|---|
| Tr‑If | `if (e) { c̄ }` | `if (e) { c̄ } else { }` | `[stmt.if]` ¶1 |
| Tr‑For | `for (c₀; e; cₛ) { c̄ }`, with no declaration of c̄ at its outermost level that redeclares the variable of c₀ | `{ c₀; while (e) { { c̄ } cₛ; } }` | `[stmt.for]` ¶1 |
| Tr‑Arrow | `e->g`, `e->m(ē)` | `(*e).g`, `(*e).m(ē)` | `[expr.ref]` ¶2 |
| Tr‑Local | x, found in a block scope | x | `[basic.lookup.unqual]` |
| Tr‑Member | g or m(ē) in a member body of C, found in the class scope of the chain of C | `(*this).g`, `(*this).m(ē)` | `[class.mfct.non-static]` ¶3 |
| Tr‑Function | f(ē), found in the global namespace | `f(ē)^ι` | `[basic.lookup.unqual]` |
| Tr‑Class | a class name C, found in a namespace scope | `::N₁::…::Nₖ::C`, qualified from the global namespace | `[basic.lookup.qual]`, `[namespace.qual]` |

Tr‑For requires that the body redeclares no name of c₀ at its outermost level.
`[stmt.for]` ¶1 gives the equivalence with `{ for-init-statement while
(condition) { statement expression; } }`. It adds that the names of the
`init-statement` share the declarative region of the condition, and
`[basic.scope.block]` forbids their redeclaration in the outermost block of
the statement. The side condition keeps that restriction, which the inner
block of the image would otherwise lift. Core C++ has no `break` and no
`continue`, so no other exception applies. Tr‑If rests on `[stmt.if]` ¶1,
under which an `if` without `else` executes no substatement when the condition
is false.

Tr‑Local, Tr‑Member, Tr‑Function and Tr‑Class apply unqualified lookup. It
searches the block scopes from the innermost, then, in a member body of C, the
class scopes of the chain of C from C to the root, then the enclosing
namespace scopes up to the global one. In a class template the template
parameter scope precedes the namespace scopes, and the class scope holds the
injected-class-name, `[temp.local]` ¶1. The first scope that declares the name
ends the search, whatever entity the name denotes, `[basic.lookup.unqual]` ¶1.
A field g of the chain then hides a function g. A local variable comes into
scope just after its declarator and before its initializer,
`[basic.scope.pdecl]` ¶1. A function or class comes into scope at its first
declaration. Inside a member body the whole class is in scope, since a member
body is a complete-class context, `[class.mem]` ¶6. In a class template the
chain stops before the first base that depends on a type parameter,
`[temp.dep]` ¶3.

A name in a call `x(ē)` whose lookup ends in a block scope or at a field is a
static error, since Core C++ has no function objects. The image qualifies
every class name from the global namespace, so the image means what the
source means in every namespace. A leading `::` keeps a namespace nested in
the current one from capturing the qualification. Functions need no
qualification, since all of them live in the global namespace.

The transformation fails in these cases, each a static error with the exit
code of a type error.

1. Lookup does not find a name, or finds a function or class used before its
   declaration.
2. A call names a variable or a field.
3. A local variable occurs in its own initializer.
4. A class is its own base, directly or through its bases.
5. The body of a `for` redeclares a name of its `init-statement` at its
   outermost level.
6. A block declares one name twice.
7. The outermost block of a body redeclares a parameter,
   `[basic.scope.block]` ¶2.

Every condition is syntactic. The chain of a class is defined once the bases
are known to be acyclic.

The logical operators `&&` and `||` stay. `[expr.log.and]` and `[expr.log.or]`
define each directly, not by an equivalence with another expression.
Namespaces stay as declarations of B, and every use of a class name in B is
qualified from the global namespace. So the static semantics needs no
namespace scope.

## Abstract syntax of B

The metavariable P ranges over programs, x over local variables, g over field
names, f over function names, N over namespace names, C over class names and
T over type parameters. The metavariable m ranges over method names, the
identifiers, `operator⊕` with ⊕ an arithmetic or relational operator, and
`operator[]`. A bar denotes a finite sequence of any length, so c̄ is c₁ … cⱼ
and ē is e₁, …, eⱼ. A label ι is a natural number. The transformation assigns
the labels in preorder, so they are distinct in P.

```
τ  ::= β | κ | T | τ*                type
β  ::= int | bool | void             basic type
κ  ::= ::N̄::C | ::N̄::C<τ̄>            class type, qualified from the global namespace

e  ::= z | b | nullptr | x | this    z an integer literal, b a boolean literal
     | ⊖ e                           ⊖ ∈ {!, -}
     | (e ⊕ e)^ι                     ⊕ ∈ {+, -, *, /, %, ==, !=, <, <=, >, >=}
     | e && e  |  e || e
     | e ? e : e
     | f(ē)^ι                        call of a function
     | e.m(ē)^ι                      call of a method on the object e denotes
     | e.g  |  *e  |  e[e]^ι
     | (new τ(ē))^ι                  object creation, τ a class type or T
     | (new τ[e]())^ι                array creation

c  ::= { c̄ } | if (e) { c̄ } else { c̄ } | while (e) { c̄ }
     | return | return e
     | τ x = e | τ& x = e | auto x = e
     | e = e | e; | (delete e)^ι | delete[] e

π  ::= τ x | τ& x                    parameter

d  ::= namespace N { d̄ }             namespace, of classes, class templates and namespaces
     | class C;                       declaration of a class
     | class C [: public κ] { μ̄ }     class
     | template <typename T₁, …, typename Tₖ> class C [: public κ] { μ̄ }
                                      class template
     | τ f(π̄);                        declaration of a function
     | τ f(π̄) { c̄ }                   function

μ  ::= a τ g;                         field
     | a [virtual] υ m(π̄) [override] { c̄ }
                                      method, override only on an identifier m
     | a C(π̄) { c̄ }                   constructor
     | a [virtual] ~C() { c̄ }         destructor

a  ::= public | private               visibility
υ  ::= τ | τ&                         result type, by value or by reference
P  ::= d̄                              program
```

Only a method returns a reference. A function returns by value. Visibility,
`virtual` and `override` stay, since the static semantics needs them. In the
concrete syntax a member takes its visibility from the section `public:` or
`private:` that contains it, and a member before any section is private. In B
every member carries it. The type `nullptr_t` of `nullptr` belongs to the
static semantics only. `this` is a prvalue, `[expr.prim.this]`.

Compared with the abstract syntax of Core C++, B has no `for`, no `->`, no
`if` without `else` and no unqualified class name. The grammar of Core C++
gains `new τ[e]()`, `delete[] e`, pointer types over every type, `class C;`,
`τ f(π̄);` and class names qualified from the global namespace. It loses
lambdas, the call of a function object, the declarations of the library and
the function inside a namespace.

## Signatures

C++17 identifies a function by its signature. For a function,
`[defns.signature]` defines it as the name, the parameter-type-list and the
enclosing namespace. For a member function, `[defns.signature.member]` adds
the class, the cv-qualifiers and the ref-qualifier. Core C++ has no
cv-qualifiers and no ref-qualifiers. The metavariable F ranges over
signatures, `f(int, Node*)` and `Stack<int>::push(int)`. Constructors and
destructors have no names, `[class.ctor]` ¶1 and `[class.dtor]` ¶1. This note
writes `C::C(τ̄)` and `C::~C()` for them, as keys and not as signatures of the
standard.

The current signature F of a judgment names the function, method, constructor
or destructor whose body contains the term. A member of a class template
specialization has its own signature. `Stack<int>::push(int)` differs from
`Stack<bool>::push(bool)`, although both bodies come from one template body.
One label ι of a template body thus has one resolution per specialization, and
Δ keys every resolution by the pair (F, ι).

## Functions of the program

Three functions of P precede both semantics. Each is defined on the
transformed program and uses no typing judgment.

| Function | Value |
|---|---|
| Inst(P) | the class template specializations of P |
| 𝒞(P) | the class table, with every class and specialization, its base, fields with their types, methods, constructor, destructor, `virtual` and visibility |
| Φ(P) | the map from F to the parameters, the result type and the body of F |

Inst(P) is the least set that contains every `C<τ̄>` mentioned outside a
template and is closed under the specializations that the declaration of a
specialization mentions, with τ̄ for the parameters. The declaration covers
its base, the types of its fields, its signatures and its member bodies.
Inst(P) is undefined when a nesting deeper than 32 occurs, and P then has no
derivation of ⊢ P ⇒ Δ.

Φ(P) has one entry for every function definition and for every method,
constructor and destructor of a class or specialization, and none for a class
template. A class without a declared constructor has the implicit default
constructor, with no parameters and an empty body, `[class.ctor]` ¶4. A class
without a declared destructor has the implicit one, with an empty body,
`[class.dtor]` ¶4. The result type of a constructor and of a destructor is
`void` in Φ(P).

𝒞(P) determines these entries for every class or specialization C.

| Entry | Value |
|---|---|
| chain(C) | C and its bases, up to the root |
| fields(C) | the fields of the chain |
| init(C) | 0, false or null for each field of the chain when C has no user-provided constructor, and ⊥ for each field otherwise |
| trivdtor(C) | whether no class of chain(C) declares a destructor, `[class.dtor]` ¶6 |
| virt(C, m(τ̄)) | whether `m(τ̄)` is virtual in C, by its declaration or by overriding a virtual method of a base, `[class.virtual]` ¶2 |
| V(C, m(τ̄)) | the signature of the final overrider of `m(τ̄)` in C, `[class.virtual]` ¶2 |
| vdtor(C) | whether the destructor of C is virtual, by its declaration or by a virtual destructor of a base, `[class.dtor]` ¶10 |

The entry init(C) follows `[dcl.init]` ¶8. The expression `new C(ē)` with
ē empty value-initializes the object. That zero-initializes the whole object,
base subobjects included, when C itself has no user-provided constructor. The
implicit constructor then runs the constructors of the bases. Otherwise the
constructor of C default-initializes every field, which leaves its value
indeterminate, `[dcl.init]` ¶7 and ¶12. Core C++ has no `mem-initializer` and no default
member initializer, so only an assignment in a body sets a field.

## Static semantics

The judgments are Γ ⊢_{Δ, F} e : τ, k and Γ ⊢_{Δ, F} c ⊣ Γ′, with 𝒞(P) and
the signatures of Φ(P) fixed. The value category k is `lv` or `pr`. Γ maps
variables to types. F gives the class of `this` and the result type. Δ appears
as an index of the judgment, not as its result. A rule for a labelled node
requires Δ(F, ι) to be the resolution that the rule selects.

```
Γ ⊢_{Δ,F} eᵢ : τᵢ, kᵢ (each i)    viable(f, τ̄, k̄) = {F′}    Δ(F, ι) = F′    result(F′) = τ
──────────────────────────────────────────────────────────────────────────────── (T-Call)
Γ ⊢_{Δ,F} f(ē)^ι : τ, pr
```

The set viable(f, τ̄, k̄) holds the functions named f, declared before the
call, whose parameters accept the arguments. A parameter `τ x` accepts a type
that converts to τ. A parameter `τ& x` accepts an lvalue of type τ,
`[dcl.init.ref]` ¶5. A method call takes the candidates from the first class
of the chain of the static type that declares m, `[class.member.lookup]`. The
value category decides the remaining rules too. The left operand of `=`, the
initializer of `τ& x` and the operand of `return` in a method with result `τ&`
are lvalues. `return;` occurs only when the result type of F is `void`.
`return e` never occurs in a constructor or destructor. The built-in subscript
applies to an operand of type τ* with τ an element type, and to an index of
type `int`. The operands of `=` and every operand that the lvalue-to-rvalue
conversion reads have a type other than a class type. A member access, a
method call, an operator member, `new`, `delete` and a base clause on a class
type κ require complete(κ, F, ι). It holds when the definition of κ, or of its
template, precedes the node in P, or when F is a member of κ. A member, a
constructor or a destructor that the node names is public or a member of the
class of F.

```
Inst(P) defined    wf(P)    Γ_F ⊢_{Δ,F} Φ(P)(F) ⊣ Γ′_F (each F ∈ dom Φ(P))    dom Δ = labels(P)    Φ(P)(main()) has result int
───────────────────────────────────────────────────────────────────────────────────────────────────────── (Prog)
⊢ P ⇒ Δ
```

Here Γ_F binds the parameters of F, and labels(P) is the set of the pairs
(F, ι) of the labels in the bodies of Φ(P). The premise wf(P) collects the
conditions on declarations. Each condition holds for every class and for every
specialization in Inst(P), with the arguments in place of the parameters.

| Condition | Content |
|---|---|
| Names | no two classes, no two fields of a class, no two parameters of a function and no field and method of a class share a name |
| Declarations | every declared class has a definition, and every declared function has exactly one definition with its signature and result type |
| Bases | a base is a class or specialization of P, and the constructor of a base has no parameters, since Core C++ has no `mem-initializer` |
| Fields | no field has type `void`, and no field redeclares a field of a base |
| Objects by pointer | no parameter, variable, field or result by value has a class type, and `auto` never deduces one |
| Overloads | no two function definitions share a signature |
| Access | every constructor and destructor of a base is public |
| Templates | every class template has a specialization in Inst(P) |
| Members | a class has at most one constructor and one destructor. A method marked `override` overrides a virtual method of a base. A method that overrides has the result type of the overridden one, `[class.virtual]` ¶7 |
| Operators | an `operator` member has one parameter and is not `virtual`. A result `τ&` has τ other than `void` |
| Creation | the type of `new τ(ē)` is a class type, and the element type of `new τ[e]()` is `int`, `bool` or a pointer type |
| Array size | no size of `new τ[e]()` is a core constant expression with a negative value |

The judgments are functional in τ, k and Γ′, and each viable set that a rule
accepts has one element. So at most one Δ satisfies ⊢ P ⇒ Δ.

## The static semantic object Δ

Δ maps the pairs (F, ι) to resolutions. A resolution is a signature, a class
or specialization, or an initial value.

| Labelled node | Δ(F, ι) |
|---|---|
| `f(ē)^ι` | the signature `f(τ̄)` of the function selected |
| `e.m(ē)^ι`, virt(S, m(τ̄)) false | `S::m(τ̄)`, with S the class of the chain of the static type that declares m |
| `e.m(ē)^ι`, virt(S, m(τ̄)) true | `virtual S::m(τ̄)`, dispatch on the dynamic type |
| `(e ⊕ e)^ι` | the built-in operator ⊕, `[over.built]`, or `C::operator⊕(τ)` |
| `e[e]^ι` | the built-in subscript, or `C::operator[](τ)` |
| `(new τ(ē))^ι` | the class or specialization created, which τ denotes in F |
| `(new τ[e]())^ι` | the initial value 0, false or null of the element type that τ denotes in F |
| `(delete e)^ι` | the class S of the static type of `*e` |

The mark `virtual` selects dynamic dispatch. Inside the specialization
`Stack<int>`, the resolution of `new Stack<T>(n)` is `Stack<int>`, and that of
`new T[n]()` is 0. `delete[] e` needs no label.

## Dynamic semantics

The dynamic semantics reads 𝒞(P), Φ(P) and Δ, and has these components.

| Component | Contents |
|---|---|
| ρ | the environment, from variables and `this` to locations |
| σ | the memory, from locations to stored values |
| F | the current signature |

A value v is an integer, a boolean, null, the unit value of `void` or a
pointer `ptr ℓ`. A stored value is a value, the indeterminate value ⊥, an
object `obj D₀ D φ ḡ` or an array `arr ℓ̄`. In an object, D₀ is the class of
the complete object, D its current dynamic type, φ ∈ {constructing, live,
destroying} its phase and ḡ its fields with their locations. D differs from
D₀ only while φ is not `live`, `[class.cdtor]` ¶4. A result r is `val v` or `lval ℓ`. The
conversion rd(σ, r) is the lvalue-to-rvalue conversion. It gives `err` when
σ(ℓ) is ⊥, `[dcl.init]` ¶12, and when ℓ lies outside σ.

An outcome o is a result r or `err ε`, with ε the cause of the error. The
control of a command is `normal`, `ret r` or `err ε`. The judgments are
ρ, σ ⊢_{Δ, F} e ⇒ o, σ′ for expressions, ρ, σ ⊢_{Δ, F} c ⇒ o, ρ′, σ′ for
commands, with o a control, and σ ⊢_Δ F(ℓₜ, ā) ⇒ o, σ′ for the invocation of
F on the receiver ℓₜ and the arguments ā. A function has no receiver, written
σ ⊢_Δ F(ā). Each rule that evaluates a subterm has a companion rule that
propagates its `err`. The semantics stays natural semantics. An invocation
nests the derivation of the body, so B has no stack component.

```
Φ(P)(F) = (π̄, υ, c̄)    live(σ, ℓₜ)    bind(ℓₜ, π̄, ā, σ) = (ρ, σ₀, L)    ρ, σ₀ ⊢_{Δ,F} { c̄ } ⇒ ret r, ρ′, σ′
──────────────────────────────────────────────────────────────────────────────────────── (Invoke)
σ ⊢_Δ F(ℓₜ, ā) ⇒ r, σ′ ∖ L

Φ(P)(F) = (π̄, υ, c̄)    live(σ, ℓₜ)    bind(ℓₜ, π̄, ā, σ) = (ρ, σ₀, L)    ρ, σ₀ ⊢_{Δ,F} { c̄ } ⇒ normal, ρ′, σ′    end(F, υ) = o
───────────────────────────────────────────────────────────────────────────────────────────────── (Invoke-End)
σ ⊢_Δ F(ℓₜ, ā) ⇒ o, σ′ ∖ L
```

The premise live(σ, ℓₜ) holds when F has no receiver or σ(ℓₜ) is an object.
Its failure gives `err`, `[basic.life]` ¶6. The set L holds the locations
that bind allocates, and σ′ ∖ L removes them, so a reference to a parameter
by value does not outlive the call, `[basic.stc.auto]` ¶1.

The function bind binds `this` to a fresh location holding `ptr ℓₜ` when a
receiver is present. It binds a parameter `τ& x` to the location of its
argument and a parameter `τ x` to a fresh location holding the value of its
argument. A result `lval ℓ` with ℓ ∈ L thus lies outside σ after the call.
The value end(F, υ) is `val 0` for `main()`, the unit value for
υ = `void` and `err` otherwise. The rule This yields rd(σ, lval ρ(this)).

```
Φ(P)(F) has result void
─────────────────────────────────── (Return-Void)
ρ, σ ⊢_{Δ,F} return ⇒ ret (val unit), ρ, σ

ρ, σ ⊢_{Δ,F} e ⇒ r, σ′    Φ(P)(F) has result τ    rd(σ′, r) = v
─────────────────────────────────────────────────── (Return)
ρ, σ ⊢_{Δ,F} return e ⇒ ret (val v), ρ, σ′

ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ′    Φ(P)(F) has result τ&
──────────────────────────────────────── (Return-Ref)
ρ, σ ⊢_{Δ,F} return e ⇒ ret (lval ℓ), ρ, σ′
```

The rule Return converts its operand before the block exits, so the value
survives the release of the locations of the block. Return-Ref may return the
location of a local or of a parameter by value. A later use of it lies outside
σ and gives `err`.

A method call evaluates the receiver, then the arguments, `[expr.call]` ¶5.
It reads the object only after the arguments, since an argument may end its
lifetime.

```
Δ(F, ι) = virtual S::m(τ̄)    ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ₀    ρ, σ₀ ⊢_{Δ,F} ē ⇒ ā, σ₁    σ₁(ℓ) = obj D₀ D φ ḡ    S ∈ chain(D)    V(D, m(τ̄)) = F′    σ₁ ⊢_Δ F′(ℓ, ā) ⇒ o, σ′
────────────────────────────────────────────────────────────────────────────────────────────────────── (Call-Virtual)
ρ, σ ⊢_{Δ,F} e.m(ē)^ι ⇒ o, σ′

Δ(F, ι) = S::m(τ̄)    ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ₀    ρ, σ₀ ⊢_{Δ,F} ē ⇒ ā, σ₁    σ₁(ℓ) = obj D₀ D φ ḡ    S ∈ chain(D)    σ₁ ⊢_Δ S::m(τ̄)(ℓ, ā) ⇒ o, σ′
────────────────────────────────────────────────────────────────────────────────────────────────── (Call-Static)
ρ, σ ⊢_{Δ,F} e.m(ē)^ι ⇒ o, σ′
```

When σ₁(ℓ) is not an object, both rules give `err`, `[basic.life]` ¶6. When
S ∉ chain(D), the call reaches a part of the object under construction or
destruction that is not yet or no longer there, and both rules give `err`,
`[class.cdtor]` ¶4. The
call `f(ē)^ι` evaluates ē and invokes Δ(F, ι) with no receiver. The operator
and subscript nodes invoke their member like Call-Static, with the left operand
as receiver.

The creation `(new τ(ē))^ι` reads the class D = Δ(F, ι) and evaluates ē. It
allocates the fields of fields(D) holding init(D) and a location ℓ holding
`obj D C₁ constructing ḡ`, with C₁ the root of chain(D). It then invokes the
constructors of chain(D) from the root on the receiver ℓ, the bases without
arguments and D with the values of ē. Before the constructor of a class Cᵢ
runs, the dynamic type of the object becomes Cᵢ, so a virtual call in that
body selects in Cᵢ, `[class.cdtor]` ¶4. A constructor whose receiver lies
outside σ gives `err` by live. After the constructor of D the phase becomes
`live`, `[basic.life]` ¶1. The outcome is `val (ptr ℓ)`.

The rule for `(delete e)^ι` evaluates e. A null pointer gives no effect,
`[expr.delete]` ¶7. A pointer `ptr ℓ` with σ(ℓ) = obj D₀ D φ ḡ reads
S = Δ(F, ι). The outcome is `err` when φ is `destroying`, and when φ is
`constructing` and trivdtor(D₀) fails, `[basic.life]` ¶6. When vdtor(S)
holds, the destructors of chain(D₀) run from D₀ to the root on the receiver
ℓ, with the phase `destroying` and the dynamic type set to each class before
its destructor runs. When it fails, the rule requires D₀ = S, and the outcome
is `err` otherwise, `[expr.delete]` ¶3. The rule then frees ℓ and the
locations of ḡ.

The creation `(new τ[e]())^ι` evaluates e to an integer z. It gives `err` when
z < 0. Otherwise it allocates z locations ℓ̄ holding the value Δ(F, ι), and a
location ℓ holding `arr ℓ̄`, and yields `val (ptr ℓ)`. The built-in subscript
on `ptr ℓ` and the integer i yields `lval ℓᵢ` when 0 ≤ i < z and `err`
otherwise, `[expr.add]` ¶4. `*e` on an array yields its first element, and
`err` when the array is empty. `delete[] e` gives no effect on a null pointer
and frees ℓ̄ and ℓ on an array. `delete` on an array and `delete[]` on an
object give `err`, `[expr.delete]` ¶2, as does a location outside σ.

No dynamic rule has a typing judgment as premise. The dynamic rules read from
𝒞(P) the chains, init, V and vdtor, from Φ(P) the parameters, the result
types and the bodies, and from Δ the resolutions. They read no other type.

The rule for programs follows.

```
⊢ P ⇒ Δ    ∅ ⊢_Δ main() ⇒ o, σ
─────────────────────────────── (Run)
⊢ P ⇓ o
```

A program without a derivation of ⊢ P ⇒ Δ has no derivation of ⊢ P ⇓ o. The
exit code is v modulo 256 for `val v`, 134 for `err ε` and 1 for a static
error. A divergent program has no derivation, a limitation of natural
semantics. Type soundness is stated on the evaluator, which runs on fuel. The
evaluator reports `stuck` when no rule applies to a configuration. For every P
with ⊢ P ⇒ Δ and every fuel, the evaluator yields a value, `err` or the
exhaustion of the fuel, never `stuck`. The evaluator and the type checker are
proved sound and complete with respect to the relations.

## Trace in the source form

`bin/corecpp trace` prints the derivation in the source form of the program,
never in B. The transformation therefore records the origin of every node it
builds. Each node of the image of a rule of the transformation carries the
source term it replaces and its role in that image. Every other node carries
none. The printer ignores the labels.

| Source | Nodes with an origin | Rule printed |
|---|---|---|
| `if (e) { c̄ }` | the `else { }` | If, with no `else` printed |
| `for (c₀; e; cₛ) { c̄ }` | the outer block, the `while`, the inner block | For‑Init over c₀ and the loop, For‑True over e, c̄, cₛ and the loop, For‑False over e |
| `e->g`, `e->m(ē)` | the dereference | Arrow, ArrowCall, with e and ē as premises |
| g, m(ē) in a member body | the dereference and `this` | MemberField with no premise, MemberCall with ē as premises |
| C written unqualified | the qualified name | the name as written |

The loop prints as `for (; e; cₛ) { c̄ }`, a C++17 statement. The printed rules
are admissible in the dynamic semantics of B. Each follows by induction on the
derivation of its image, the loop by induction on the derivation of the
`while`. The third pull request proves them.

## Testing the transformation

The test with `g++` compiles the source and the printed image of every example
that the extended grammar parses and compares the exit codes. The examples of
the library stay outside the test until the third pull request rewrites or
removes them. A directory of programs that `g++` rejects holds
one program for each failure of the transformation and for each decision of
the table of language decisions that rejects. The test requires that Core C++
rejects each of them.

## Pull requests

The relations come first in each semantic pull request, one inductive
proposition per judgment and one constructor per rule. The type checker and
the evaluator follow as their interpreters. The blueprint chapters are
rewritten with them.

1. The transformation. The extended grammar, the abstract syntax of Core C++
   and of B, a new lexer and parser, `CoreCpp/Transform.lean`, the origins,
   the printer of the image and the tests with `g++`. A mode
   `bin/corecpp bare` prints the image.
2. The static semantics. Inst(P), 𝒞(P), Φ(P), the judgment ⊢ P ⇒ Δ in
   `CoreCpp/Bare/Static.lean`, the type checker as its interpreter, which
   computes Δ, and the static rules of the blueprint. `check` runs the new
   type checker.
3. The dynamic semantics. The rule Run and the dynamic judgments in
   `CoreCpp/Bare/Dynamic.lean`, the evaluator as its interpreter, the
   admissible rules of the trace and the dynamic rules of the blueprint.
   `run` and `trace` run the new evaluator. The examples that use the library
   leave `examples/`, and those of `std::vector` return written with arrays.
   The current modules leave the code.

The design of the modules, and with it `std::vector`, `std::function`,
lambdas and `assert`, is outside this note.
