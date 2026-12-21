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
   and partially qualified name by the lookup of C++17, and it gives a label ι
   to every node whose evaluation depends on a resolution by the static
   semantics. It uses no typing judgment. It is a partial function, and its
   failure is a static error.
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
undefined. Whenever the compiler or interpreter reports a static error or
runtime `err`, the diagnostic explains the problem carefully, stating whether
C++17 accepts the program (or leaves its behaviour undefined) and why Core C++
rejects it or traps it.

| Item | Decision | N4659 |
|---|---|---|
| Library | Core C++ has no library. `std::vector`, `std::function`, lambdas and `assert` leave the language until the design of the modules | |
| Arrays | `new τ[e]()`, `e[e]` and `delete[] e` replace `std::vector`. The element type is `int`, `bool` or a pointer type | `[expr.new]`, `[expr.sub]`, `[expr.delete]` |
| Void | `void` occurs only as the result type of a function or method, never as a variable, parameter, field, reference target, template argument or pointee | |
| Namespaces | a namespace holds classes, class templates and namespaces, never a function, as the grammar requires. A namespace may be reopened | `[basic.namespace]`, `[namespace.def]` ¶2 |
| Declaration before use | a function, class or class template is visible from its declaration on. `τ f(π̄);` and `class C;` declare ahead of the definition | `[basic.scope.pdecl]` ¶1, ¶7, `[basic.lookup.unqual]` ¶4, ¶5, ¶6 |
| Unqualified lookup | the innermost scope that declares the name decides, whatever the kind of entity | `[basic.lookup.unqual]` ¶1 |
| Point of declaration | a variable is in scope in its own initializer, and an unqualified occurrence of it there is rejected | `[basic.scope.pdecl]` ¶1 |
| Member lookup | lookup stops at the first class of the chain that declares the name, so a member hides the members of one name in the bases | `[class.member.lookup]` |
| Dependent base | unqualified lookup in a class template skips a base that depends on a type parameter | `[temp.dep]` ¶3 |
| Name of a `for` | the body may not redeclare a name of the `init-statement` at its outermost level | `[stmt.for]` ¶1, `[basic.scope.block]` |
| Overloading | a call is accepted only when exactly one candidate is viable, so `[over.match]` selects it without a ranking of conversion sequences | `[over.match.viable]` |
| Signatures | the parameter-type-list identifies a function, so `f(int)` and `f(int&)` are distinct | `[defns.signature]` |
| Reference binding | a reference `τ&` binds only to an lvalue of exact type τ, with no derived-to-base reference binding | `[dcl.init.ref]` ¶5 |
| Null pointer conversion | only `nullptr` converts to a pointer type, never the integer literal `0` | `[conv.ptr]` ¶1 |
| Covariant returns | an overriding method has the exact result type of the overridden one, with no covariant return types | `[class.virtual]` ¶7 |
| Main | `main()` returns `int`, is never overloaded and is never called | `[basic.start.main]` ¶2, ¶3, ¶5 |
| Arithmetic | `int` is 32 bit two's complement. Signed overflow and division or remainder by zero give `err` | `[expr]` ¶4, `[expr.mul]` ¶4 |
| Evaluation order | assignment evaluates right before left, calls evaluate the receiver before the arguments, subscript evaluates left before right, and every unspecified order evaluates left to right | `[expr.ass]` ¶1, `[expr.call]` ¶5, `[expr.sub]` ¶1 |
| Indeterminate fields | an object of a class with a user-provided constructor starts with indeterminate fields, and reading one gives `err` | `[dcl.init]` ¶7, ¶8, ¶12 |
| Complete types | member access, a method call, an operator member, `new`, `delete`, a base clause and a derived-to-base pointer conversion need the definition of the class before them, or lie in a member body of that class | `[basic.def.odr]` ¶5, `[class.mem]` ¶6, `[conv.ptr]` ¶3 |
| Access | a private member, constructor or destructor is accessible only in the member bodies of its class | `[class.access]` ¶1, `[class.access.virt]` ¶1 |
| Virtual operators | an `operator` member is never `virtual` | |
| Pointer comparison | `<`, `<=`, `>` and `>=` apply to `int` only, since their result on unrelated pointers is unspecified | `[expr.rel]` ¶4, ¶5 |
| Unused templates | a class template with no specialization in the program is rejected | `[temp.res]` ¶8 |
| Deletion in a constructor or destructor | `delete` of an object that is not `live`, whether under construction or under destruction, gives `err` | `[basic.life]` ¶1, ¶6, `[expr.delete]` ¶2 |
| Access in a constructor or destructor | a virtual call inside a constructor or destructor of C selects the overrider in C, and access to a member outside the chain of C gives `err` | `[class.cdtor]` ¶3, ¶4 |
| Object lifetime | a method call, member access or reference binding on an object whose lifetime has ended gives `err` | `[basic.life]` ¶6, ¶7 |
| End of a body | control that reaches the end of `main` returns 0. In a `void` function, constructor or destructor it returns normally. In any other function it gives `err` | `[basic.start.main]` ¶5, `[stmt.return]` ¶2 |
| Instantiation | every member of every specialization is checked, and the dependency chain of instantiations that any specialization starts has length at most 32 | `[temp.inst]`, Annex B `[implimits]` |

Objects stay off the stack. No parameter, variable, field or result by value
has a class type, and `auto` deduces only `int`, `bool` or a pointer type
(never `void`, a class type or `nullptr_t`). Every object is created with
`new`, as the language decisions of Core C++ state.

Outside class templates, argument-dependent lookup, `[basic.lookup.argdep]`,
adds no candidate because every function lives in the global namespace and the
associated namespaces of a class hold none. Inside a class template, Core C++
resolves unqualified calls at the template definition point only and omits
argument-dependent lookup at the point of instantiation, `[temp.dep.res]` ¶1,
rejecting calls to global functions declared after the template.

The implicit conversions of Core C++ are the lvalue-to-rvalue conversion
`[conv.lval]`, the null pointer conversion from `nullptr` `[conv.ptr]` ¶1 and
the derived-to-base pointer conversion `[conv.ptr]` ¶3. Core C++ has no
conversion between `int` and `bool`, and no `void*` pointer conversion.

C++17 instantiates a member definition only when the program requires it,
`[temp.inst]` ¶1 to ¶3. Core C++ checks every member eagerly. The chain length
bound is a choice of Core C++, which Annex B permits. `[implimits]` recommends
at least 1024 and bounds depth only. The eager closure rejects
`template <typename T> class A { public: A<T*>* next; };` with any
specialization, which `g++` accepts, since `A<int>` mentions `A<int*>`, then
`A<int**>`, without end.

`[expr.new]` ¶7 makes a new-expression ill-formed when its size is a core
constant expression with a negative value. Otherwise a negative size throws
`std::bad_array_new_length`. The static semantics evaluates every size that
is a core constant expression by `[expr.const]` ¶2 and rejects a negative
value. Any other negative size gives `err`, since Core C++ has no exceptions
and the program ends as `std::terminate` ends it. Every other `err` stands
for undefined behaviour.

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
| Tr‑Class | a class or template name C, unqualified or partially qualified `M̄::C`, or an injected-class-name | `::N̄::C` or `::N̄::C<T̄>`, qualified from the global namespace | `[basic.lookup.qual]`, `[namespace.qual]`, `[temp.local]` ¶1 |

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

Tr‑Local, Tr‑Member, Tr‑Function and Tr‑Class apply C++17 lookup. Unqualified
lookup searches the block scopes from the innermost, then, in a member body of
C, the class scopes of the chain of C from C to the root, then, in a class
template, the template parameter scope, then the enclosing namespace scopes up
to the global one. The class scope of C holds its members and its
injected-class-name, `[class]` ¶2 and `[temp.local]` ¶1. A template parameter
found in template parameter scope stays T. An unqualified injected-class-name of a class template `C<T₁, …, Tₖ>` without
template arguments expands to `::N̄::C<T₁, …, Tₖ>` (and with template arguments
`τ̄`, to `::N̄::C<τ̄>`). An inherited injected-class-name of a non-dependent base
without template arguments expands to the global qualification of that base
(and with template arguments `τ̄`, when that base is a specialization of
template B, to `::N̄::B<τ̄>`). A partially qualified
name `M₁::…::Mⱼ::C` resolves `M₁` in the enclosing namespace scopes and then
each step inside the previous namespace, yielding `::N̄::M₁::…::Mⱼ::C`. A
globally qualified name `::N̄::C` checks the chain from the global namespace.
Template arguments `τ̄` inside `C<τ̄>` are transformed recursively.

The first scope that declares the name ends unqualified lookup, whatever
entity the name denotes, `[basic.lookup.unqual]` ¶1. A field g of the chain
then hides a function g. A local variable comes into scope just after its
declarator and before its initializer, `[basic.scope.pdecl]` ¶1. A function,
class or class template comes into scope at its first declaration, with a
class name entering scope right after its identifier in the class head,
`[basic.scope.pdecl]` ¶7. Inside a member body the whole class is in scope,
since a member body is a complete-class context, `[class.mem]` ¶6.

To compute the chain of a class during transformation, a base that names a
non-dependent template specialization `B<τ̄>` substitutes `τ̄` into the base
clause of template B and continues up the chain. In a class template the chain
stops before the first base that depends on an enclosing type parameter,
`[temp.dep]` ¶3.

A name in a call `x(ē)` whose lookup ends in a block scope or at a field is a
static error, since Core C++ has no function objects. The image qualifies
every class name from the global namespace, so the image means what the
source means in every namespace. A leading `::` keeps a namespace nested in
the current one from capturing the qualification. Functions need no
qualification, since all of them live in the global namespace.

The transformation fails in these cases, each a static error with the exit
code of a type error.

1. Lookup does not find a name, finds a function, class or class template used
   before its declaration, finds a namespace where a type is required or a
   type where a namespace is required, uses a class template without template
   arguments outside its own scope, applies template arguments to a
   non-template class, or passes the wrong number of template arguments.
2. A call names a variable or a field, a non-call identifier names a function
   or a method, or `this` occurs outside a member body.
3. A local variable occurs by unqualified lookup in its own initializer.
4. A class or non-dependent base chain is cyclic, exceeds length 32, or names
   an undefined or only forward-declared base.
5. The body of a `for` redeclares a name of its `init-statement` at its
   outermost level.
6. A block declares one name twice.
7. The outermost block of a body redeclares a parameter,
   `[basic.scope.block]` ¶2.
8. Two template parameters of a class template share a name, or a template
   parameter has the name of its class template, `[temp.local]` ¶6.
9. A constructor or destructor name differs from the enclosing class name.

Every condition is syntactic. The chain of a class is defined once the bases
are known to be defined, acyclic and bounded.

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
and ē is e₁, …, eⱼ. When N̄ is empty, `::N̄::C` denotes `::C`. A label ι is a
natural number. The transformation assigns the labels in preorder, so they are
distinct in P.

```
τ  ::= β | κ | T | τ*                type
β  ::= int | bool | void             basic type
κ  ::= ::N̄::C | ::N̄::C<τ̄>            class type, qualified from the global namespace
υ  ::= τ | τ&                        value or reference type (parameter or method result)

e  ::= z | b | nullptr | x | this    z an integer literal, b a boolean literal
     | ⊖ e                           ⊖ ∈ {!, -}
     | (e ⊕ e)^ι                     ⊕ ∈ {+, -, *, /, %, ==, !=, <, <=, >, >=}
     | e && e  |  e || e
     | (e ? e : e)^ι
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
P  ::= d̄                              program
```

Only a method returns a reference. A function returns by value. Visibility,
`virtual` and `override` stay, since the static semantics needs them. In the
concrete syntax a member takes its visibility from the section `public:` or
`private:` that contains it, and a member before any section is private. In B
every member carries it. The type `nullptr_t` of `nullptr` belongs to the
static semantics only and never types a variable in Γ. `this` is a prvalue,
`[expr.prim.this]`.

Compared with the abstract syntax of Core C++, B has no `for`, no `->`, no
`if` without `else` and no unqualified or partially qualified class name. The
grammar of Core C++ gains `new τ[e]()`, `delete[] e`, pointer types `{ "*" }`
over basic and class types, `class C;`, `τ f(π̄);` and class names qualified
from the global namespace with a leading `::`. It loses lambdas, function
types in template arguments, the call of a function object, the declarations
of the library and the function inside a namespace.

## Signatures

C++17 identifies a function by its signature. For a function,
`[defns.signature]` defines it as the name, the parameter-type-list and the
enclosing namespace. For a member function, `[defns.signature.member]` adds
the class, the cv-qualifiers and the ref-qualifier. Core C++ has no
cv-qualifiers and no ref-qualifiers. A parameter-type-list is a sequence ῡ,
keeping `τ` and `τ&` distinct, so `f(int)` and `f(int&)` differ. The
metavariable F ranges over signatures, `f(int, ::Node*)` and
`::Stack<int>::push(int)`. Constructors and destructors have no names,
`[class.ctor]` ¶1 and `[class.dtor]` ¶1. This note writes `C::C(ῡ)` and
`C::~C()` for them, as keys and not as signatures of the standard.

The current signature F of a judgment names the function, method, constructor
or destructor whose body contains the term. A member of a class template
specialization has its own signature. `::Stack<int>::push(int)` differs from
`::Stack<bool>::push(bool)`, although both bodies come from one template body.
One label ι of a template body thus has one resolution per specialization, and
Δ keys every resolution by the pair (F, ι).

## Functions of the program

Three functions of P precede both semantics. Each is defined on the
transformed program and uses no typing judgment.

| Function | Value |
|---|---|
| Inst(P) | the class template specializations of P |
| 𝒞(P) | the class table, with every class and specialization, its base, fields with their types and declaring classes, methods, constructor, destructor, `virtual` and visibility |
| Φ(P) | the map from F to the parameters, the result type and the body of F |

Inst(P) is the least set that contains every `C<τ̄>` mentioned outside a
template (including nested inside template arguments) and is closed under the
specializations that the declaration of a specialization mentions, with τ̄ for
the parameters. The declaration covers its base, the types of its fields, its
signatures and its member bodies. Inst(P) is undefined when a template
application names a non-template class or gives the wrong number of arguments,
or when the dependency chain of instantiations that any specialization starts
exceeds length 32. When Inst(P) is undefined, P has no derivation of ⊢ P ⇒ Δ.

Φ(P) has one entry for every function definition and for every method,
constructor and destructor of a class or specialization, and none for a class
template. A class without a declared constructor has the implicit default
constructor, `public`, with no parameters and an empty body, `[class.ctor]`
¶4. A class without a declared destructor has the implicit one, `public`, with
an empty body, `[class.dtor]` ¶4. The result type of a constructor and of a
destructor is `void` in Φ(P).

𝒞(P) determines these entries for every class or specialization C.

| Entry | Value |
|---|---|
| chain(C) | C and its bases, up to the root |
| fields(C) | the fields of the chain, each with its type and declaring class |
| init(C) | 0, false or null for each field of the chain when C has no user-provided constructor, and ⊥ for each field otherwise |
| virt(C, m(ῡ)) | whether `m(ῡ)` is virtual in C, by its declaration or by overriding a virtual method of a base, `[class.virtual]` ¶2 |
| V(C, m(ῡ)) | the signature of the final overrider of `m(ῡ)` in C, `[class.virtual]` ¶2 |
| vdtor(C) | whether the destructor of C is virtual, by its declaration or by a virtual destructor of a base, `[class.dtor]` ¶10 |

The entry init(C) follows `[dcl.init]` ¶8. The expression `new C(ē)` with
ē empty value-initializes the object. That zero-initializes the whole object,
base subobjects included, when C itself has no user-provided constructor. The
implicit constructor then runs the constructors of the bases. Otherwise the
constructor of C default-initializes every field, which leaves its value
indeterminate, `[dcl.init]` ¶7 and ¶12. Core C++ has no `mem-initializer` and
no default member initializer, so only an assignment in a body sets a field.

## Static semantics

The judgments are Γ ⊢_{Δ, F} e : τ, k and Γ ⊢_{Δ, F} c ⊣ Γ′, with 𝒞(P) and
the signatures of Φ(P) fixed. The value category k is `lv` or `pr`. Γ maps
variables to their non-`void`, non-`nullptr_t` types (a reference `τ& x` maps
x to τ, matching `[expr]` ¶5). F gives the class of `this`, the result type
and the declaration position in P (for a member of a template specialization,
the position of its class template). Δ appears as an index of the judgment,
not as its result. A rule for a labelled node requires Δ(F, ι) to be the
resolution that the rule selects.

```
Γ ⊢_{Δ,F} eᵢ : τᵢ, kᵢ (each i)    viable_F(f, τ̄, k̄) = {F′}    Δ(F, ι) = F′    result(F′) = τ
─────────────────────────────────────────────────────────────────────────────────────── (T-Call)
Γ ⊢_{Δ,F} f(ē)^ι : τ, pr
```

The set viable_F(f, τ̄, k̄) holds the functions named f, declared before or at
the declaration position of F, whose parameters accept the arguments (and
never `main`, `[basic.start.main]` ¶3). A parameter `τ x` accepts an argument
that converts to τ via lvalue-to-rvalue, `nullptr` conversion or derived-to-base
pointer conversion. A parameter `τ& x` accepts an lvalue of exact type τ,
`[dcl.init.ref]` ¶5. A method call `e.m(ē)^ι` takes its candidates from the
first class S of the chain of the static type of e that declares m,
`[class.member.lookup]`, selects the unique viable overload `S::m(ῡ)`, and
yields `τ, pr` when its result is τ or `τ, lv` when its result is `τ&`.

Completeness is given by complete(κ, pos). It holds when the definition of κ,
or of its template, precedes pos in P, or when pos lies in a member body of κ,
`[class.mem]` ¶6. Requiring complete(κ, pos) inside a template body against
the template's position is stricter than C++17 when κ is defined between the
template and its instantiation. A member access `e.g`, a method call
`e.m(ē)^ι`, an operator member `(e₁ ⊕ e₂)^ι` or `e₁[e₂]^ι`, `new κ(ē)`,
`delete e`, a base clause and a derived-to-base pointer conversion from `κ*`
require complete(κ, pos). A member, constructor or destructor named by a node
must be `public` or a member of the class of F.

The remaining expression and command typing rules follow.

1. **Literals and `this`**. An integer literal z satisfies `0 ≤ z ≤ 2³¹ - 1`
   and has type `int, pr`. A boolean literal has type `bool, pr`. `nullptr`
   has type `nullptr_t, pr`. `this` has type `C*, pr` inside a member of C.
2. **Unary operators, dereference and field access**. `-e` converts e to `int`
   and yields `int, pr`. `!e` converts e to `bool` and yields `bool, pr`. `*e`
   requires e to have type `τ*` (with τ a class or element type) and yields
   `τ, lv`. `e.g` requires e to have complete class type κ, finds g in the
   first class S of `chain(κ)` declaring a member named g,
   `[class.member.lookup]`, checks that g is an accessible field of type τ,
   and yields `τ, lv`.
3. **Binary operators `(e₁ ⊕ e₂)^ι`**. When e₁ has class type κ, member lookup
   in `chain(κ)` selects the unique viable overload `S::operator⊕(υ)` in the
   first class S declaring `operator⊕`, yielding `τ, pr` when its result is τ
   or `τ, lv` when its result is `τ&`. Otherwise ⊕ is built in, `[over.built]`. `+`, `-`, `*`, `/` and `%`
   require two `int` operands and yield `int, pr`. `<`, `<=`, `>` and `>=`
   require two `int` operands and yield `bool, pr`. `==` and `!=` accept two
   `int` operands, two `bool` operands, two `nullptr_t` operands, or two
   pointer or `nullptr_t` operands that admit a composite pointer type `τ*`
   (either equal pointer types, one pointer and `nullptr_t`, or `D*` and `B*`
   with `B ∈ chain(D)` and complete(D, pos)), yielding `bool, pr`, `[expr.eq]`
   ¶2.
4. **Logical operators**. `e₁ && e₂` and `e₁ || e₂` convert both operands to
   `bool` and yield `bool, pr`.
5. **Conditional `(e₁ ? e₂ : e₃)^ι`**. e₁ converts to `bool`. When e₂ and e₃
   both have type `void`, the result is `void, pr`. When both are lvalues of
   the same type τ (class type included), the result is `τ, lv`, `[expr.cond]`
   ¶4. Otherwise both convert to a unique common non-class type (identical
   basic type, `nullptr_t`, or composite pointer type `τ*`, `[expr.cond]` ¶7),
   yielding that type and `pr`. In every case Δ(F, ι) records the resulting
   value category `lv` or `pr`.
6. **Subscript `e₁[e₂]^ι`**. When e₁ has class type κ, member lookup in
   `chain(κ)` selects the unique viable overload `S::operator[](υ)`, yielding
   `τ, pr` when its result is τ or `τ, lv` when its result is `τ&`. Otherwise
   e₁ has type `τ*` with τ an element type (`int`, `bool` or a pointer
   type) and e₂ converts to `int`, yielding `τ, lv`.
7. **Commands, assignment and local declarations**. A block `{ c̄ }` checks c̄
   in sequence and restores Γ on exit. `if (e) { c̄₁ } else { c̄₂ }` and
   `while (e) { c̄ }` convert e to `bool` and check each branch. `e;` checks e
   of any type. `e₁ = e₂` requires e₁ to be an lvalue of non-class type τ and
   e₂ to convert to τ. `τ x = e` requires τ to be `int`, `bool` or a pointer
   type and e to convert to τ. `τ& x = e` requires `τ ≠ void` and e to be an
   lvalue of exact type τ. `auto x = e` requires e to have type `int`, `bool`
   or a pointer type (never `void`, a class type or `nullptr_t`) and binds x
   to that type.
8. **Return**. `return;` requires F to have result type `void` (including
   constructors and destructors). `return e;` requires F to have result τ
   (`τ ≠ void`) with e converting to τ, or result `τ&` with e an lvalue of
   exact type τ, or F to be a non-constructor, non-destructor `void` function
   or method with e of type `void`, `[stmt.return]` ¶2.
9. **Creation and deletion**. `(new τ(ē))^ι` requires τ (after specialization
   substitution) to be a complete class κ with accessible constructor accepting
   ē, yielding `κ*, pr`. `(new τ[e]())^ι` requires τ to be an element type, e
   to convert to `int`, and `constEval(e)` not to yield a negative integer,
   yielding `τ*, pr`. `(delete e)^ι` requires e to have type `κ*` (never
   `nullptr_t` or an element pointer) with complete(κ, pos) and accessible
   destructor, `[expr.delete]` ¶1, ¶5, ¶10. `delete[] e` requires e to have type
   `τ*` with τ an element type (never `nullptr_t` or `κ*`).

The partial function `constEval(e)` evaluates core constant expressions of B
following `[expr.const]` ¶2. It folds integer, boolean and `nullptr` literals,
built-in unary and binary operators, and short-circuit `&&`, `||` and `?:`
(evaluating only the taken branch). It is undefined on any variable, `this`,
call, dereference, member access, subscript, `new`, overloaded operator,
signed integer overflow, or division or remainder by zero.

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
| Names | no two class definitions or class templates share a qualified name `::N̄::C`, no class and namespace share a qualified name, no namespace and function share a name in the global namespace, no two fields of a class share a name, no two parameters of a function, method or constructor share a name, and no field and method of a class share a name |
| Declarations | every forward-declared class has exactly one definition, every forward-declared function has one definition matching its signature and result type, and repeated forward declarations agree on result type |
| Main | `main()` is defined with result `int` and `main` is not overloaded |
| Void | `void` occurs only as the result type of a function or method, never as a field, parameter, local variable, reference target, template argument or pointee |
| Bases | a base is a class or specialization of P, complete at the derived class, and the constructor of a base has no parameters, since Core C++ has no `mem-initializer` |
| Fields | no field redeclares a field of a base |
| Objects by pointer | no parameter, variable, field or result by value has a class type, and `auto` never deduces one |
| Overloads | no two function definitions share a signature `f(ῡ)`, and no two methods of one class or specialization share a signature `C::m(ῡ)` |
| Access | every constructor and destructor of a base is `public` |
| Templates | every class template has at least one specialization in Inst(P) |
| Members | a class has at most one constructor and one destructor. A method marked `override` overrides a virtual method of a base. A method that overrides has the exact result type of the overridden one, `[class.virtual]` ¶7 |
| Operators | an `operator` member has one parameter and is not `virtual` |
| Creation | the type of `new τ(ē)` is a class type, and the element type of `new τ[e]()` is `int`, `bool` or a pointer type |
| Array size | no size e of `new τ[e]()` has `constEval(e)` equal to a negative integer |

The judgments are functional in τ, k and Γ′, and each viable set that a rule
accepts has one element. Built-in operators and operator members have disjoint
operand types. So at most one Δ satisfies ⊢ P ⇒ Δ.

### Static correctness diagram

Every arrow connecting surface Core C++ (`CoreCpp.Check.check`,
`CoreCpp.Static.ProgCheck`) and Bare Core C++ (`CoreCpp.Bare.Check.check`,
`CoreCpp.Bare.Static.ProgCheck`) is formalized explicitly in
`CoreCpp/CheckCorrect.lean` and `CoreCpp/Bare/CheckCorrect.lean`.

```text
                           CoreCpp.Program (P)
                      /                           \
    Transform.transform                             Transform.transform
    (check_eq_transform_bind)                       (progCheck_iff_transform)
            |                                               |
            v                                               v
      Bare.Program (P')                               Bare.Program (P')
            |                                               |
     Bare.Check.check                              Bare.Static.ProgCheck
            |                                               |
            v                                               v
         .ok Δ  <==== Bare.CheckCorrect.complete =====  ⊢_B P' ⇒ Δ
         .ok Δ  ===== Bare.CheckCorrect.sound =======>  ⊢_B P' ⇒ Δ
            |                                               |
      (lift by Transform)                             (rule Core-Prog)
            |                                               |
            v                                               v
         .ok Δ  <========= check_complete ============   ⊢ P ⇒ Δ
         .ok Δ  ========== check_sound ==============>   ⊢ P ⇒ Δ
                <========= check_iff_progCheck ======>
                                    |
                          progCheck_det
                   (⊢ P ⇒ Δ₁ ∧ ⊢ P ⇒ Δ₂ ⇒ Δ₁ = Δ₂)
```

| Arrow | Lean theorem | Module |
|---|---|---|
| Left decomposition | `check_eq_transform_bind` | `CoreCpp/CheckCorrect.lean` |
| Right decomposition | `progCheck_iff_transform` | `CoreCpp/CheckCorrect.lean` |
| Bare soundness | `CoreCpp.Bare.CheckCorrect.sound` (`Bare.CheckSound.check_sound`) | `CoreCpp/Bare/CheckCorrect.lean` |
| Bare completeness | `CoreCpp.Bare.CheckCorrect.complete` (`Bare.CheckComplete.check_complete`) | `CoreCpp/Bare/CheckCorrect.lean` |
| Bare determinism | `CoreCpp.Bare.CheckCorrect.det` (`Bare.StaticDeterminism.progCheck_det`) | `CoreCpp/Bare/CheckCorrect.lean` |
| Bare equivalence | `CoreCpp.Bare.CheckCorrect.check_iff_progCheck` | `CoreCpp/Bare/CheckCorrect.lean` |
| Core soundness | `CoreCpp.CheckCorrect.sound` (`CoreCpp.CheckSound.check_sound`) | `CoreCpp/CheckCorrect.lean` |
| Core completeness | `CoreCpp.CheckCorrect.complete` (`CoreCpp.CheckComplete.check_complete`) | `CoreCpp/CheckCorrect.lean` |
| Core determinism | `CoreCpp.CheckCorrect.det` (`CoreCpp.StaticDeterminism.progCheck_det`) | `CoreCpp/CheckCorrect.lean` |
| Core equivalence | `CoreCpp.CheckCorrect.check_iff_progCheck`, `check_isOk_iff`, `check_error_iff` | `CoreCpp/CheckCorrect.lean` |

## The static semantic object Δ

Δ maps the pairs (F, ι) to resolutions. A resolution is a signature, a class
or specialization, a built-in operator, a value category or an initial value.

| Labelled node | Δ(F, ι) |
|---|---|
| `f(ē)^ι` | the signature `f(ῡ)` of the function selected |
| `e.m(ē)^ι`, virt(S, m(ῡ)) false | `S::m(ῡ)`, with S the first class of the chain of the static type that declares m |
| `e.m(ē)^ι`, virt(S, m(ῡ)) true | `virtual S::m(ῡ)`, dispatch on the dynamic type |
| `(e ⊕ e)^ι` | the built-in operator ⊕, `[over.built]`, or `S::operator⊕(υ)` |
| `e[e]^ι` | the built-in subscript, or `S::operator[](υ)` |
| `(e ? e : e)^ι` | the value category `lv` or `pr` of the conditional |
| `(new τ(ē))^ι` | the class or specialization created, which τ denotes in F |
| `(new τ[e]())^ι` | the initial value 0, false or null of the element type that τ denotes in F |
| `(delete e)^ι` | the class S of the static type of `*e` |

The mark `virtual` selects dynamic dispatch. Inside the specialization
`::Stack<int>`, the resolution of `new ::Stack<T>(n)` is `::Stack<int>`, and
that of `new T[n]()` is 0. `delete[] e` needs no label.

## Dynamic semantics

The dynamic semantics reads 𝒞(P), Φ(P) and Δ, and has these components.

| Component | Contents |
|---|---|
| ρ | the environment, from variables and `this` to locations |
| σ | the memory, from locations to stored values |
| F | the current signature |

A value v is a 32 bit signed integer, a boolean, null, the unit value of
`void` or a pointer `ptr ℓ`. A stored value is a value, the indeterminate
value ⊥, an object `obj D₀ D φ ḡ` or an array `arr ℓ̄`. In an object, D₀ is the
class of the complete object, D its current dynamic type, φ ∈ {constructing,
live, destroying} its phase and ḡ its fields with their locations. D differs
from D₀ only while φ is not `live`, `[class.cdtor]` ¶4. A result r is `val v`
or `lval ℓ`. The conversion rd(σ, r) is the lvalue-to-rvalue conversion. It
yields v for `val v`, and σ(ℓ) for `lval ℓ` when σ(ℓ) is a value, giving `err`
when σ(ℓ) is ⊥, `[dcl.init]` ¶12, or ℓ lies outside σ.

An outcome o is a result r or `err ε`, with ε the cause of the error. The
control of a command is `normal`, `ret r` or `err ε`. The judgments are
ρ, σ ⊢_{Δ, F} e ⇒ o, σ′ for expressions, ρ, σ ⊢_{Δ, F} ē : π̄ ⇒ ā, σ′ for
argument lists against parameter lists π̄, ρ, σ ⊢_{Δ, F} c ⇒ o, ρ′, σ′ for
commands with o a control, and σ ⊢_Δ F(ℓₜ, ā) ⇒ o, σ′ for the invocation of F
on the receiver ℓₜ and the arguments ā. A function has no receiver, written
σ ⊢_Δ F(ā). Each rule that evaluates a subterm has a companion rule that
propagates its `err`. The semantics stays natural semantics. An invocation
nests the derivation of the body, so B has no stack component.

Argument evaluation ρ, σ ⊢_{Δ, F} ē : π̄ ⇒ ā, σ′ evaluates each eᵢ left to
right. When πᵢ is `τ x`, it converts the result immediately by rd to `val vᵢ`
before evaluating e_{i+1}. When πᵢ is `τ& x`, it checks `ℓᵢ ∈ dom σ` on the
result `lval ℓᵢ`, `[basic.life]` ¶7, giving `err` otherwise. Because every
overrider has the exact parameter-type-list of the overridden method, the
static signature in Δ fixes the parameter modes before dispatch.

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
receiver is present. It binds a parameter `τ& x` to the location `ℓᵢ` of its
argument `lval ℓᵢ` and a parameter `τ x` to a fresh location holding the value
`vᵢ` of its argument `val vᵢ`. A result `lval ℓ` with ℓ ∈ L thus lies outside
σ after the call. The value end(F, υ) is `val 0` for `main()`, `val unit` for
υ = `void` and `err` otherwise. A literal z, b or `nullptr` yields `val z`,
`val b` or `val null`. A variable x yields `lval ρ(x)`. The rule This yields
rd(σ, lval ρ(this)).

A block `{ c̄ }` evaluates its commands sequentially, recording the set L_blk
of locations freshly allocated by its value declarations `τ x = e` and
`auto x = e`. A reference declaration `τ& x = e` evaluates e to `lval ℓ`,
checks `ℓ ∈ dom σ`, `[basic.life]` ¶7, and binds x to ℓ without adding ℓ to
L_blk. On `normal` or `ret r`, block exit removes L_blk from σ,
`[basic.stc.auto]` ¶1, and restores the enclosing ρ.

An expression statement `e;` evaluates e and discards its result without
applying rd, yielding `normal`. `if (e) { c̄₁ } else { c̄₂ }` evaluates e and
converts it by rd to a boolean, then runs `{ c̄₁ }` on `true` or `{ c̄₂ }` on
`false`. `while (e) { c̄ }` evaluates e and converts it by rd to a boolean,
yielding `normal` on `false`, or running `{ c̄ }` on `true` and repeating on
`normal` (propagating `ret r` or `err ε`).

Assignment `e₁ = e₂` evaluates e₂ first and converts its result by rd to v,
`[expr.ass]` ¶1, then evaluates e₁ to `lval ℓ`, checks that ℓ ∈ dom σ holds
with σ(ℓ) a value or ⊥, and writes σ[ℓ ↦ v]. Writing outside σ gives `err`.

Built-in unary and binary operators convert their operands by rd (left before
right). Arithmetic operators check 32 bit signed range `[-2³¹, 2³¹ - 1]` on
`+`, `-`, `*`, unary `-`, `/` and `%`, and non-zero divisor on `/` and `%`,
giving `err` on failure, `[expr]` ¶4 and `[expr.mul]` ¶4. Built-in `==` and
`!=` compare values directly, with `null` equal to `null`, `ptr ℓ` unequal to
`null`, and `ptr ℓ₁` equal to `ptr ℓ₂` when `ℓ₁ = ℓ₂`. `&&` and `||` convert
the left operand by rd and short-circuit on `false` or `true`, otherwise
evaluating and converting the right operand by rd. `(e₁ ? e₂ : e₃)^ι` converts
e₁ by rd to a boolean and evaluates only the chosen branch, returning its
result directly when `Δ(F, ι) = lv` and applying rd when `Δ(F, ι) = pr`.

Dereference `*e` converts e to `ptr ℓ` (giving `err` on null or outside σ). It
yields `lval ℓ` when σ(ℓ) is an object, `lval ℓ₀` when σ(ℓ) is a non-empty
array `arr (ℓ₀ :: ℓ̄)`, and `err` when σ(ℓ) is an empty array `arr []`. Field
access `e.g` evaluates e to `lval ℓ`, checks `σ(ℓ) = obj D₀ D φ ḡ` and
`g ∈ fields(D)`, `[class.cdtor]` ¶3, and yields `lval ḡ(g)`, giving `err`
otherwise.

```
Φ(P)(F) has result void
─────────────────────────────────── (Return-Void)
ρ, σ ⊢_{Δ,F} return ⇒ ret (val unit), ρ, σ

ρ, σ ⊢_{Δ,F} e ⇒ r, σ′    Φ(P)(F) has result τ    rd(σ′, r) = v
─────────────────────────────────────────────────── (Return)
ρ, σ ⊢_{Δ,F} return e ⇒ ret (val v), ρ, σ′

ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ′    Φ(P)(F) has result τ&    ℓ ∈ dom σ′
──────────────────────────────────────────────────────── (Return-Ref)
ρ, σ ⊢_{Δ,F} return e ⇒ ret (lval ℓ), ρ, σ′
```

The rule Return converts its operand before the block exits, so the value
survives the release of the locations of the block, `[stmt.return]` ¶3. When
F has result `void` and e has type `void`, Return yields `ret (val unit)`.
Return-Ref requires `ℓ ∈ dom σ′` at the return statement, `[basic.life]` ¶7,
giving `err` on a dangling reference, while permitting return of a local or of
a parameter by value whose location leaves σ on block or call exit. A later
use of it lies outside σ and gives `err`.

A method call evaluates the receiver, then the arguments, `[expr.call]` ¶5.
It reads the object only after the arguments, since an argument may end its
lifetime.

```
Δ(F, ι) = virtual S::m(ῡ)    ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ₀    ρ, σ₀ ⊢_{Δ,F} ē : π̄(S::m(ῡ)) ⇒ ā, σ₁    σ₁(ℓ) = obj D₀ D φ ḡ    S ∈ chain(D)    V(D, m(ῡ)) = F′    σ₁ ⊢_Δ F′(ℓ, ā) ⇒ o, σ′
────────────────────────────────────────────────────────────────────────────────────────────────────────────────── (Call-Virtual)
ρ, σ ⊢_{Δ,F} e.m(ē)^ι ⇒ o, σ′

Δ(F, ι) = S::m(ῡ)    ρ, σ ⊢_{Δ,F} e ⇒ lval ℓ, σ₀    ρ, σ₀ ⊢_{Δ,F} ē : π̄(S::m(ῡ)) ⇒ ā, σ₁    σ₁(ℓ) = obj D₀ D φ ḡ    S ∈ chain(D)    σ₁ ⊢_Δ S::m(ῡ)(ℓ, ā) ⇒ o, σ′
────────────────────────────────────────────────────────────────────────────────────────────────────────────── (Call-Static)
ρ, σ ⊢_{Δ,F} e.m(ē)^ι ⇒ o, σ′
```

When σ₁(ℓ) is not an object, both rules give `err`, `[basic.life]` ¶6. When
S ∉ chain(D), the call reaches a part of the object under construction or
destruction that is not yet or no longer there, and both rules give `err`,
`[class.cdtor]` ¶3, ¶4. The call `f(ē)^ι` evaluates ē against `π̄(Δ(F, ι))`
and invokes Δ(F, ι) with no receiver. Operator member and subscript member
nodes invoke their member like Call-Static, with the left operand as receiver.

The creation `(new τ(ē))^ι` reads the class D = Δ(F, ι) and evaluates ē
against the parameters of `D::D` to arguments ā. It allocates the fields of
fields(D) holding init(D) and a location ℓ holding `obj D C₁ constructing ḡ`,
with C₁ the root of chain(D). It then invokes the constructors of chain(D)
from the root on the receiver ℓ, the bases without arguments and D with ā.
Before the constructor of a class Cᵢ runs, the dynamic type of the object
becomes Cᵢ, so a virtual call in that body selects in Cᵢ, `[class.cdtor]` ¶4.
Since `delete` rejects any object whose phase is `constructing`, ℓ stays in σ
throughout construction. After the constructor of D the phase becomes `live`,
`[basic.life]` ¶1. The outcome is `val (ptr ℓ)`.

The rule for `(delete e)^ι` evaluates e and converts it by rd. On a null
pointer it skips destruction and deallocation, `[expr.delete]` ¶6, ¶7. On a
pointer `ptr ℓ`, it requires `σ(ℓ) = obj D₀ D live ḡ`, giving `err` when ℓ
lies outside σ, when σ(ℓ) is an array, or when φ is `constructing` or
`destroying`, `[basic.life]` ¶6 and `[expr.delete]` ¶2. It reads S = Δ(F, ι)
and requires either `vdtor(S)` or `D₀ = S`, giving `err` otherwise,
`[expr.delete]` ¶3. It then sets φ to `destroying`, runs the destructors of
chain(D₀) from D₀ to the root on the receiver ℓ (setting the dynamic type to
each class before its destructor runs), and finally frees ℓ and the locations
of ḡ.

The creation `(new τ[e]())^ι` evaluates e and converts it to an integer z. It
gives `err` when z < 0. Otherwise it allocates z locations ℓ̄ holding the value
Δ(F, ι), and a location ℓ holding `arr ℓ̄`, and yields `val (ptr ℓ)`. The
built-in subscript evaluates its left operand by rd to v₁, then its index by
rd to an integer i, `[expr.sub]` ¶1, and yields `lval ℓᵢ` when `v₁ = ptr ℓ`,
`σ(ℓ) = arr ℓ̄` and `0 ≤ i < |ℓ̄|`, giving `err` otherwise, `[expr.add]` ¶4.
`delete[] e` skips deallocation on a null pointer, requires `σ(ℓ) = arr ℓ̄` on
`ptr ℓ` (giving `err` on an object or outside σ, `[expr.delete]` ¶2), and
frees ℓ̄ and ℓ.

No dynamic rule has a typing judgment as premise. The dynamic rules read from
𝒞(P) the chains, fields, init, V and vdtor, from Φ(P) the parameters, the
result types and the bodies, and from Δ the resolutions. They read no other
type.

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
| `for (c₀; e; cₛ) { c̄ }` | the outer block, the `while`, the inner block | For‑Init over c₀ and the loop, For‑True over e, c̄, cₛ and the loop, For‑False over e, For‑Ret on early return from c̄, and For‑Err on error |
| `e->g`, `e->m(ē)` | the dereference | Arrow, ArrowCall, Arrow‑Err, with e and ē as premises |
| g, m(ē) in a member body | the dereference and `this` | MemberField with no premise, MemberCall with ē as premises |
| C written unqualified or partially qualified | the qualified name | the name as written |

The loop prints as `for (; e; cₛ) { c̄ }`, a C++17 statement. The printed rules
are admissible in the dynamic semantics of B. Each follows by induction on the
derivation of its image, the loop by induction on the derivation of the
`while`. The third pull request proves them.

## Testing the transformation

The test with `g++` compiles the source and the printed image of every example
that the extended grammar parses and compares the exit codes. The examples of
the library stay outside the test until the third pull request rewrites or
removes them. A directory of rejected programs holds one program for each
failure of the transformation and for each decision of the table of language
decisions that rejects (recording which ones `g++` also rejects, as subset
restrictions reject programs `g++` accepts). The test requires that Core C++
rejects each of them.

## Pull requests

The relations come first in each semantic pull request, one inductive
proposition per judgment and one constructor per rule. The type checker and
the evaluator follow as their interpreters. The blueprint chapters are
rewritten with them.

1. The transformation. The extended grammar, the abstract syntax of Core C++
   and of B, the updated lexer and parser, `CoreCpp/Transform.lean`, the
   printer of the image and the tests with `g++`. A mode
   `bin/corecpp bare` prints the image.
2. The static semantics. Inst(P), 𝒞(P), Φ(P), the judgment ⊢ P ⇒ Δ in
   `CoreCpp/Bare/Static.lean`, the type checker as its interpreter, which
   computes Δ, and the static rules of the blueprint. `check` runs the new
   type checker.
3. The dynamic semantics. The rule Run and the dynamic judgments in
   `CoreCpp/Bare/Dynamic.lean`, the evaluator as its interpreter, the origins
   and admissible rules of the trace and the dynamic rules of the blueprint.
   `run` and `trace` run the new evaluator. The examples that use the library
   leave `examples/`, and those of `std::vector` return written with arrays.
   The current modules leave the code.

The design of the modules, and with it `std::vector`, `std::function`,
lambdas and `assert`, is outside this note.
