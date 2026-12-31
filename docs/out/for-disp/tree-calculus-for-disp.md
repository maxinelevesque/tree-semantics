---
title: "What tree calculus means, and what that says about disp"
authors:
  - Maxine Levesque
date: 2026-10-09
status: historical
---

> Historical study of disp at d57cfcf. See [revisions and scope](../../DISP.md).

I spent a few days asking what tree calculus means in the categorical sense,
and I wanted the answers checked by a machine rather than by my own
confidence. Most of what came out landed on questions you have been working
on in disp, so I wrote it up for you. Take whatever is useful. Where I have
misread disp, tell me: I would rather be corrected by you than by anyone.

*Added 10 October 2026.* Since this was written, the repository has gained
results on typing `fix` and on scheduling from the graded Pi: work and span,
when speculation is safe, and what a usage grade of 1 guarantees. They are
not covered below; `GUIDE.md` at the root of the repository summarises them.

# What this is, and how far to trust it

I asked what tree calculus *means*: what its models are, what a type over it
can be, what logic it supports. The answer is machine-checked. A Lean 4
development of 12,325 lines and 577 theorems, with no unproved step, builds
the semantics from the five rules up to a topos, and a second development of
1,876 lines ties the main objects to Mathlib, Lean's mathematical library, so
that they are stated against definitions other people maintain. This document
reads the results back as statements about disp, for you.

One thing first. The Lean code and the prose were produced by Claude, an AI
model, working with me over several days: I set the questions and the
direction, the model proposed the definitions and wrote and checked every
proof. Lean guarantees that each theorem follows from the file's definitions.
It does not guarantee that the definitions say what the prose claims, and no
one who works in realizability or on tree calculus has read them. Where a
definition has been restated against Mathlib's the risk is smaller, and I say
which ones have. If you find a definition that does not match your
understanding, that is exactly the kind of thing I want to hear.

Claims come in three kinds. A claim followed by a name in code font, such as
`Tree.rice`, is a theorem of the development; my sentence paraphrases it, and
the file is right where they differ. A claim marked *standard* is a known
result I use and did not prove. A claim marked *argued* is one I believe and
did not check.

I also read disp, at commit `d57cfcf` of 9 October 2026: the evaluators, the
kernel in `lib/kernel/`, the archived kernel, the stream and confirmer design
in `TYPES.html` and `CHECK.disp`, and the research notes. Each consequence
below ends with what I found there, quoting your documents so that you can
check me. I have tried not to explain your system to you; where I describe it,
it is so that you can see what I think I saw.

# First, which calculus

The theorems are about the five *triage* rules of the treecalcul.us
specification:

```text
△ △ y z             →  y              (K)
△ (△ x) y z         →  x z (y z)      (S)
△ (△ w x) y △       →  w              (triage: leaf)
△ (△ w x) y (△ u)   →  x u            (triage: stem)
△ (△ w x) y (△ u v) →  y u v          (triage: fork)
```

Barry Jay's book *Reflective Programs in Tree Calculus* has three rules
instead: K; `△ (△ x) y z → y z (x z)`, with the arguments the other way
round; and `△ (△ w x) y z → z w x`, in which a fork hands its parts to its
argument and `y` is discarded. The specification page says Johannes Bader
suggested the triage rules as an alternative, and Jay's blog post of 12
December 2024 gives the reason: triage in the original is a large term whose
many reduction steps must each be typed, and the five-rule form lets each rule
do one job. The lambada repository that disp uses as a differential oracle
states the same five rules and credits Bader with them.

disp implements the triage rules. I checked every evaluator whose rule code is
in the repository: `src/core/tree.ts`, whose header lists the five rules, the
naive reducer, the Rust eager reducer and machine, `rust-ic-net`, the lattice
and strands evaluators through their shared rule table, the in-language
machine in `lib/machine.disp`, and the website's stepper; and the pinned
lambada evaluators. All agree. The prelude depends on the choice:
`wait a b c := t (t a) (t t c) b` computes `a b c` only under the triage S,
and `fix` is built on `wait`. `archive/live-kernel/TYPE_THEORY.typ` records
the choice as deliberate. So everything below applies to disp as it is,
including the statements about cost and about specific trees. Had disp used
the original rules, the results about maps, types and the topos would be
*expected* to carry over and the ones about step counts would not.

One difference of execution matters enough that I formalized it. The
development's original eager relation, `Tree.Eval`, evaluates both `x z` and
`y z` in the S rule before combining them. disp's eager evaluators do not:
when `x z` returns a K-closure `△ △ w` they answer `w` without evaluating
`y z`, and `EVALUATOR.md` calls this discard "parity-critical" because the
kernel's checking paths depend on it. The lambada eager evaluators, by
contrast, are strict, which is consistent with your differential tests
skipping terms that diverge on one side. I added disp's rule to the
development as `Tree.EvalD` and proved what it changes, under question 4
below. In short: nothing above the cost layer.

# The consequences for disp

Eight questions, each as a claim, the reason, the theorems, and what the
repository shows.

## 1. A hypothesis that is a tree can always be inspected

**Claim.** To check a function against a function type, something must stand
for an arbitrary argument. No value can: every value is a leaf, a stem or a
fork, and triage learns which. Only a *variable* in an open term is stuck
under triage, and a program that reaches a value on a variable reaches the
same value on every tree substituted for it.

**Reason.** Reduction leaves triage on a variable alone
(`Tm.par_triage_var`, `Tm.var_not_factorable`) and commutes with substitution
(`Tm.Par.subst`); so a term that reduces to a tree does so after any
substitution (`Tree.uniform`). An encoding of a hypothesis as a tree is a
value, and cannot have this property.

**In disp.** Your current kernel has accepted exactly this. Its hypotheses
are trees built by `make_hyp`, recognised by a signature compare, and the
tests say so: "hypotheses are ordinary trees that anything can construct, and
legitimacy comes from provenance" (`archive/ACTIVE_BUGS.md`); "the raw tier
is pure tree calculus: an eliminator meeting a hypothesis raw walks its
encoding like any other fork" (`lib/kernel/kernel.test.disp`). The defence is
the walker `walk_with`, which refuses triage on a neutral and refuses to build
a hypothesis-shaped stem, plus a session ledger against which a hypothesis is
replayed. The soundness rule you state for the walker in
`STREAM_TYPES_PLAN.md`, that running symbolically and then substituting must
equal substituting and then running, is substitutivity, which `Tree.uniform`
proves for reduction on open terms.

The stream design goes further and is the form the theorem favours: a symbol
"only ever exists inside the checker's own value domain" (`TYPES.html`),
because "kernel stand-ins were trees, so a candidate could build one, and the
defense grew into a ledger of issued stand-ins plus two walkers"
(`STREAM_TYPES_PLAN.md`). A symbol outside the tree encoding is a variable in
an open term, and nothing need be sealed. My verdict: confirmed, and in the
stream design already done. The provenance kernel works, but it defends a
representation that is inspectable by construction, and the open problem you
record as K3, walker sealing, is the shape of that defence. One caution:
hypotheses should not be reasoned about in the lazy-tree model below, which
identifies a stuck variable with a divergent program; the five rules alone do
not (`Tm.conv_ne_bteq`).

## 2. Two equalities, and neither reduces to the other

**Claim.** Identity of trees is the only congruence on values, and it is a
program. Behavioural equality is a partial equivalence relation above it. No
program normalises a behaviour to a canonical tree, and no total test
respects behaviour except the constant ones.

**Reason.** In any nontrivial model of the rules distinct trees are distinct
(`Tree.embed_injective`). A tree decides identity (`Tree.exists_eq`); two
programs for the identity function are told apart by a third
(`Tree.intensional_observation`). Rice's theorem: a total test that respects
behaviour is constant (`Tree.rice`); hence no tree picks canonical codes
(`Tree.no_canonical_code`).

**In disp.** This is your own crux. `FOUNDATIONS.md` makes the
intensional-extensional gap the spine of the project, with `tree_eq` as
hash-consed identity and the licensing relation `~_T` "undecidable in
general". `research/OPTIMIZER.typ`: "contextual equivalence = literal
structural identity = `tree_eq`". `archive/OEQ_PLAN.md` proves in two lines
that function extensionality is inconsistent with unrestricted structural
comparison, and names the inspection-free fragment: "types as partial
equivalence relations over tree calculus viewed as a partial combinatory
algebra. That is the realizability setting, and it is a genuine topos."
`TYPES.html` builds the stream design on that reading. Verdict: confirmed,
and adopted. What the development adds is that each sentence is now a
theorem, and "it is a genuine topos" is a Mathlib instance: finite limits,
cartesian closure and a subobject classifier, in Mathlib's own definitions
(`RObj.elementaryTopos`). `Tree.no_canonical_code` also closes a door: no
normalisation procedure assigns behaviours canonical trees.

On your first make-or-break question, whether a decidable fragment of `~_T`
licenses real rewrites, the theorems say where it cannot come from. No
nontrivial function type is decided by a tree (`Tree.arrow_not_decidable`).
A decidable fragment cannot be had by restricting *behaviour*; it must check
*evidence*, which is what your certificates and the typed equation ledger do.
How rich that evidence can be, the theorems do not say.

## 3. A rewrite is sound in behaviour positions and nowhere else

**Claim.** A behaviour-preserving rewrite is sound where the context can only
apply its hole, unsound where it can inspect it, and the two kinds of
position can be recorded in types.

**Reason.** The development types two kinds of variable: behaviour variables
of type `A`, and code variables of type `□A`, where `□A` has the inhabitants
of `A` and relates each tree only to itself. A typed program sends related
substitutions to related results (`Tree.abstraction`); so replacing a subterm
in a behaviour position by a related one yields a related program
(`Tree.rewrite_sound`). The kinds cannot be merged: a total reflective probe
on a behaviour variable is not semantically typed (`Tree.probe_not_sem`).

**In disp.** The two sorts are in your design under other names. "A
two-sorted e-graph: code-as-data positions admit only `tree_eq`;
code-in-application positions admit R where a respects-certificate exists"
(`research/THE_NATURE_OF_ABSTRACTION.typ`); "a context that inspects its hole
does not belong to that arrow, so the rewrite is refused there"
(`TYPES.html`). The counterexample that note records, a term branching on
`is_neutral` so that "Pi-typechecking certifies nothing about concrete-face
inspection", is the witness of `Tree.probe_not_sem`. Verdict: confirmed and
designed, though no marker for the two sorts exists in the current kernel;
the `□` below is such a marker with its laws worked out.

A rewrite must also not make a terminating program diverge. Here I go beyond
what is proved: removing a discarded computation is safe, introducing a
speculative one is not. This is my inference from `Tree.eager_incomplete`,
not a theorem. Your open question "Refinement vs equivalence" says the same,
and the K-discard in S already performs one such removal.

## 4. Run eagerly, specify by lazy normal form

**Claim.** The meaning of a term is its lazy normal form, the possibly
infinite tree that reduction exposes piece by piece, and this is the only
candidate. Any strategy that reaches a value reaches the right one, so a
kernel may choose its strategy for cost and termination as long as the
specification of meaning is the lazy one. disp's strategy, with the discard,
is such a strategy; it is strictly more defined than strict evaluation and
strictly less defined than reduction; and it has the same realizability
tripos, so the same topos.

**Reason.** Reduction is confluent (`Tm.church_rosser`). The lazy-tree model
is adequate (`Tm.den_eq_iff`), and its theory is the largest consistent theory
identifying all divergent programs (`Tm.bt_maximal`, `Tm.sensible_le_bt`):
adjoin any equation it lacks and triage walks to the point of difference,
where rigidity or forced partiality collapses everything. A term means a
finite tree exactly when it reduces to it (`Tm.den_eq_tree_iff`). For disp's
evaluator `Tree.EvalD`: it is a partial function (`Tree.EvalD.det`); it
extends strict evaluation (`Tree.Eval.evalD`); every step is a reduction, so
it is correct for the lazy meaning (`Tree.EvalD.den`) and two programs with
the same meaning that both have values have the same value
(`Tree.evalD_same_meaning`); the strict evaluator's divergent witness has a
value under it (`Tree.evalD_strictly_more_defined`); and it is still
incomplete, since `△ (△ (K c)) Ω Ω`, with `c` a constant function that is not
a K-closure and `Ω = S I I`, reduces to `△ △` and has no value
(`Tree.evalD_incomplete`), because `K c Ω` is `c`, no discard fires, and
`Ω Ω` is evaluated. Finally, disp's application is itself a first-order
program over trees (`Tree.appD_definable`), so a tree interprets it
(`Tree.evalD_interpreter`), and the two notions of realizability coincide on
every set (`Tree.entails_evalD_iff`). In the typed fragment all of this is
moot: every closed typed program has a value, which is its meaning
(`Tree.typed_den`).

**In disp.** The eager reducer "is the spec (canonical)" (`EVALUATOR.md`),
and `FOUNDATIONS.md` ties decidability to "keeping evaluation total and
eager". Two refinements. First, your "eager" is a hybrid, and the theorems
above are now about that hybrid: the move toward laziness that the kernel
"leans on" is licensed by `Tm.den_eq_tree_iff`, and costs nothing in the
semantics. Second, "total" is not what runs. The budget in
`src/elab/state.ts` is "a DIVERGENCE bound, not a semantic gate", and no
nontrivial model of the rules has only values
(`TreeAlgebra.exists_not_factorable`): totality can hold of well-typed
programs, never of arbitrary trees. Verdict: confirmed, with one addition.
disp specifies meaning as agreement with the eager reference. I would offer
the lazy normal form instead: it is forced, it does not depend on the
strategy, and the reference agrees with it wherever it answers.

## 5. A function type cannot be checked by running it

**Claim.** No tree decides membership in a nontrivial function type. Types
can be programs for data and for code; for functions a checker must examine
evidence.

**Reason.** Membership in a function type respects behaviour
(`Tree.arrow_not_decidable`, `Tree.checker_not_arrow`, from `Tree.rice`).

**In disp.** Confirmed and acknowledged: "Membership at Nat -> Nat is
undecidable, so some true claims stay Open forever" (`TYPES.html`). Both
kernels check a function by running its body on a hypothesis under the walker;
the stream design answers Refuted, Proved, or Open "within the budget". The
run on a hypothesis *is* the evidence: a derivation by symbolic execution,
sound by substitutivity when the body does not look at the hypothesis.

That proviso is where your live gap sits. `archive/ACTIVE_BUGS.md` item S9:
"a dependent codomain that inspects its bound variable is not the type that
was written", pinned as `Pi Guard Nat lying_cod ({n} => n) = true` for a
codomain that is `Nat` at the hypothesis and `False` everywhere else. In the
development this is `Tree.Fam.ofBox` read backwards: a family indexed by `□A`
needs no side condition, since equality on code is identity, but a family
indexed by a behaviour type must respect its equality, and a family that
inspects its index does not. Item S2, that a function type over a quotient
does not enforce respect, is the same obligation at the function.

## 6. Cost is exact, and only S makes a result grow

**Claim.** The steps an eager evaluation takes are a function of the two
trees, so a budget equal to the cost always suffices. Only S duplicates, and a
result is at most the input times two to the number of uses of S. Both hold
for disp's evaluator with the discard.

**Reason.** `Tree.EvalDC.det`: result and step count are determined;
`Tree.evalD_iff_apD`: a fuel evaluator with the discard succeeds exactly when
given at least the cost; `Tree.EvalDS.size_le`: the bound on growth, counting
the discarded S step too. The same three hold for strict evaluation
(`Tree.EvalC.det`, `Tree.eval_iff_ap`, `Tree.EvalS.size_le`), and without S
evaluation is linear (`Tree.affine_linear`).

**In disp.** Confirmed in substance, with a difference of unit. disp counts
"one K, S or triage dispatch on a fork head; leaf and stem heads only build
and are free" (`lib/machine.disp`); the development also counts the two
building steps, and `Tree.EvalDC` could be re-weighted to match. Both are
functions of program and input with the memo off; with it on, your warm count
is not, hence `cold_equiv`. The budget as "a divergence bound, not a semantic
gate" that "must admit every total program" is what `Tree.evalD_iff_apD`
justifies, and the resumable machine of `lib/machine.disp` is the fuel
evaluator with its fuel exposed. One thing I had hoped to transfer does not:
the development's formula for the cost of a compiled closure
(`Tree.Expr.lam_cost`) is for its own plain bracket abstraction, and
`src/elab/cir.ts` compiles with η-rules and K-composition, so it computes
different trees. Cost as a typing-level resource, which `FOUNDATIONS.md`
lists as designed and not built, would rest on `Tree.EvalDC.det` and
`Tree.EvalDS.size_le`.

## 7. General recursion can be typed by partial correctness, indexed by cost

**Claim.** The rule from `□A → A` conclude `A` (the Löb rule) is unsound. It
is sound for partial correctness, and the index that makes the induction go
through is the actual cost of evaluation.

**Reason.** The empty type refutes the unrestricted rule
(`Tree.lob_total_fails`). Call a tree correct up to cost `n` if every call
finishing within `n` steps on a good input returns a good output. If `f`
preserves correctness up to every `n`, its fixed point is correct outright
(`Tree.lob`); unfolding the fixed point costs strictly more than the call it
unfolds to (`Tree.second_recursion_cost`), which pays for the induction. This
is step-indexing in the sense of Appel and McAllester, with the index derived
rather than postulated.

**In disp.** The problem is yours and the theorem is an offer. The prelude
says of `fix` that "the honest FUNCTION-space type for fix still needs the
totality story"; the kernel routes recursion through eliminators with
gate-supplied induction hypotheses, refuses raw `fix` on a hypothesis, and
annotates its own recursive helpers against finite samples; the archived
kernel's self-reference memo is "a conjectured-sound termination device"; the
stream design has an induction licence and guarded coinduction. No Löb rule
appears, and step-indexing is mentioned only as metatheory. Yet
`research/CLAIMS_OVER_TREES.md` defines a claim as "a test on bounded runs of
the machine", and `Tree.lob` is the induction that turns bounded-run
correctness of the body into unbounded correctness of the fixed point. A
checker with a budget and a step-indexed model of recursive types are, on
this account, one object.

## 8. Universality has a price, and the price is a type

**Claim.** Every effective language embeds in tree calculus, and not fully
abstractly: a disp context can distinguish programs no source context could.
Source-language guarantees, parametricity above all, survive only behind a
type. A transpiler's correctness statement should say it preserves partial
equivalence relations, not trees.

**Reason.** `Tree.church_turing`, now tied to Mathlib's partial recursive
functions; `Tree.intensional_observation`; and `Tree.abstraction`, where
parametricity returns for typed programs only.

**In disp.** The README wants other languages "re-created in and transpiled
to" disp. The price is known: intensionality "deliberately breaks
extensionality and parametricity" (`FOUNDATIONS.md`); "parametricity is false
in tree calculus by design" (`research/THE_NATURE_OF_ABSTRACTION.typ`); free
theorems hold only in "a sub-universe of certified non-inspecting code"
(`TYPES.html`). What I did not find is a statement of what a translation into
disp should preserve. Verdict: confirmed; the recommendation stands as a
suggestion.

## The two suggestions and the first experiment, revisited

The first suggestion, a checker over open terms with hypotheses as variables,
you have reached in the stream design; the theorems favour it over the
provenance kernel for the reason under question 1. The second, to track
extensional and intensional use in types, is in your design notes as two
sorts of position and in no kernel; `□` is one way to make it a type former.

The first experiment I would still try is to line up disp's type formers
against the rules of `Tree.Typed` and `Tree.HasType`. Each former that fits
inherits the abstraction theorem; each that does not is a precise place where
the walker's soundness needs its own argument. `TYPES.html` says the stream
design's fundamental lemma is "tested rather than proved"; `Tree.abstraction`
is the proved lemma for a smaller calculus. The `Ambient` table, which your
tests say readmits "the live kernel's certification gaps" by letting
`is_neutral` answer honestly, is where I would expect the first mismatch.

# The mathematics the consequences need

![From five rules to a topos: each layer is built from the one above](layers.svg)

*Inside the topos, code (predicates on trees, the types `□A`) covers the
discrete objects (quotients of predicates on trees), among which the
behaviours (partial equivalence relations, the types `A`) are those whose
equality carries no evidence.*

**Models.** A *tree algebra* is a set with a constant and an application
satisfying the five rules as equations. Every one has weak abstraction and
weak case analysis (`TreeAlgebra.Poly.abs_spec`, `TreeAlgebra.Poly.case_spec`):
β holds, η does not. In every nontrivial one, distinct trees are distinct
(`Tree.embed_injective`), two programs for the identity are distinct elements
(`TreeAlgebra.not_extensional`), and some element is no leaf, stem or fork
(`TreeAlgebra.exists_not_factorable`), by a fixed point of a map that changes
every shape. The finite trees under eager evaluation are a partial
combinatory algebra, under the strict rule and under disp's (`Tree.pca`,
`Tree.pcaD`); the terms up to convertibility are the free tree algebra, the
closed ones the initial one (`Tm.termModel_initial`), and the equational
logic is complete (`Tm.conv_iff_valid`). The categorical notion of model asks
for less than the lambda calculus does: not a reflexive object `U ≅ U → U`,
but an object `D ≅ (1 + D + D × D)⊥` with application defined by recursion
over the decomposition (`TreeReflexive.toTreeAlgebra`, realised by the lazy
trees, `Lazy.treeReflexive`). No exponential appears, because application is
a first-order program over trees (`Tree.app_definable`), and every
well-formed first-order program compiles exactly to a tree
(`Tree.exact_correspondence`): defunctionalisation read backwards.

**Programs.** Call-by-value bracket abstraction (`Tree.Expr.abs_spec`);
Kleene's second recursion theorem, the program receiving its own code
(`Tree.second_recursion`); trees compute exactly the partial recursive
functions, via an abstract machine whose step is primitive recursive on codes
(`Tree.church_turing`, `Tree.app_partrec_iff`).

**Types.** A type is a PER on trees. Function types relate trees sending
related inputs to related outputs (`Tree.PER.arrow`), so extensionality holds
by construction (`Tree.pi_funext`); dependent products, sums, identity and
refinement types are PERs with their rules (`Tree.PER.pi`, `Tree.PER.sigma`,
`Tree.PER.eqv`, `Tree.PER.refine`). The code modality `□A` obeys `□A → A`,
`□A → □□A` and `□(A → B) → □A → □B` (`Tree.box_T`, `Tree.box_4`,
`Tree.box_K`), not `A → □A` (`Tree.id_not_quote`), and `□A → A` has no
section (`Tree.no_canonical_code`). Maps out of `□A` are exactly maps on code
(`Tree.box_arrow_iff`); the identity test has type `□A → □A → Bool` and not
`A → A → Bool` (`Tree.eq_typed`, `Tree.eq_not_extensional`); code is
projective (`Tree.box_lift`). For a type theorist this is the S4 necessity of
Davies and Pfenning's staged computation, lacking, as theirs does, the rule
that would trivialise it. A typed calculus with booleans, numbers, functions,
pairs and `□` is sound, terminating and canonical (`Tree.HasType.sound`,
`Tree.HasType.terminates`, `Tree.HasType.canonical_nat`).

**Logic and topos.** A *predicate* on a set assigns each element a set of
trees, its realizers; one entails another when a single tree maps realizers
to realizers, uniformly. The predicates form a tripos (`Tree.imp_adj`,
`Tree.ex_adj`, `Tree.all_adj`, `Tree.ex_beck_chevalley`, `Tree.generic_spec`),
and excluded middle for a predicate on code holds exactly when a tree decides
it (`Tree.lem_iff_decidable`). Among assemblies, sets whose elements carry
realizers, the PERs are the *modest* ones and the predicates on trees the
*partitioned* ones; for every PER `R` the assembly of `□R` is partitioned and
covers that of `R` (`Asm.box_cover`), and partitioned assemblies are
projective (`Asm.partitioned_projective`). So `□` is the projective cover,
and projectivity is the form choice takes here. The topos has as objects sets
with a realized equality and as morphisms functional relations up to mutual
entailment. It is a category with finite limits (`HasFiniteLimits RObj`), a
subobject classifier (`HasSubobjectClassifier RObj`) and exponentials: `Y^X`
is the object of functional relations from `X` to `Y`, a subobject of the
power object `P(X × Y)` (`RObj.exp`), with evaluation and a transpose unique
up to equality (`RObj.exponential`), which on the quotient gives Mathlib's
cartesian closure (`RObj.monoidalClosed`). The three together are the
standard definition of an elementary topos, and `RObj.elementaryTopos` is
that instance; Mathlib has no topos class of its own at this revision, so the
class is stated in the bridge in Mathlib's vocabulary. The category of
partitioned assemblies with realized equivalence relations is equivalent to
the topos (`PartitionedRelation.equivalence`). The *discrete* objects are
exactly the quotients of predicates on trees (`RObj.discrete_iff`); every PER
is discrete (`RObj.per_discrete`).

**It is the effective topos.** Transporting application along the bijection
between trees and numbers gives an algebra on the numbers with a partial
recursive universal function and the parametrization property, with the same
tripos (`Tree.knat_universal`, `Tree.knat_smn`, `Tree.entN_iff`); any two such
algebras have the same tripos (`Tree.entK_iff_trees`). That the textbook
enumeration is one is proved against Mathlib's `Nat.Partrec.Code`
(`Bridge.kleeneFirst`, `Bridge.effective_tripos`), using only Lean's three
standard axioms. The tripos is the effective tripos; that the topos is the
effective topos follows by the tripos-to-topos construction (*standard*, not
formalized). Tree calculus picks out no new class of categories. Its
intensionality lives in the presentation, as the cover `□`, not in a
categorical invariant.

# Why three: a family of calculi

This section is *argued* throughout and nothing in it is formalized. Take one
operator that computes once it has `k` arguments: its values satisfy
`D ≅ 1 + D + … + D^(k−1)`, and the calculus is one partial operation
`D^k ⇀ D`. Tree calculus is `k = 3`. A value about to fire holds `k − 1`
children and branches on the shape of the first, so it can hold between
`k − 2` and `2k − 3` things. K needs one, S two, a case expression `k`. At
`k = 2`, S has nowhere to keep two things; at `k = 3` the fit is exact, three
shapes for three rules and no field unused; at `k = 4` there is slack. Three
is the smallest arity at which closures fit, and there they fit exactly. This
is a counting argument, not a uniqueness theorem.

Counted by nodes, arity-2 values are unary numerals, arity-3 values are
counted by the Motzkin numbers and grow like `3ⁿ`, and every arity is capped
by the Catalan numbers at `4ⁿ`: the large gain is from 2 to 3, and above 3
density improves by at most about a quarter while nodes get wider, lookups
shallower, inclusion proofs larger and node construction quadratic in width.
The reading I would offer for a runtime is that arity 3 is the right
*specification* and wider nodes a *representation* beneath unchanged
semantics, binary chains fused into wide ones; theorems about meaning would
be untouched, cost theorems shifted by a constant. A script in the repository
reproduces the numbers.

# Status

Checked in Lean 4.34.1: everything cited by name above, in a core of 12,325
lines and 577 theorems with no dependencies, and a bridge of 1,876 lines to
Mathlib at tag `v4.34.1`. No `sorry`, no added axiom, no `native_decide`;
every audited theorem depends on at most `propext`, `Classical.choice` and
`Quot.sound`. Both developments were built and the axiom audit run on 9
October 2026; the core also compiles as one file in a few seconds.

Not formalized: the family of arities; the step from "same tripos" to "same
topos"; the abstract universal property of the exact completion, for which
the concrete equivalence stands in; initiality of the first-order core as a
statement about a category of models; a linear type system, though its
resource theorem is proved; dependent types and `□` in one inductive
judgement with a Löb rule, though each semantic rule is proved; disp's
"C fast-path" in S, which has the same graph as the rule it shortcuts and is
not modelled. Inference rather than theorem, here: the direction rule under
question 3, the step-indexed reading under question 7 beyond `Tree.lob`, the
section on arity, and every sentence saying what disp should do.

The definitions most worth a sceptical reading are short: a tree algebra is
five equations (`TreeAlgebra`), eager evaluation seven rules (`Tree.Eval`,
eight with the discard in `Tree.EvalD`), entailment one line, and the topos
the two structures `RObj` and `RObj.FRel`. The bridge restates the category,
its limits, classifier and exponentials, projectivity, the partitioned
presentation, the free and initial algebras and the partial recursive
functions against Mathlib; the tripos, the PER model, the lazy-tree model and
the cost relations rest on the development's own definitions.

# Where the rest is

A preprint with the full mathematics, every definition and theorem as the
Lean states it, is in preparation. The repository holds the Lean sources, the
record of what was checked and when (`docs/STATE.md`), and the arity script;
It is at `github.com/maxinelevesque/tree-semantics`.

**Sources named above.** Barry Jay, *Reflective Programs in Tree Calculus*,
2021, in `barry-jay-personal/tree-calculus` (original rules on pages 5, 28 and
80; the axioms `k_eq`, `s_eq`, `f_eq` of its Coq documentation); the
specification at treecalcul.us, and Jay's post "Calculus or Calculi", 12
December 2024; the lambada repository `lambada-llc/tree-calculus` at commit
`b30ce83e`; Barry Jay, "Typed Program Analysis without Encodings", PEPM 2025,
54–65; Barry Jay and Thomas Given-Wilson, "A combinatory account of internal
structure", *J. Symbolic Logic* 76(3): 807–826, 2011; H. G. Rice, "Classes of
recursively enumerable sets and their decision problems", *Trans. AMS* 74(2):
358–366, 1953; Rowan Davies and Frank Pfenning, "A modal analysis of staged
computation", *J. ACM* 48(3): 555–604, 2001; Andrew W. Appel and David
McAllester, "An indexed model of recursive types for foundational
proof-carrying code", *ACM TOPLAS* 23(5): 657–683, 2001; disp,
`github.com/libdither/disp`, commit `d57cfcf`, the files named in the text.
