# Main results in tree semantics

[Handbook](README.md) · [Manuscripts](PAPERS.md) · [67 claims by subject](#browse-the-claims-index-by-subject) · [Search the library](FIND.md)

## Which calculus?

In the triage presentation of Barry Jay’s tree calculus, terms consist of variables, a constant `△` and left-associative application. The finite values are `△`, `△ u` and `△ u v` with value children. The five rules below generate reduction in arbitrary contexts. The last three let a program inspect its argument without quotation.

```text
△ △ y z             → y                   K
△ (△ x) y z         → x z (y z)           S
△ (△ w x) y △       → w                   leaf
△ (△ w x) y (△ u)   → x u                 stem
△ (△ w x) y (△ u v) → y u v               fork
```

Write `t →* u` for zero or more reductions and `f · x ⇓ v` for strict evaluation on trees. Strict S evaluates both branches before combining the results. The [rule card](learn/application.md) translates the notation into the seven clauses of `Tree.Eval`. The [synthesis](out/synthesis/sec-calculus.tex) compares this presentation with the earlier three-rule calculus. The term “strict” below refers to evaluation order for programs and to the treatment of bottom for mathematical models.

## Meaning and equality

**Confluence and adequacy.** Convertible terms have a common reduct. For any term `t` and finite tree `v`, equality of their denotations in the lazy model holds iff `t →* v`. Strict evaluation implies reduction to the same value. The converse fails when a discarded branch diverges. See [`church_rosser`](../TreeCalculus/Algebra.lean), [`den_eq_tree_iff`](../TreeCalculus/ToposCore.lean), [`Eval.red`](../TreeCalculus/Meaning.lean) and [the counterexample](learn/evaluation.md).

**Maximality.** Two terms are lazy-tree equal when they expose the same finite partial trees. This is the largest consistent theory identifying all pairs of terms without head normal form. Adding any further equation to it collapses the theory. Failure of eager evaluation alone does not imply lack of head normal form. See [`sensible_le_bt`](../TreeCalculus/ToposCore.lean) and [`bt_maximal`](../TreeCalculus/Meaning.lean).

**Observation.** Write `f ≈ g` when `f · x ⇓ v ↔ g · x ⇓ v` for all trees x and v. Two distinct identities satisfy this relation, yet a tree separates them by inspection. Every total Boolean tree test invariant under ≈ is constant. No tree selects a canonical representative for each behaviour. See [`intensional_observation`](../TreeCalculus/Meaning.lean), [`rice` and `no_canonical_code`](../TreeCalculus/Programs.lean) and [the typed replacement principle](../index/CLAIMS.md#optimizerrewrite-positions).

**Typed replacement.** In a well-typed expression with an argument of type A and result type B, replacing an argument by an A-related tree produces B-related results in any fixed well-typed environment. For the code type `□A`, related arguments must be literally equal. See [`rewrite_sound`](../TreeCalculus/Programs.lean) and [the worked example](learn/types.md).

## Models and computability

**Rigidity.** In every nontrivial algebra satisfying the five equations, finite trees embed injectively, distinct elements can agree on every argument, and some element has none of the three constructor shapes. See [`embed_injective`, `not_extensional` and `exists_not_factorable`](../TreeCalculus/Algebra.lean).

**Completeness.** A tree-reflexive model has a [retraction onto shapes](learn/models.md) and a recursive application operation. The strict equations prescribe bottom when an inspected shape is bottom. Dropping those three clauses gives the lax models. Here a theory is a congruence containing convertibility. A theory is realized by a lax model iff it is consistent and closed under substitution. In particular, convertibility is validity in all lax models and is the theory of no strict model. For continuous models on ω-complete partial orders with least-fixed-point application, the closed theory is exactly lazy-tree equality. See [`lax_theory_iff`, `conv_iff_lax` and `conv_sharp`](../TreeCalculus/Lax.lean) and [`least_closed_iff`](../TreeCalculus/LeastFix.lean).

**Computability.** Let `n̄` be a leaf under n stems. The graphs `{(m,n) ∣ t · m̄ ⇓ n̄}` are exactly the unary partial recursive functions. In the direction from a partial recursive function to a tree, the witness returns only numerals on numeral inputs whenever it returns. See [`church_turing`](../TreeCalculus/Machine.lean) and [why the qualification matters](learn/programs.md).

## Realizability

[`elementaryTopos`](../mathlib/TreeCalculusMathlib/Exponentials.lean) gives finite limits, cartesian closure and a subobject classifier for the category of sets with realized equality. [`effective_tripos`](../mathlib/TreeCalculusMathlib/Partrec.lean) identifies entailment over Kleene’s first algebra with tree entailment after pulling predicates back along `Tree.code`. The same module proves that coding and decoding are mutually inverse exact applicative morphisms (`trees_iso_kleeneFirst`).

The [paper’s identification with the effective topos](out/preprint/sec-effective.tex) additionally invokes the standard tripos-to-topos construction and its functoriality. That passage remains outside the mechanization. [Work through a recoding](learn/realizability.md).

## Recursion and parallel cost

**Recursion.** For the model of disp, [`fix_total_cost`](../TreeCalculus/Total.lean) derives termination and a cost recurrence from a decreasing measure and a bound covering one unfolding. [`count_improves`](../TreeCalculus/Improve.lean) proves that on each numeral the replacement countdown preserves any returned answer at no greater cost. On 3 the counts are 80 and 106 disp steps. [Partial correctness and stream productivity](learn/recursion.md) have separate hypotheses.

**Work and scheduling.** For a strict derivation write W for rule count, L for span and s for S occurrences. Then `L ≤ W ≤ (s + 1)L`. For a series-parallel cost graph on p processors with p ≥ 1, greedy time G satisfies `pG ≤ W + pL` and `G ≤ 2T` for every feasible schedule of length T on those processors. Here W and L belong to that graph. Applying this to disp requires the [corresponding certified graph](../index/CLAIMS.md#schedulingbrent). See [`EvalP.work_le`](../TreeCalculus/Parallel.lean), [`brent`](../TreeCalculus/Schedule.lean) and [`greedy_two_competitive`](../TreeCalculus/Optimal.lean).

## Symbolic checking

For every sealed run `EvalH a b r n` and every filling σ, [`EvalH.fill`](../TreeCalculus/Sealing.lean) gives `EvalDisp (σa) (σb) (σr) n`. This preserves the exact count even when the output contains holes. The implication goes from a successful symbolic run to all instances. For the extended machine, [stuttering bisimulation](../index/CLAIMS.md#checkerbisimulation) requires truthful answers, a typed filling and a run that never gets stuck. [Compare two identities on a hole](learn/symbolic.md).

## Bounded provability

In the sized system of [`gpwLob`](../TreeCalculus/GatProvLobX.lean), suppose `□ₖ ψ → ψ` has a proof of cost m. Let a be the size of ψ, b the system’s numeral size B(k), and K the sum of system constants `gpwK`. The theorem gives a sufficient budget and a resulting proof bound.

```text
If    2m + 1700a + 1800b + 500K ≤ k,
then  ψ has a proof of cost at most 2m + 1100a + 1200b + 300K.
```

For `k ≥ gpbThr`, [`gpbTable`](../TreeCalculus/GatPrudentBotGames.lean) establishes all sixteen ordered outcomes in the [four-program game](learn/evidence.md). FairBot and PrudentBot cooperate with themselves and each other. Against the unconditional cooperator, FairBot cooperates and PrudentBot defects. A proof-size threshold gives no practical runtime guarantee for the search.

## Graph execution

[`finishes_with_iff_eval` and `stronglyNormalizing_iff_eval`](../TreeCalculus/IxTreeAdequateGeneral.lean) relate the eager compilation to strict evaluation. A compiled call reaches output v iff `f · x ⇓ v`, and it is strongly normalizing iff the call has a value. Every [finishing schedule](../TreeCalculus/IxTreeCost.lean) takes exactly

```text
strict rules + fork dispatches + triage cases + nodes copied + nodes erased
```

interactions ([`comparison_evalC`](../TreeCalculus/IxTreeCostCompare.lean)). For a well-formed deterministic table and well-formed source admitting a finishing run, the finishing event sequences are precisely the linear extensions of the order defined by precedence in every finishing run. See [the two directions](out/preprint-inets/sec-causal.tex) and [a three-interaction example](learn/nets.md).

## Selected extensions

The later projects test how much of a computation an observer can recover. The following results fix the programs or matrices as well as the observer.

- **Upgrade cost.** For the [fixed installation benchmark](../TreeCalculus/IntRecNextPairNumeric.lean), the old driver and the driver selecting an upgraded state return the same query observations. Their strict costs are `157 + 688k` and `120920 + 628k`. The upgrade wins iff `k ≥ 2013` (`irnPairCrossover`).
- **Transfer of proofs.** [`n3pMatched_evidence`](../TreeCalculus/GatDescentPushCommonProof.lean) compares two translations with a common target and query. They disagree on the carried proof. The host checker accepts a separate proof by symmetry for the same query.
- **Quantum observation.** With the original adjoint as a fixed reference, the two [unitary completions](research/item12.md) give return probabilities 1 and 0 at inputs 5 and 6 despite agreeing on entry probabilities. Both give 1 at input 0. See [`qspReturn_observation`](../mathlib/TreeCalculusMathlib/QTreeSyncPushObservation.lean).
- **Inverse rewriting.** In [two separate net examples](research/IN.md), both fail the isolated inverse test modulo the chosen equivalence. Only one admits a common predecessor. These are experimental results under the stated reading of the rules.

## Browse the claims index by subject

The 67 entries below organize the [curated claims](../index/CLAIMS.md). Each link opens the statement, evidence and qualifications. **Checked** covers the statement. **Partly checked** includes an additional inference or standard result. **Argued** gives a reasoned proposal. Advice about an implementation is a separate reading. The results above include work beyond that selection.

### Running a program

[Which calls finish, and what do we learn from a timeout?](learn/evaluation.md)

<details>
<summary>Browse 6 claims</summary>

- [How lazy meaning constrains every successful evaluator](../index/CLAIMS.md#evaluationlazy-spec) · checked
- [What K-discard recovers and what it still misses](../index/CLAIMS.md#evaluationk-discard) · checked
- [When types guarantee a result](../index/CLAIMS.md#evaluationtotality) · checked
- [A reference evaluator and the disp test vectors](../index/CLAIMS.md#evaluationreference-evaluator) · checked
- [What a correct memo table preserves](../index/CLAIMS.md#evaluationmemo) · checked
- [When a step budget is sufficient](../index/CLAIMS.md#evaluationstep-budget) · checked

</details>

### Equality and changing code

[When can I substitute one program for another?](learn/equality.md)

<details>
<summary>Browse 5 claims</summary>

- [Comparing syntax and behaviour](../index/CLAIMS.md#equalitytwo-equalities) · checked
- [What a total test can decide](../index/CLAIMS.md#equalitydecidable-fragment) · partly checked
- [Which positions permit replacement](../index/CLAIMS.md#optimizerrewrite-positions) · checked
- [Removing work or introducing speculative work](../index/CLAIMS.md#optimizerrewrite-direction) · argued
- [What translation between universal languages preserves](../index/CLAIMS.md#interopuniversality-price) · partly checked

</details>

### Typing and recursion

[What may a recursive program assume about itself?](learn/recursion.md)

<details>
<summary>Browse 11 claims</summary>

- [The interpretation of type formers](../index/CLAIMS.md#checkertypes-to-line-up) · checked
- [Partial correctness by step count](../index/CLAIMS.md#recursionlob) · checked
- [Dependent functions and the later operator](../index/CLAIMS.md#recursionguarded-judgement) · checked
- [The partial correctness rule in disp steps](../index/CLAIMS.md#recursiondisp-units) · checked
- [Termination with an explicit cost recurrence](../index/CLAIMS.md#recursiontotal) · checked
- [Comparing recursive bodies one unfolding at a time](../index/CLAIMS.md#optimizerrelational-lob) · checked
- [Rewriting a recursive body without increasing cost](../index/CLAIMS.md#optimizerimprovement) · checked
- [Which logical laws hold for later](../index/CLAIMS.md#recursionguarded-logic) · checked
- [Producing every finite prefix of a stream](../index/CLAIMS.md#recursionstreams) · checked
- [Combining recursion rules and usage intervals](../index/CLAIMS.md#recursionone-judgement) · checked
- [Realizability with a time index](../index/CLAIMS.md#foundationsguarded-tripos) · checked

</details>

### Counting work

[What does each cost measure buy us?](learn/cost.md)

<details>
<summary>Browse 8 claims</summary>

- [Exact evaluation counts and growth](../index/CLAIMS.md#costexact) · checked
- [What disp charges for the two S shortcuts](../index/CLAIMS.md#schedulingdisp-cost) · checked
- [Bounding work by the number of copies](../index/CLAIMS.md#costcopy-bound) · checked
- [Which compiled copies a binder introduces](../index/CLAIMS.md#schedulingduplication-cost) · checked
- [A type discipline for linear running time](../index/CLAIMS.md#costcopy-typed) · checked
- [What a model of net duplication charges](../index/CLAIMS.md#schedulingnet-duplication) · checked
- [Copied volume, iteration and linear time](../index/CLAIMS.md#costvolume-iteration) · checked
- [Counting essential copies in compiled closures](../index/CLAIMS.md#costexact-essential-copies) · checked

</details>

### Scheduling and usage

[Which parts of a call can run together?](learn/cost.md)

<details>
<summary>Browse 10 claims</summary>

- [Relating work and span through copies](../index/CLAIMS.md#schedulingwork-span) · checked
- [Evidence for safely starting the second branch](../index/CLAIMS.md#schedulingstrictness) · checked
- [How often a closure can read an input](../index/CLAIMS.md#schedulingusage-grades) · checked
- [Strictness as a lower bound on use](../index/CLAIMS.md#schedulingstrictness-from-usage) · checked
- [A greedy schedule for certified work](../index/CLAIMS.md#schedulingbrent) · checked
- [Checking usage intervals](../index/CLAIMS.md#checkergrade-checker) · checked
- [Generalizing the arithmetic of grades](../index/CLAIMS.md#schedulinggeneral-grades) · checked
- [Limiting speculation with fuel](../index/CLAIMS.md#schedulingbounded-speculation) · checked
- [Comparing greedy schedules to every schedule](../index/CLAIMS.md#schedulingtwo-competitive) · checked
- [Cancelling unnecessary work](../index/CLAIMS.md#schedulingcancelling-speculation) · checked

</details>

### Reasoning with unknown inputs

[When does a single symbolic run cover every input?](learn/symbolic.md)

<details>
<summary>Browse 16 claims</summary>

- [Variables as hypotheses](../index/CLAIMS.md#checkerhypotheses-as-variables) · checked
- [Why checking a function needs evidence](../index/CLAIMS.md#checkerfunction-types-need-evidence) · checked
- [Filling holes without changing cost](../index/CLAIMS.md#checkersealing-parametricity) · checked
- [Calling a function supplied as a hypothesis](../index/CLAIMS.md#checkersealing-functions) · checked
- [Covering a data type by constructor cases](../index/CLAIMS.md#checkersealing-split) · checked
- [Splitting call answers at arbitrary depth](../index/CLAIMS.md#checkersplit-calls-depth) · checked
- [Reconstructing answers from a run](../index/CLAIMS.md#checkersplit-calls-free) · checked
- [Which stand-ins a walker may inspect](../index/CLAIMS.md#checkerwalker-model) · checked
- [Correspondence with a symbolic machine](../index/CLAIMS.md#checkersymbolic-machine) · checked
- [Conditions for reversing the simulation](../index/CLAIMS.md#checkersymbolic-reverse) · checked
- [Forming dependent types and checking eliminators](../index/CLAIMS.md#checkerform-walk) · checked
- [Induction evidence and quotient codes](../index/CLAIMS.md#checkerinduction-quotients) · checked
- [Matching runs that take different numbers of internal steps](../index/CLAIMS.md#checkerbisimulation) · checked
- [Progress and the depth of a search](../index/CLAIMS.md#checkerprogress) · checked
- [Bounds for induction search](../index/CLAIMS.md#checkersearch-termination) · checked
- [Checking formation in two phases](../index/CLAIMS.md#checkerform-two-phase) · checked

</details>

### Mathematical models

[Which equations and logical structures follow from the rules?](learn/models.md)

<details>
<summary>Browse 11 claims</summary>

- [The effective tripos and the step to the effective topos](../index/CLAIMS.md#foundationseffective-topos) · partly checked
- [Building models without function spaces](../index/CLAIMS.md#foundationscheap-models) · checked
- [Choosing an arity for the calculus](../index/CLAIMS.md#foundationsarity-three) · argued
- [Which theories come from tree-reflexive objects](../index/CLAIMS.md#foundationstheories) · checked
- [Quotients and projective objects](../index/CLAIMS.md#foundationsexactness) · partly checked
- [Completeness when the structure is weakened](../index/CLAIMS.md#foundationslax-completeness) · checked
- [Consistent equations for terms without a head normal form](../index/CLAIMS.md#foundationseasy-terms) · checked
- [Least models and lazy trees](../index/CLAIMS.md#foundationsleast-models) · checked
- [Equations common to strict models](../index/CLAIMS.md#foundationsstrict-theory) · checked
- [Partial computation as a category](../index/CLAIMS.md#foundationsturing-category) · checked
- [Exact comparison with numbered programs](../index/CLAIMS.md#foundationsexact-kleene) · checked

</details>

## Later research by subject

Browse [all 19 questions by subject](research/README.md). [Five worked examples](research/EXAMPLES.md) give concrete outcomes and link to the proofs. [General communication](research/N4.md) remains open. [Inverse net experiments](research/IN.md) have a separate audit.
