# Results by question

[Handbook](README.md) · [Original manuscripts](PAPERS.md) · [Search every declaration](FIND.md)

## Six starting points in the main development

| Question | A result to look for | Where to read it |
| --- | --- | --- |
| Can two rewrites yield different finished trees? | Convertible terms have a common reduct. Compare normal forms using `church_rosser`. | [Reduction](../TreeCalculus/Algebra.lean) |
| Can trees express every partial recursive function? | `church_turing` gives both directions on numeral graphs. | [Computability](../TreeCalculus/Machine.lean) |
| Can a compiler expose useful parallelism? | `work_le` bounds work by span times one plus the S count. | [Parallel evaluation](../TreeCalculus/Parallel.lean) |
| Can one run represent many? | `EvalH.fill` preserves the result under filling and the disp step count. | [Sealing](../TreeCalculus/Sealing.lean) |
| What do proof-searching programs decide? | `gpbTable` gives the ordered encounters under its threshold hypothesis. | [Bot outcomes](../TreeCalculus/GatPrudentBotGames.lean) |
| What does a graph implementation charge? | `exact_cost` fixes the number of interactions for finishing eager compilations of strict calls. | [Net costs](../TreeCalculus/IxTreeCost.lean) |

## Browse the claims index by subject

The 67 entries below organize the [curated claims](../index/CLAIMS.md). Each link opens the statement, evidence and qualifications. **Checked** covers the statement. **Partly checked** includes an additional inference or standard result. **Argued** gives a reasoned proposal. Advice about an implementation is a separate reading. The six starting points above include work beyond that selection.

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

The [research guide](research/README.md) explains each question and its scope. The communication question is open. The inverse net examples have their own experiment checks.

### Programs, time and memory

- [When is it worth replacing a program?](research/item06.md)
- [When can a search reuse old work?](research/item05.md)
- [How much memory does sharing save?](research/item04.md)
- [Can a program check its own resource bounds?](research/item11.md)
- [What changes when a program can ask an oracle?](research/item10.md)

### Proofs and decisions

- [Can a program safely delegate a decision?](research/item01.md)
- [What fits in a proof budget?](research/item03.md)
- [What can a checker prove about itself?](research/item07.md)
- [How much evidence does a refusal need?](research/item09.md)
- [How can a decision adapt to a reply?](research/item08.md)

### Agents, messages and networks

- [What counts as the same behavior?](research/N0.md)
- [Can local agreements conflict around a cycle?](research/N1.md)
- [Can a network explain why a test stopped?](research/N2.md)
- [Can different proof systems cooperate?](research/item02.md)
- [Can a proof survive a change of language?](research/N3.md)
- [What does receiving a message establish?](research/N4.md)
- [Can a message change what a receiver does?](research/N5.md)

### Graphs and reversible computation

- [Can two rewrites be undone together?](research/IN.md)
- [Can two transformations with identical probabilities be told apart?](research/item12.md)
