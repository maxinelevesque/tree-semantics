# Tree semantics handbook

[Home](../README.md) · [Main results](RESULTS.md) · [Papers](PAPERS.md) · [Later research](research/README.md) · [Glossary](GLOSSARY.md)

**Start with [your first tree program](START.md).** One tree always returns the same answer. Another wraps its input in a new node. Find a test that tells them apart. Then try the harder problem of telling apart programs that agree on *every* input.

Follow the numbered lessons in order. Each has a calculation and a worked answer. The links after each group take you to the formal statements and the corresponding paper. No software is required.

## Calculus and observation

**Part I.** Two trees return the input unchanged. Build a third program that can tell them apart.

1. [The seven evaluation cases](learn/application.md) — run the two identities.
2. [Reading a proof by induction](learn/proofs.md) — establish why a call has at most one answer.
3. [Evaluation order](learn/evaluation.md) — construct a loop and discard it.
4. [Inspecting code](learn/equality.md) — choose an observation that reveals the difference.

[Meaning and equality](RESULTS.md#meaning-and-equality) · [Meaning and cost manuscript](PAPERS.md#meaning-and-cost)

## Programs and models

**Part II.** A compiler can replace one identity with another. Which promises must it keep?

5. [Writing programs](learn/programs.md) — compile an expression that uses its argument twice.
6. [Types](learn/types.md) — decide when a substitution is safe.
7. [Models](learn/models.md) — compare the information in two unfinished results.
8. [Realizability](learn/realizability.md) — follow a proof through a change of encoding.

[Models and computability](RESULTS.md#models-and-computability) · [Realizability results](RESULTS.md#realizability) · [Categorical semantics manuscript](PAPERS.md#categorical-semantics)

## Recursion and cost

**Part III.** Even a replacement that preserves answers can change how long a call takes.

9. [Recursion](learn/recursion.md) — prove a countdown finishes and a stream keeps producing values.
10. [Work and span](learn/cost.md) — count the steps that have to happen in sequence.

[Cost bounds](RESULTS.md#recursion-and-parallel-cost) · [Scheduling manuscript](PAPERS.md#recursion-and-parallel-scheduling)

## Checking and proofs

**Part IV.** What can a checker establish when it lacks an input or has a limited proof budget?

11. [Unknown inputs](learn/symbolic.md) — run the identities on a hole and see which one gets stuck.
12. [Bounded proof search](learn/evidence.md) — predict the outcome of two programs reading each other’s code.

[Symbolic checking](RESULTS.md#symbolic-checking) · [Bounded provability](RESULTS.md#bounded-provability) · [Checker manuscript](PAPERS.md#symbolic-evaluation) · [Bounded Löb manuscript](PAPERS.md#bounded-löb)

## Graph execution

**Part V.** The evaluator can discard a whole argument in one step. What work does a graph implementation have to do?

13. [Interaction nets](learn/nets.md) — follow the eraser through a tree and find two events that can trade places.

[Compiler and causal order](RESULTS.md#graph-execution) · [Interaction nets manuscript](PAPERS.md#interaction-nets)

## A problem to carry through the course

The [rule card exercise](learn/application.md) gives a third identity built with triage. Replace the original identity with this one. Predict which tests will notice. Try each row before opening the answer.

| Observer | What to compare |
| --- | --- |
| A caller | Returned trees on leaf, stem and fork inputs |
| A code reader | The complete input trees, then just their right children |
| A cost counter | Strict evaluation on the three shapes |
| A type checker | Which relation the replacement must preserve |

<details>
<summary>Compare the three identities</summary>

All three return the input. Literal equality distinguishes every pair. The probe sees only the right child, so it groups the triage identity with `idT` and separates `idT'`. In strict rule units the triage identity costs one on a leaf, two on a stem and three on a fork. The two S identities cost four on every input. The identities agree as functions on encoded numbers, but no two have equal code.

For a further check, explain why these counts alone cannot predict memory use or the number of graph interactions. [Change the unit](learn/nets.md).

</details>

## Extensions

The [19 later investigations](research/README.md) start from the core results. Read [five worked examples](research/EXAMPLES.md), or follow the observation problem into a new setting in [phase and measurement](learn/quantum.md). The [selected results](RESULTS.md#selected-extensions) specify what the programs and observers can see.

## Reference

- [Find a declaration](FIND.md) by topic, theorem name or statement. The [curated claims](RESULTS.md#browse-the-claims-index-by-subject) record which parts were checked.
- [Read the evidence](STATE.md) or [reproduce the checks](BUILDING.md). For comparisons with another language, identify the [disp revision](DISP.md) first.
