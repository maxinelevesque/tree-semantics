# A handbook of tree semantics

[Home](../README.md) · [Manuscript guide](PAPERS.md) · [Results by question](RESULTS.md) · [Glossary](GLOSSARY.md) · [Library search](FIND.md)

A tree can be a value, an instruction or a piece of code that another program reads. The original work asks how to give these trees a mathematical meaning, when one program can replace another, and how to account for the work of running them. Later projects use the answers to study proof budgets, changes of language, networks and reversible computation.

Start with a pencil. No installation is needed. Each lesson includes a calculation to try, a folded answer and a route to the underlying argument. In a Lean file, search for the short name shown in the lesson. You can read the statement above `:= by` before learning the proof language.

## First sitting

1. [Draw and run a constant program](START.md). Change its input, then change the program.
2. [Learn the seven evaluation cases](learn/application.md). Keep the rule card open. Run two different identity programs and circle the step where they disagree internally.
3. [Read a proof](learn/proofs.md). Learn the symbols for “every” and “some”, and explain why a unique answer can still be missing.
4. [Try a branch that never finishes](learn/evaluation.md). Decide which evaluator can skip it.
5. [Build a program that reads code](learn/equality.md). Return to the opening question and explain how every input test can agree yet the programs can be distinguished.

If you can explain which of the two trees is the **program** in `probe @ idT` and in `idT @ probe`, you have the key distinction. The first call examines a piece of code. The second returns the probe unchanged.

## The main development

Read across a row for a short course, or follow the Next links through the whole sequence. The right column leads to the original publication manuscripts. The [paper guide](PAPERS.md) identifies where they overlap.

| What you want to understand | Lessons, in order | Read alongside |
| --- | --- | --- |
| How a programming language emerges from trees | [Writing programs and computability](learn/programs.md) → [Types and safe replacement](learn/types.md) | [Meaning and cost](PAPERS.md#meaning-and-cost) |
| What a recursive program promises | [Fixed points and streams](learn/recursion.md) → [Work, use and scheduling](learn/cost.md) | [Recursion and parallel scheduling](PAPERS.md#recursion-and-parallel-scheduling) |
| What mathematical world the rules describe | [Partial information and models](learn/models.md) → [Realizability and categories](learn/realizability.md) | [Categorical semantics](PAPERS.md#categorical-semantics) |
| How to check a function without knowing its input | [Types](learn/types.md) → [Sealed values and case splits](learn/symbolic.md) | [Symbolic evaluation](PAPERS.md#symbolic-evaluation) |
| How a program reasons about another program | [Proofs](learn/proofs.md) → [Recursion](learn/recursion.md) → [Bounded proof search and games](learn/evidence.md) | [Bounded Löb](PAPERS.md#bounded-löb) |
| How a graph implements a call | [Work and span](learn/cost.md) → [Interaction nets and causal order](learn/nets.md) | [Interaction nets](PAPERS.md#interaction-nets) |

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

## Beyond the papers

The [result finder](RESULTS.md) groups the core claims and links to their evidence. For work outside that selection, [search the full declaration inventory](FIND.md). The [historical disp guide](DISP.md) separates language comparisons by revision.

The [later research questions](research/README.md) can be read independently. Start with [five worked examples](research/EXAMPLES.md), or try [phase and measurement](learn/quantum.md) for a new version of the observation problem. For each question, identify what an observer receives, what the program computes and which cost is being counted. Then check the [evidence](STATE.md) before carrying the conclusion into a different setting.
