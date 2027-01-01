# How much work can run at once?

[Handbook](../README.md) · [Part III](../README.md#recursion-and-cost) · Lesson 10 of 13 · [Result](../RESULTS.md#recursion-and-parallel-cost) · [Paper](../PAPERS.md#recursion-and-parallel-scheduling)

Return to the [identity calculation](application.md#two-ways-to-do-nothing). Draw one box per use of a strict evaluation rule. The S rule needs two independent answers before the final application can proceed. Count the outer S itself once.

```text
               S
             /   \
          K @ z   y @ z
             \   /
          apply answers
```

**Work** counts all four boxes. **Span** counts the three boxes on a longest dependency path. **Copies** counts the one S that supplies z to two branches. These numbers apply to both identities. You can check the rows for S, K, leaf and stem in [`EvalP`](../../TreeCalculus/Parallel.lean).

## Bounds you can derive from a drawing

A single worker needs four unit steps. With two workers the middle boxes can run together, giving three rounds. A third worker cannot shorten the chain. In general, with p workers, a schedule needs at least the span and at least work divided by p, rounded up. A **greedy** scheduler starts ready work whenever a worker is available. [`SP.brent`](../../TreeCalculus/Schedule.lean) gives an upper bound for the series-parallel graphs in the scheduling paper. These graphs are built by putting smaller graphs end to end or side by side.

For strict calls, `EvalP.work_le` says

```text
work ≤ (copies + 1) × span
```

Only S introduces independent branches in these rules. If the copy count is zero, work equals span. A separate [size bound](../../TreeCalculus/Complexity.lean) accounts for the size of the original inputs and the result. Copying a large tree once and copying a leaf once contribute the same S count. Their copied **volume** differs.

## Why a compiler needs more information

In the [discard example](evaluation.md), starting both branches and waiting for both would lose an answer. A **strictness** certificate can justify evaluating a branch early by showing that it will be needed. Another option limits the speculative work with fuel.

A **usage grade** bounds how often code reads an input. A function that remembers the input for later is a *closure*. Counting the single mention of the input in its definition misses the reads made by calling the closure twice. The [usage proof](../out/preprint-scheduling/sec-usage.tex) tracks those reads. The [strictness argument](../out/preprint-scheduling/sec-strictness.tex) asks for a lower bound on demand as well.

## Change the counter

The language disp uses a shortcut and a different unit of work. Revisit `idT`. [In this model](../out/preprint-scheduling/sec-evaluation.tex), the outer S costs one step. Building `fork leaf z` on the left costs zero. The evaluator recognizes a constant function, skips the right branch and reads z directly. Total cost is one disp step. Compare [`idS_sealed`](../../TreeCalculus/Sealing.lean) with [`idS`](../../TreeCalculus/Reference.lean), the same tree as `idT`.

**Try it.** Triage costs one disp step. Building a stem or fork costs zero. What does the [triage identity](application.md) cost on a leaf, stem and fork?

<details>
<summary>Charge only the operations this evaluator counts</summary>

One step in all three cases. On a leaf, triage returns the answer immediately. On a stem it also rebuilds a stem. On a fork it builds a stem and then a fork. Strict evaluation counts these builds, giving one, two and three rules respectively. The [net compiler](nets.md) also charges for erasure.

</details>

[← Previous](recursion.md) · [Next → Running on a placeholder](symbolic.md) · [Glossary](../GLOSSARY.md)
