# Why a recursive call is allowed

[Handbook](../README.md) · [Part III](../README.md#recursion-and-cost) · Lesson 9 of 13 · [Result](../RESULTS.md#recursion-and-parallel-cost) · [Paper](../PAPERS.md#recursion-and-parallel-scheduling)

Imagine a program that counts down. It returns a leaf on zero. Given a stem, it removes one layer and calls itself on the child. Why should we trust that second instruction? The very program we want to understand appears inside its own definition.

A **fixed point** of a recipe F behaves like what you get by giving F the finished program as its recursive helper. The library builds such programs from trees. Unfolding one layer exposes the recipe and costs work. The equation alone does little to tell us how many layers we will need.

## Three different promises

**Termination with a correct answer.** Call the finished countdown C. Follow the recursive calls for the numeral two. Each row describes one call, which may itself take many evaluation steps.

| Input to C | Size in nodes | What is left to do? |
| --- | ---: | --- |
| `stem (stem leaf)` | 3 | Return the answer of C on `stem leaf`. |
| `stem leaf` | 2 | Return the answer of C on `leaf`. |
| `leaf` | 1 | Return `leaf`. |

Read upwards to justify each answer from a smaller input. This is induction on a decreasing measure. To bound work, let c cover one layer including the work of unfolding. The last row costs at most c, the middle at most 2c and the first at most 3c. [`count_total`](../../TreeCalculus/Total.lean) proves the bound `c(n + 1)` on numeral n with `c = overhead countBody + 34` in disp steps. The [loop](evaluation.md) lacks exactly this decrease. Its recursive call receives the entire original input.

**A correct answer whenever one appears.** We can also induct on how much of a computation we observe. Imagine inspecting a successful call with a budget of ten steps. If one step has already been spent before the recursive call, that call can use at most nine. At index n the **later** operator `▷A` asks for A at all smaller indices. The [step-indexed argument](../out/preprint-scheduling/sec-recursion.tex) uses this gap to avoid assuming the very claim being proved. [`Tree.lob`](../../TreeCalculus/Further.lean) is a partial correctness result. A program that loops forever evades every finite test of its returned answers.

**A next answer whenever one is requested.** A stream can be infinite. Think of a program you can ask for a first value and a way to get the rest. A recipe that places a one before its recursive tail turns a guarantee of n available values into a guarantee of n + 1. By induction, any finite prefix is available. That is [productivity](../../TreeCalculus/Streams.lean).

**Try it.** Replace “place a one before the tail” with “return the recursive stream unchanged”. What part of the argument breaks?

<details>
<summary>Try to justify the first element</summary>

Starting with zero guaranteed elements gives zero again. The recipe preserves a promise but never strengthens it. The [stream counterexample](../../index/CLAIMS.md#recursionstreams) shows that its fixed point produces nothing.

</details>

For changing a recursive program, read the [relational rule](../../index/CLAIMS.md#optimizerrelational-lob) for comparing answers, then [improvement induction](../../index/CLAIMS.md#optimizerimprovement) for comparing costs. The [other Löb theorem](evidence.md) concerns proof certificates and has a different budget.

[← Previous](realizability.md) · [Next → Work, span, copying and demand](cost.md) · [Glossary](../GLOSSARY.md)
