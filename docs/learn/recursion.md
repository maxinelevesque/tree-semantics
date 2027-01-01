# Why a recursive call is allowed

[Handbook](../README.md) · [Previous](types.md) · [Glossary](../GLOSSARY.md)

Imagine a program that counts down. It returns a leaf on zero. Given a stem, it removes one layer and calls itself on the child. Why should we trust that second instruction? The very program we want to understand appears inside its own definition.

A **fixed point** of a recipe F behaves like what you get by giving F the finished program as its recursive helper. The library builds such programs from trees. Unfolding one layer exposes the recipe and costs work. The equation alone does little to tell us how many layers we will need.

## Three different promises

**Termination with a correct answer.** For our countdown, measure an input numeral by the number of stems. The [numeral encoding](programs.md) gives zero no stems at all. At zero the answer is immediate. At n + 1 the only recursive call has measure n, where we can use the result already proved. This is induction on a decreasing measure. If a base call costs at most b and each new layer adds at most c, the bounds start at b, b + c, b + 2c. After n layers the bound is b + nc. The [total recursion theorem](../../index/CLAIMS.md#recursiontotal) includes the work of unfolding in this accounting.

**A correct answer whenever one appears.** We can also induct on how much of a computation we observe. Imagine inspecting a successful call with a budget of ten steps. If one step has already been spent before the recursive call, that call can use at most nine. At index n the **later** operator `▷A` asks for A at all smaller indices. The [step-indexed argument](../out/preprint-scheduling/sec-recursion.tex) uses this gap to avoid assuming the very claim being proved. [`Tree.lob`](../../TreeCalculus/Further.lean) is a partial correctness result. A program that loops forever evades every finite test of its returned answers.

**A next answer whenever one is requested.** A stream can be infinite. Think of a program you can ask for a first value and a way to get the rest. A recipe that places a one before its recursive tail turns a guarantee of n available values into a guarantee of n + 1. By induction, any finite prefix is available. That is [productivity](../../TreeCalculus/Streams.lean).

**Try it.** Replace “place a one before the tail” with “return the recursive stream unchanged”. What part of the argument breaks?

<details>
<summary>Try to justify the first element</summary>

Starting with zero guaranteed elements gives zero again. The recipe preserves a promise but never strengthens it. The [stream counterexample](../../index/CLAIMS.md#recursionstreams) shows that its fixed point produces nothing.

</details>

For changing a recursive program, read the [relational rule](../../index/CLAIMS.md#optimizerrelational-lob) for comparing answers, then [improvement induction](../../index/CLAIMS.md#optimizerimprovement) for comparing costs. The [other Löb theorem](evidence.md) concerns proof certificates and has a different budget.

[Next → Cost and scheduling](cost.md) · [Result finder](../RESULTS.md)
