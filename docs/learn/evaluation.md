# What if one branch never returns?

[Handbook](../README.md) · [Previous](proofs.md) · [Glossary](../GLOSSARY.md)

To **evaluate** a call using the [rule card](application.md), finish every call required by the chosen row. To **reduce** an expression, find a piece matching a rewrite rule and replace it. You can often choose which piece to rewrite first. A **term** is an expression on which you can do this. It may still contain a variable or a pending call.

## A call with a useless branch

Take a program `bad` that never returns on any argument. Such a tree exists. Write `K` for `stem leaf`. Consider this instance of S with an arbitrary tree `z`.

```text
fork (stem K) bad @ z
    → (K @ z) @ (bad @ z)
    → (fork leaf z) @ (bad @ z)
    → z
```

The last line uses the K rewrite. It can discard an entire *expression*, even one with no value. Try drawing the eager derivation for the first line. One of the slips you need says `bad @ z` returns a tree. There is no such slip.

Three questions now have precise, different answers.

| Question about this call | Answer |
| --- | --- |
| Can a sequence of rewrites expose a value? | Yes, as shown above. |
| Can strict evaluation (`Eval`) finish? | No. Both branches are required. |
| Can the evaluator with K-discard (`EvalD`) finish? | Yes. It checks the first answer and skips the second branch here. |

The shortcut recovers some missed answers. [Other terms still escape it](../../index/CLAIMS.md#evaluationk-discard).

## Why trust an answer?

If two rewrites lead in different directions, **confluence** says you can continue from both to a common expression. A **normal form** has no further rewrite available. Two normal forms reachable from the same expression must therefore coincide. This argument needs no promise that every strategy will reach one.

[`Tm.church_rosser`](../../TreeCalculus/Algebra.lean) and [`Tree.Eval.red`](../../TreeCalculus/Meaning.lean) connect these ideas. Each successful strict evaluation supplies a reduction. For the shortcut evaluator, see [`Eager.lean`](../../TreeCalculus/Eager.lean). The [meaning of an unfinished computation](models.md) will require a finer distinction between seeing part of a result and seeing all of it.

**Try it.** Suppose a test runner gives up after 100 steps. Which line of the table could you fill in from that observation alone?

<details>
<summary>What a timeout tells you</summary>

None of them. The evaluator could finish on step 101. With a proved step-budget evaluator, you can exclude runs that fit the stated allowance in that particular unit. [Inspect the budget theorem](../../index/CLAIMS.md#evaluationstep-budget).

</details>

[Next → Observing programs](equality.md) · [Result finder](../RESULTS.md)
