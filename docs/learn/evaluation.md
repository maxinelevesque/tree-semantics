# What if one branch never returns?

[Handbook](../README.md) · [Part I](../README.md#calculus-and-observation) · Lesson 3 of 13 · [Result](../RESULTS.md#meaning-and-equality) · [Paper](../PAPERS.md#meaning-and-cost)

To **evaluate** a call using the [rule card](application.md), finish every call required by the chosen row. To **reduce** an expression, find a piece matching a rewrite rule and replace it. You can often choose which piece to rewrite first. A **term** is an expression on which you can do this. It may still contain a variable or a pending call.

## A loop you can prove never finishes

Let `I` be [the first identity](application.md#two-ways-to-do-nothing) and `D = fork (stem I) I`. What happens when we run D on itself?

```text
D @ D  →  (I @ D) @ (I @ D)
```

Both inner calls return D. The final call therefore has to solve `D @ D` all over again. Suppose there were a finite [derivation](proofs.md) of this answer. Its last subcall would supply a smaller derivation of the very same answer. Even the smallest possible derivation would have to contain a smaller one. So there is none. The library calls D [`omegaT`](../../TreeCalculus/Eager.lean).

## A call with a useless branch

Now let `K = stem leaf`. Put the loop on the right of an S application.

```text
fork (stem K) D @ D
    → (K @ D) @ (D @ D)          S
    = (fork leaf D) @ (D @ D)    the same term in constructor notation
    → D                          K
```

K can discard a whole expression. The equals sign simply recognizes `△ △ D` as a fork in the [manuscript notation](application.md#other-presentations). Strict evaluation, by contrast, requires a slip showing that `D @ D` returns a tree. We just proved why that slip cannot exist.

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

[← Previous](proofs.md) · [Next → A program that inspects code](equality.md) · [Glossary](../GLOSSARY.md)
