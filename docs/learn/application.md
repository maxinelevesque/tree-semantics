# How to run any tree by hand

[Handbook](../README.md) · [Part I](../README.md#calculus-and-observation) · Lesson 1 of 13 · [Result](../RESULTS.md#which-calculus) · [Paper](../PAPERS.md#meaning-and-cost)

A tree is a finished value. An **application** is a request to do something with two such values. Write `a @ b` for “run a on b”. The sign is a pencil-and-paper convention for these lessons. Parentheses tell you which call supplies a value for another.

Compare `fork leaf z` with `leaf @ z`. The first already has two children. The second is a request that returns `stem z`. That distinction matters when we start counting steps.

## A rule card

Look at the program first. If it is a fork, look at its left child. Only the last three rows need to inspect the input.

| Program | Input | How to get the answer |
| --- | --- | --- |
| `leaf` | `z` | Return `stem z`. |
| `stem u` | `z` | Return `fork u z`. |
| `fork leaf y` | `z` | Return `y`. This rule is called K. |
| `fork (stem x) y` | `z` | Compute `a = x @ z` and `b = y @ z`, then compute `a @ b`. This is S. |
| `fork (fork w x) y` | `leaf` | Return `w`. |
| same | `stem u` | Compute `x @ u`. |
| same | `fork u v` | Compute `a = y @ u`, then `a @ v`. |

The last three rows together are **triage**. The children become arguments to the chosen branch. In the S row, both calls receive the *whole* input. If a required call never finishes, this eager procedure gives no answer.

## Two ways to do nothing

Abbreviate `stem leaf` by `K`. Giving K an argument makes a program that always returns that argument. So `K @ z` is `fork leaf z`. Give that result anything and you get `z` back.

Both identity programs in the [opening puzzle](../../README.md) have the form `fork (stem K) y`. Write down the three calls the S row requires.

| Call | `idT` with `y = leaf` | `idT'` with `y = K` |
| --- | --- | --- |
| `K @ z` | `fork leaf z` | `fork leaf z` |
| `y @ z` | `stem z` | `fork leaf z` |
| first result applied to second | `z` | `z` |

The middle answers differ. The final call discards precisely that difference. We never had to choose a particular `z`. That is why the calculation works for every tree.

**Try it.** Which of the three inputs `leaf`, `stem leaf` and `fork leaf leaf` makes `fork (fork leaf leaf) leaf` return a different tree from its input?

<details>
<summary>Follow each branch</summary>

None. The leaf branch returns a leaf. The stem branch applies a leaf to the child, rebuilding the stem. The fork branch applies a leaf to the left child and the resulting stem to the right child, rebuilding the fork. The same reasoning works for arbitrary children. This third identity uses no S.

</details>

## Other presentations

In the [manuscript](../out/synthesis/sec-calculus.tex), read `△` as `leaf` and juxtaposition as application grouped to the left. For tree values `u` and `v`, `△ u v` builds `fork u v`. This explains why the manuscript has five rewrite rules and [`Tree.Eval`](../../TreeCalculus/Algebra.lean) has seven clauses. The evaluator also records the two construction steps.

The manuscript compares this triage calculus with Barry Jay’s earlier three-rule presentation. The order in the sharing rule and the treatment of a fork differ. Check the rules before carrying a program or a timing calculation between presentations.

[← Previous](../START.md) · [Next → Reading a proof by induction](proofs.md) · [Glossary](../GLOSSARY.md)
