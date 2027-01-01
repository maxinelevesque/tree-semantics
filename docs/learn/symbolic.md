# How to run a program on an unknown input

[Handbook](../README.md) · [Previous](realizability.md) · [Glossary](../GLOSSARY.md)

You want to check that a program maps every number to a number. Running it on zero is tempting. But a program can recognize a leaf, return zero in that case, and return a fork on every stem. You need a way to keep the input genuinely unknown.

## A hole you can move but cannot open

Draw a square labelled h in place of the missing tree. Use the same label everywhere that value occurs. A **filling** chooses a tree for each label and replaces all its occurrences consistently.

| Call | What is known before filling h? |
| --- | --- |
| `leaf @ h` | The result is `stem h`. |
| `fork leaf leaf @ h` | The result is `leaf`. |
| `h @ leaf` | The rule depends on the missing program. |
| `fork (fork w x) y @ h` | The branch depends on the missing shape. |

The **sealed evaluator** in the model of [disp](../DISP.md), a language based on tree calculus, permits the first two. It refuses the last two. Refusal means that this approach needs more information. Some programs that it refuses finish on every concrete input.

There is a subtle read hidden in [K-discard](evaluation.md). Suppose the first branch of S produces `fork h y`. Is that a constant function of the form `fork leaf y`? The answer determines whether the second branch is needed. Treating h as a convenient fixed stand-in could silently change which work is performed.

[`EvalH.fill`](../../TreeCalculus/Sealing.lean) says that a successful sealed run gives a concrete run under **every** filling, with the filled result and exactly the same disp count. The related [open-term result](../../TreeCalculus/Meaning.lean), `Tree.uniform`, starts with reduction to a fixed closed tree. The sealed result can itself contain holes.

## When the input matters

For a number, split the possibilities into zero and a successor with a fresh unknown child. To justify this split you must show that every permitted number lands in one case and that no number lands in both. For an unknown function you may need to record a call and reason about its answer later. The [symbolic machine](../out/checker/sec-machine.tex) pauses at such requests. The [reverse simulation](../../index/CLAIMS.md#checkersymbolic-reverse) has additional conditions on the filling and the run.

**Try it.** Can a checker establish that the example in the first paragraph maps numbers to numbers by splitting once?

<details>
<summary>What the two branches show</summary>

It can refute the claim. The zero branch succeeds. Even without examining the child, the successor branch returns a fork outside the number type. A single concrete successor is enough for a counterexample.

</details>

For a proof about one particular implementation, check the distinction between the [model of a checker](../out/checker/sec-forming.tex) and [observations at a recorded revision](../DISP.md).

[Next → Proof budgets](evidence.md) · [Result finder](../RESULTS.md)
