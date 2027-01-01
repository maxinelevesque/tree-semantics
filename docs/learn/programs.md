# From expressions to computable functions

[Handbook](../README.md) · [Part II](../README.md#programs-and-models) · Lesson 5 of 13 · [Result](../RESULTS.md#models-and-computability) · [Paper](../PAPERS.md#meaning-and-cost)

We have been building trees by hand. How would you write a program with an argument called x? Start by imagining an expression that uses x twice.

```text
(leaf @ x) @ x
```

Give x the value `stem leaf`. The inner call builds a stem above it. The outer call builds a fork with two copies of `stem leaf`. More generally this expression returns `fork x x`.

## A program without a variable name

Our S rule can supply the same argument to two calls. Take `I` to be the first identity. Use the tree `fork (stem leaf) I` as the program.

```text
fork (stem leaf) I @ z
    → (leaf @ z) @ (I @ z)
    → (stem z) @ z
    → fork z z
```

## What the compiler actually builds

**Bracket abstraction** turns an expression with a free variable into a program that accepts its value as input. The tree we just wrote is a shortcut. To reconstruct the library’s [`Expr.lam`](../../TreeCalculus/Programs.lean), abbreviate `fork (stem p) q` as `S(p,q)`. For this example the compiler uses three instructions.

| Expression | Program the compiler builds |
| --- | --- |
| The argument x | The identity I |
| A constant a | `fork leaf a` |
| An application | `S(p,q)` where p and q are the programs for its two parts |

Working from the innermost call outwards, `leaf @ x` becomes `S(fork leaf leaf,I)`. So `(leaf @ x) @ x` compiles to `S(S(fork leaf leaf,I),I)`. Compare that with our `S(leaf,I)`.

**Try it.** Can you replace the inner `S(fork leaf leaf,I)` by `leaf`? Choose an observation before answering.

<details>
<summary>Compare the result, the code and the strict rule count</summary>

On z the two branches return `leaf` and z. Applying the first to the second returns `stem z`, just as `leaf` would. The trees have different shapes. The inner S costs seven strict rules (one S, one K, four for I and one leaf application). The replacement costs one. We save six rules in the outer program without changing its answers. A code reader can still notice the change.

</details>

The [abstraction theorems](../out/synthesis/sec-programs.tex) relate evaluating the expression to applying the compiled closure in both directions. They guarantee agreement on answers. The cost comparison above comes from counting the individual calls.

## How much can trees compute?

Encode n by a leaf under n stems. For each program, write down the pairs `(m,r)` for which running it on numeral m gives numeral r. This set is its **numeral graph**. Here “graph” means a collection of input/output pairs. An input can have no entry.

A familiar mathematical description of algorithms on numbers starts with simple functions such as zero, successor and picking an argument. We can compose functions, repeat a step by recursion on a number, and search for the first number satisfying a computable test. Search may run forever. These operations give the **partial recursive functions**.

[`Tree.church_turing`](../../TreeCalculus/Machine.lean) compares two precise descriptions of computation in both directions.

- Every partial recursive program has a tree with exactly its numeral graph. On numeral inputs this tree only returns numerals when it returns.
- Every tree has a partial recursive program with exactly its numeral graph. One way back encodes trees as numbers, simulates application and decodes a numeral result.

The correspondence concerns answers. The encoding can change size, execution time and which details another program can inspect.

**Try it.** What is the numeral graph of `fork leaf (fork leaf leaf)`?

<details>
<summary>Check the shape of the output</summary>

It is empty. Every input gets an immediate answer, but the answer is always a fork. The same empty numeral graph could arise from a program that never finishes. Compare `tree_fn_partrec_fork` beside the theorem with [behaviour on all trees](equality.md).

</details>

[← Previous](equality.md) · [Next → Types and safe replacement](types.md) · [Glossary](../GLOSSARY.md)
