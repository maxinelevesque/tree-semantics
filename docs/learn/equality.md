# What can another program observe?

[Handbook](../README.md) · [Part I](../README.md#calculus-and-observation) · Lesson 4 of 13 · [Result](../RESULTS.md#meaning-and-equality) · [Paper](../PAPERS.md#meaning-and-cost)

The [two identities](application.md#two-ways-to-do-nothing) return exactly the same tree for every input. That settles one possible question about equality. Try asking a different one. If we send their code to a program that expects data, will it give us the same answer?

## Build a probe

Mark the right child of each program. For `idT` it is `leaf`. For `idT'` it is `stem leaf`. To tell the two cases apart, choose two different trees as answer labels, called [`tt` and `ff`](../../TreeCalculus/Algebra.lean) in the library. Here `tt` is `stem leaf` and `ff` is `leaf`.

First build `D = fork (fork tt (fork leaf ff)) leaf`. Use the triage rows of the rule card.

- On a leaf, D returns `tt`.
- On a stem with child `u`, D runs `fork leaf ff` on `u`. That returns `ff`.

These are the only two cases we need. Now build `probe = fork (fork leaf leaf) (fork leaf D)`. When its input is a fork it receives the two children in order.

```text
probe @ (fork left right)
    → ((fork leaf D) @ left) @ right
    → D @ right
```

The first application throws away the left child. The second uses the distinction we found in the drawings. Compare the four lines of reasoning with the four parts of [`intensional_observation`](../../TreeCalculus/Meaning.lean).

## Three questions about equality

1. **Same code?** Compare the outer constructors, then their children recursively. Finite trees make this a terminating procedure.
2. **Same behaviour on calls?** For every input and every candidate output, the first program returns that output exactly when the second does. [`BehEq`](../../TreeCalculus/Programs.lean) also compares where the programs fail to return.
3. **Interchangeable in a particular expression?** Imagine leaving a hole in the expression and plugging in each program. A caller that inspects the hole can distinguish the identities. A caller that only applies it to the same fixed tree gets the same result.

There is a strong limit on automatic tests. [`Tree.rice`](../../TreeCalculus/Programs.lean) says that a Boolean test written as a tree, terminating on every tree and giving the same answer to programs with the same behaviour, must be constant. This leaves room for useful tests that demand extra evidence or operate on a limited class of inputs.

**Try it.** Which condition fails for a test of literal equality with `idT`?

<details>
<summary>Use the second identity</summary>

The test accepts `idT` and rejects `idT'`. It terminates, but fails to respect behaviour. The restriction on what a caller can observe is exactly what we will express with types.

</details>

[← Previous](evaluation.md) · [Next → From variables to tree programs](programs.md) · [Glossary](../GLOSSARY.md)
