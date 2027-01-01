# What a measurement can miss

[Handbook](../README.md) · [Previous](nets.md) · [Glossary](../GLOSSARY.md)

This extension takes a familiar question from [program equality](equality.md) into a different mathematical setting. Two processes look identical under one test. Can a larger experiment distinguish them?

## Add first or square first?

Imagine two labelled outcomes, success and failure. Describe a state by a pair of **amplitudes**, one for each outcome. In general these numbers can be complex. For this example real numbers suffice. Squaring each magnitude gives its probability. The probabilities must add to one.

Take a positive number a with `a² = ½`. Compare the states `(a, a)` and `(a, −a)`. Each gives a half chance of each outcome. Measuring the flag and writing down its value loses the sign.

Instead, keep both components available and undo the operation that prepared the first state. A transformation that preserves lengths and angles is called **unitary**. Its inverse is its **adjoint**. The amplitude of returning to the starting point is the overlap with the reference state. For real pairs, multiply corresponding components and add.

| State before undoing | Return amplitude | Return probability |
| --- | --- | --- |
| `(a, a)` | `a² + a² = 1` | 1 |
| `(a, −a)` | `a² − a² = 0` | 0 |

This is **interference**. The two contributions can cancel because we combine them before squaring. The two-entry calculation illustrates the role of the success and failure parts of a larger vector.

## What is actually proved?

[`qspReturn_observation`](../../mathlib/TreeCalculusMathlib/QTreeSyncPushObservation.lean) compares two choices of a full unitary matrix that agree on the success rows. At inputs 5 and 6, each part carries half the probability. Applying one fixed reference inverse after each choice separates them perfectly. At input 0, changing the sign of the only occupied part changes the entire vector by a common sign. That change is invisible here.

**Try it.** Suppose success has probability ¾ and failure has probability ¼. Keep the same sign change and the same reference. What return probability do you predict?

<details>
<summary>Keep amplitudes and probabilities separate</summary>

The overlap is ¾ − ¼ = ½. The probability is ¼. Unequal weights leave a detectable difference but no longer give perfect separation. This variation is a calculation for the lesson.

</details>

The [research page](../research/item12.md) distinguishes this matrix observation from a circuit model and a two-stage channel with fresh storage. The proof does not supply a physical experiment or a tree program implementing the measurement.

[Next → Research by subject](../research/README.md) · [Result finder](../RESULTS.md)
