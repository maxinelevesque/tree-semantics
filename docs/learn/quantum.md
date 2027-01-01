# What a measurement can miss

[Handbook](../README.md) · [Extension](../README.md#extensions) · [Result](../RESULTS.md#selected-extensions) · [Glossary](../GLOSSARY.md)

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

**Try it.** Change both states to give success probability ¾ and failure probability ¼. The new reference is `(√3/2, 1/2)`. Test `(√3/2, −1/2)` against it. Then keep the test state and switch back to the original reference `(1/√2, 1/√2)`. Does the answer change?

<details>
<summary>Multiply corresponding amplitudes before adding</summary>

With the new reference the overlap is `¾ − ¼ = ½`. The return probability is `¼`.

With the original reference the overlap is `(√3 − 1)/(2√2)`. Squaring gives `(2 − √3)/4`, about 0.067. The test state is identical in both trials. Changing which operation you undo changes the question the measurement answers.

These two variations are calculations for the lesson.

</details>

The [research page](../research/item12.md) distinguishes this matrix observation from a circuit model and a two-stage channel with fresh storage. The proof does not supply a physical experiment or a tree program implementing the measurement.

[More on the phase experiment](../research/item12.md) · [All investigations](../research/README.md)
