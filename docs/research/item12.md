# Can identical probabilities hide a difference?

[All topics](README.md) · [Phase and measurement](../learn/quantum.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

Two reversible transformations can give the same probabilities when measured immediately. A second operation can make their relative phases visible. [Try the calculation with two halves](EXAMPLES.md#which-experiment-can-detect-a-phase).

## What we know

Two ways of completing the same success operation to a unitary matrix agree on the success rows and on every entry probability. Apply the inverse of the original matrix after each choice. The original always returns to its starting input. The alternative returns with probability zero at inputs 5 and 6 and one elsewhere.

## Where the result stops

The measurement needs coherent access to both success and failure, a fixed reference and equal half-intensities at inputs 5 and 6. It is a matrix calculation. At input 0 the sign changes the whole state and is undetectable. The two-stage construction uses fresh failure registers and a specified table. Reusing a register that already records a failure would change the calculation.

The separate circuit model counts bits and logical gates that may have several controls. Its clock is an upper bound computed from the syntax.

## Next question

If the first stage records how it failed, which differences can an observer detect before and after that record is discarded? [Open problem on GitHub](https://github.com/maxinelevesque/tree-semantics/issues/5)

## Read the proof

Start with [QTreeSyncPushObservation](../../mathlib/TreeCalculusMathlib/QTreeSyncPushObservation.lean). Find `qspReturn_observation` and compare [the two-stage construction](../../mathlib/TreeCalculusMathlib/QTreeSyncPushTwoUnitary.lean).

Another question about lost information · [Undoing graph rewrites](IN.md)

<details>
<summary>Source files for Item12 · Coherent quantum control and synchronization</summary>

**Library**

- [QTreeSyncPushObservation](../../mathlib/TreeCalculusMathlib/QTreeSyncPushObservation.lean)
- [QTreeSync15Clock](../../TreeCalculus/QTreeSync15Clock.lean)
- [QTreeSync15Source](../../TreeCalculus/QTreeSync15Source.lean)
- [QTreeSyncPushCircuit](../../TreeCalculus/QTreeSyncPushCircuit.lean)
- [QTreeSyncPushHorizon](../../TreeCalculus/QTreeSyncPushHorizon.lean)
- [QTreeSyncPushResources](../../TreeCalculus/QTreeSyncPushResources.lean)
- [QTreeSyncPushSource](../../TreeCalculus/QTreeSyncPushSource.lean)
- [QTreeSync15Example](../../mathlib/TreeCalculusMathlib/QTreeSync15Example.lean)
- [QTreeSync15Power](../../mathlib/TreeCalculusMathlib/QTreeSync15Power.lean)
- [QTreeSyncPushAmbiguity](../../mathlib/TreeCalculusMathlib/QTreeSyncPushAmbiguity.lean)
- [QTreeSyncPushCircuitDenote](../../mathlib/TreeCalculusMathlib/QTreeSyncPushCircuitDenote.lean)
- [QTreeSyncPushDenote](../../mathlib/TreeCalculusMathlib/QTreeSyncPushDenote.lean)
- [QTreeSyncPushExample](../../mathlib/TreeCalculusMathlib/QTreeSyncPushExample.lean)
- [QTreeSyncPushFailure](../../mathlib/TreeCalculusMathlib/QTreeSyncPushFailure.lean)
- [QTreeSyncPushFailureUnitary](../../mathlib/TreeCalculusMathlib/QTreeSyncPushFailureUnitary.lean)
- [QTreeSyncPushMachine](../../mathlib/TreeCalculusMathlib/QTreeSyncPushMachine.lean)
- [QTreeSyncPushMachineBound](../../mathlib/TreeCalculusMathlib/QTreeSyncPushMachineBound.lean)
- [QTreeSyncPushMachineClock](../../mathlib/TreeCalculusMathlib/QTreeSyncPushMachineClock.lean)
- [QTreeSyncPushPower](../../mathlib/TreeCalculusMathlib/QTreeSyncPushPower.lean)
- [QTreeSyncPushRetime](../../mathlib/TreeCalculusMathlib/QTreeSyncPushRetime.lean)
- [QTreeSyncPushTree](../../mathlib/TreeCalculusMathlib/QTreeSyncPushTree.lean)
- [QTreeSyncPushTwoUnitary](../../mathlib/TreeCalculusMathlib/QTreeSyncPushTwoUnitary.lean)

</details>
