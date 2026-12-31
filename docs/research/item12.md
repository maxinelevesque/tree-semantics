# Item12 · Coherent quantum control and synchronization

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Connect reversible tree syntax, quantum denotation, actual evaluation, finite registers and circuits. Finite constructive synchronization is the intermediate milestone toward reflective quantum computation. Contractions require explicit failure sectors.

## What the evidence shows

Two unitary completions have identical success rows and entry probabilities. Apply the original adjoint after either completion and measure return to the clean input. The original returns with probability one. The alternative gives zero at ports 5 and 6 and one everywhere else.

## Limits

This matrix calculation detects disagreement with a fixed reference. It uses coherent access to success and failure and equal half-intensities at the two valid ports. There is no tree implementation of this measurement. At malformed input 0 the sign is global. One clean use of the original completion does not justify iterating it on a dirty register. The separate two-stage construction uses fresh failure registers and a stipulated table.

The circuit construction counts multi-controlled logical primitives and bits. Its clock is a syntactic upper bound.

## Next question

Carry the observation through the two-stage construction. Compare access to retained failure history with discarding that history before measurement.

## Start in the library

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
