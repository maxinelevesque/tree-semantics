# Item01 · Shared evidence and persistent safe delegation

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Let an agent delegate and change its future procedures without rebuilding every prior justification. Efficient finite-task delegation is the intermediate milestone. Preserving a nontrivial commitment through genuine later changes is the larger goal.

## What the evidence shows

A fixed admission kernel checks compact evidence before executing an installed procedure. Across finite histories, actual returned states preserve the stated commitment, even when a later procedure changes the answer to the same request. One family has polynomial compact state and exponential expanded syntax.

## Limits

The histories are externally driven. The gap in syntax size says nothing by itself about runtime. The kernel, admissible procedures and starting conditions are fixed.

## Next question

Invalidate an assumption, pay to discover replacement evidence, and recertify a delegation or refuse it within a fixed budget.

## Start in the library

- [GatDagPushExecute](../../TreeCalculus/GatDagPushExecute.lean)
- [GatDagPushKernel](../../TreeCalculus/GatDagPushKernel.lean)
- [GatDagPushPersistentFamily](../../TreeCalculus/GatDagPushPersistentFamily.lean)
