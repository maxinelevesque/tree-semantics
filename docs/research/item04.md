# Item04 · Shared recursion and concrete heap resources

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Explain when shared recursion gives a real implementation benefit, with same-run accounting for evaluation, graph representation, allocation and peak storage. A graph-size theorem alone does not justify a runtime implementation.

## What the evidence shows

The heap evaluator has a finite-fuel failure characterization. A bounded reader recognizes the wire syntax of foreign bits in at most their length plus three transitions. A separate validity check ensures accepted roots expand. The output layout has its own 8 + 8n bound.

## Limits

Costs label transitions in an immutable heap model. Nothing is reclaimed, so peak equals initial storage plus allocation. The degree-five envelope uses one benchmark and a wrapper that builds fuel for its argument shape. Some well-formed inputs fall outside this wrapper.

## Next question

Charge validation and output readback on the same run. Then compare retained and cold search on a growing workload, counting live space under an explicit reclamation rule.

## Start in the library

- [ReflHeapPushBinary](../../TreeCalculus/ReflHeapPushBinary.lean)
- [ReflHeapPushBinaryExact](../../TreeCalculus/ReflHeapPushBinaryExact.lean)
- [ReflHeapPushBinaryIO](../../TreeCalculus/ReflHeapPushBinaryIO.lean)
- [ReflHeapPushBinaryPeak](../../TreeCalculus/ReflHeapPushBinaryPeak.lean)
- [ReflHeapPushBinaryPolynomial](../../TreeCalculus/ReflHeapPushBinaryPolynomial.lean)
- [ReflHeapPushBitBound](../../TreeCalculus/ReflHeapPushBitBound.lean)
- [ReflHeapPushBitStore](../../TreeCalculus/ReflHeapPushBitStore.lean)
- [ReflHeapPushExamples](../../TreeCalculus/ReflHeapPushExamples.lean)
- [ReflHeapPushFailedEval](../../TreeCalculus/ReflHeapPushFailedEval.lean)
- [ReflHeapPushFailedPrepare](../../TreeCalculus/ReflHeapPushFailedPrepare.lean)
- [ReflHeapPushFailureExact](../../TreeCalculus/ReflHeapPushFailureExact.lean)
- [ReflHeapPushFailureWitness](../../TreeCalculus/ReflHeapPushFailureWitness.lean)
- [ReflHeapPushFixedQuant](../../TreeCalculus/ReflHeapPushFixedQuant.lean)
- [ReflHeapPushForeignBits](../../TreeCalculus/ReflHeapPushForeignBits.lean)
- [ReflHeapPushFuel](../../TreeCalculus/ReflHeapPushFuel.lean)
- [ReflHeapPushFuelRefine](../../TreeCalculus/ReflHeapPushFuelRefine.lean)
- [ReflHeapPushFuelTotal](../../TreeCalculus/ReflHeapPushFuelTotal.lean)
- [ReflHeapPushFull](../../TreeCalculus/ReflHeapPushFull.lean)
- [ReflHeapPushInputBits](../../TreeCalculus/ReflHeapPushInputBits.lean)
- [ReflHeapPushInputBitsRefine](../../TreeCalculus/ReflHeapPushInputBitsRefine.lean)
- [ReflHeapPushInstalled](../../TreeCalculus/ReflHeapPushInstalled.lean)
- [ReflHeapPushOutputBits](../../TreeCalculus/ReflHeapPushOutputBits.lean)
- [ReflHeapPushOutputResident](../../TreeCalculus/ReflHeapPushOutputResident.lean)
- [ReflHeapPushParseRefine](../../TreeCalculus/ReflHeapPushParseRefine.lean)
- [ReflHeapPushParseReject](../../TreeCalculus/ReflHeapPushParseReject.lean)
- [ReflHeapPushParseTotal](../../TreeCalculus/ReflHeapPushParseTotal.lean)
- [ReflHeapPushQuant](../../TreeCalculus/ReflHeapPushQuant.lean)
- [ReflHeapPushRaw](../../TreeCalculus/ReflHeapPushRaw.lean)
- [ReflHeapPushRawBounds](../../TreeCalculus/ReflHeapPushRawBounds.lean)
- [ReflHeapPushRawExact](../../TreeCalculus/ReflHeapPushRawExact.lean)
- [ReflHeapPushReadback](../../TreeCalculus/ReflHeapPushReadback.lean)
- [ReflHeapPushSource](../../TreeCalculus/ReflHeapPushSource.lean)
- [ReflHeapPushSourceRefine](../../TreeCalculus/ReflHeapPushSourceRefine.lean)
- [ReflHeapPushSourceResident](../../TreeCalculus/ReflHeapPushSourceResident.lean)
- [ReflHeapPushSourceTotal](../../TreeCalculus/ReflHeapPushSourceTotal.lean)
- [ReflHeapPushStoreRoundtrip](../../TreeCalculus/ReflHeapPushStoreRoundtrip.lean)

## Experiments outside the library

- [ReflHeap15EvalCore](../../experiments/TreeCalculus/ReflHeap15EvalCore.lean)
- [ReflHeap15EvalPrefix](../../experiments/TreeCalculus/ReflHeap15EvalPrefix.lean)
