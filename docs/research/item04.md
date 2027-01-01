# How much memory does sharing save?

[All topics](README.md) · [Counting work](../learn/cost.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

If a calculation uses the same result twice, it can keep one copy and refer to it twice. That can make the final answer small. How much storage was needed while building and checking it?

## What we know

The evaluator stores linked values in a heap. A reader checks the format of incoming bits in at most their length plus three transitions. A separate validity test checks that accepted references can be expanded. For `n` output wires, the writer uses at most `8 + 8n` abstract words. It reaches that bound at completion. The evaluator also characterizes failure at a given fuel allowance.

## Where the result stops

The model never reclaims storage, so the peak equals the initial footprint plus everything allocated. Transition costs are assigned in abstract units. The degree-five bound uses one benchmark whose wrapper chooses fuel for a specific input shape. The wrapper can reject well-formed inputs.

## Next question

Can we count validation and reading back the answer in the same run? Compare repeated and fresh searches under an explicit rule for releasing unused storage. [Open problem on GitHub](https://github.com/maxinelevesque/tree-semantics/issues/4)

## Read the proof

Start with [ReflHeapPushForeignBits](../../TreeCalculus/ReflHeapPushForeignBits.lean). Separate recognizing the input format from [reading back the result](../../TreeCalculus/ReflHeapPushReadback.lean).

A workload to try · [Repeated proof search](item05.md)

<details>
<summary>Source files for Item04 · Shared recursion and concrete heap resources</summary>

**Library**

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

**Experiments outside the library**

- [ReflHeap15EvalCore](../../experiments/TreeCalculus/ReflHeap15EvalCore.lean)
- [ReflHeap15EvalPrefix](../../experiments/TreeCalculus/ReflHeap15EvalPrefix.lean)

</details>
