# Item09 · Affordable reflection and safe refusal

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Determine whether an original proof-based parent can afford to certify a genuinely safe successor whose safety consists in refusing a bad proposal. This is a quantitative reflection/licensing question, not just malformed-input rejection.

## What the evidence shows

Under gpwAx0, ordinary and shared proofs of a closed evaluation atom fit exactly the same budgets. Some successful fuel n must satisfy n + 1 + f.size + x.size + 7 ≤ B. A family of true safety claims flips from rejection to acceptance at this boundary.

## Limits

The earlier funded family starts with a direct proof and weakens it to form the reflection premise. Its larger Löb certificate demonstrates the pipeline and saves no proof nodes. Fuel and proof size measure different things. Neither prices the search or the assembler.

## Next question

Test an implication whose antecedent has a measured cost. Determine the overhead of extracting a direct proof before looking for a separation beyond atoms.

## Start in the library

- [GatDagRef15](../../TreeCalculus/GatDagRef15.lean)
- [GatDagRef15LobRuntime](../../TreeCalculus/GatDagRef15LobRuntime.lean)
- [GatDagRef15RecursiveProgram](../../TreeCalculus/GatDagRef15RecursiveProgram.lean)
- [GatRefusalCheapDagLob](../../TreeCalculus/GatRefusalCheapDagLob.lean)
- [GatRefusalPushAssemble](../../TreeCalculus/GatRefusalPushAssemble.lean)
- [GatRefusalPushAtomic](../../TreeCalculus/GatRefusalPushAtomic.lean)
- [GatRefusalPushBasic](../../TreeCalculus/GatRefusalPushBasic.lean)
- [GatRefusalPushBridge](../../TreeCalculus/GatRefusalPushBridge.lean)
- [GatRefusalPushEliminate](../../TreeCalculus/GatRefusalPushEliminate.lean)
- [GatRefusalPushFamily](../../TreeCalculus/GatRefusalPushFamily.lean)
- [GatRefusalPushHelpers](../../TreeCalculus/GatRefusalPushHelpers.lean)
- [GatRefusalPushNative](../../TreeCalculus/GatRefusalPushNative.lean)
- [GatRefusalPushPrepare](../../TreeCalculus/GatRefusalPushPrepare.lean)
- [GatRefusalPushPrepareCost](../../TreeCalculus/GatRefusalPushPrepareCost.lean)
- [GatRefusalPushPrepareProgram](../../TreeCalculus/GatRefusalPushPrepareProgram.lean)
- [GatRefusalPushPreparedFamily](../../TreeCalculus/GatRefusalPushPreparedFamily.lean)
- [GatRefusalPushPreparedPipeline](../../TreeCalculus/GatRefusalPushPreparedPipeline.lean)
- [GatRefusalPushProducer](../../TreeCalculus/GatRefusalPushProducer.lean)
- [GatRefusalPushReuse](../../TreeCalculus/GatRefusalPushReuse.lean)
- [GatRefusalPushSeal](../../TreeCalculus/GatRefusalPushSeal.lean)
- [GatRefusalPushTotal](../../TreeCalculus/GatRefusalPushTotal.lean)
