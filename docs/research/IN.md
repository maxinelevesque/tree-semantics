# IN · Tree calculus on interaction nets

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Run tree calculus on interaction nets and say exactly what that buys: confluence from the substrate, an exact cost model, causal time, sharing and reversibility, each checked against the tree semantics. Independent net framework under TreeCalculus.Ix. Disp-related results are marked [disp].

## What the evidence shows

The modular net development connects evaluation, sharing, causal schedules and reversible histories. A separate experiment compares two peaks. Both fail isolated inverse uniqueness. The singleton peak has a common predecessor. Under the literal clash test with quotient steps the two-rule peak has no common ancestor.

## Limits

The weighted number of agents survives renaming and wire indirection. Counting f gives 0 → 1 on each nonclosing arm and 1 → 2 on each closing arm. These six counts distinguish the examples. They give neither a general step law nor a way to identify individual occurrences or decide closure. The asymmetric predicate `QuotientNoClash` compares outputs up to equivalence but inputs by literal equality. Even a bound-name change defeats it. The two-sided test here is `IsolatedInverse`. These examples settle no general reading of Proposition 6.

## Next question

Track each produced cell through changes of representative. Determine whether disjoint occurrences always give a common predecessor, or find a disjoint pair that fails.

## Start in the library

- [CausalTriposLater](../../TreeCalculus/CausalTriposLater.lean)
- [IxConfluence](../../TreeCalculus/IxConfluence.lean)
- [IxCore](../../TreeCalculus/IxCore.lean)
- [IxEventRounds](../../TreeCalculus/IxEventRounds.lean)
- [IxLazySharing](../../TreeCalculus/IxLazySharing.lean)
- [IxRevHistRecover](../../TreeCalculus/IxRevHistRecover.lean)
- [IxRevSalRepairContainmentObstruction](../../TreeCalculus/IxRevSalRepairContainmentObstruction.lean)
- [IxRevSalRepairContainmentPlus](../../TreeCalculus/IxRevSalRepairContainmentPlus.lean)
- [IxShare](../../TreeCalculus/IxShare.lean)
- [IxTreeAdequateGeneral](../../TreeCalculus/IxTreeAdequateGeneral.lean)
- [IxTreeCost](../../TreeCalculus/IxTreeCost.lean)
- [IxTreeEager](../../TreeCalculus/IxTreeEager.lean)
- [LtcNetSoundStrict](../../TreeCalculus/LtcNetSoundStrict.lean)
- [PcaGoiCompare](../../TreeCalculus/PcaGoiCompare.lean)
- [PcaGoiOverSet](../../TreeCalculus/PcaGoiOverSet.lean)

## Experiments outside the library

- [IxRevSalNetCells](../../experiments/TreeCalculus/IxRevSalNetCells.lean)
- [IxRevSalNet](../../experiments/TreeCalculus/IxRevSalNet.lean)
- [IxRevSalNetAlphaControl](../../experiments/TreeCalculus/IxRevSalNetAlphaControl.lean)
- [IxRevSalNetAncestry](../../experiments/TreeCalculus/IxRevSalNetAncestry.lean)
- [IxRevSalNetConnections](../../experiments/TreeCalculus/IxRevSalNetConnections.lean)
- [IxRevSalNetObstruction](../../experiments/TreeCalculus/IxRevSalNetObstruction.lean)
- [IxRevSalNetPeak](../../experiments/TreeCalculus/IxRevSalNetPeak.lean)
- [IxRevSalNetRenaming](../../experiments/TreeCalculus/IxRevSalNetRenaming.lean)
- [IxRevSalNetSquare](../../experiments/TreeCalculus/IxRevSalNetSquare.lean)
- [IxRevSalNetSupport](../../experiments/TreeCalculus/IxRevSalNetSupport.lean)
- [IxRevSalNetSyntax](../../experiments/TreeCalculus/IxRevSalNetSyntax.lean)
- [IxRevSalNetTable](../../experiments/TreeCalculus/IxRevSalNetTable.lean)
- [IxRevSalNetUniform](../../experiments/TreeCalculus/IxRevSalNetUniform.lean)
- [IxRevSalNetVariants](../../experiments/TreeCalculus/IxRevSalNetVariants.lean)
- [IxRevSalNetWireValue](../../experiments/TreeCalculus/IxRevSalNetWireValue.lean)
