# Can two rewrites be undone together?

[All topics](README.md) · [Graph rewriting](../learn/nets.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

An interaction net is a graph of cells connected by wires. A step replaces a pair of connected cells. Imagine two different graphs that both reach the same result in one step. Is there an earlier graph that can reach either of them in one step? [See the two diagrams](EXAMPLES.md#why-can-two-failed-inverse-tests-have-different-outcomes).

## What we know

The library studies tree evaluation on nets, sharing, parallel schedules and reversible histories. A separate experiment compares two ways of reaching a graph. In both cases, looking at the pieces produced by the last step fails to identify a unique source. Yet the single-rule example has a common predecessor. The two-rule example has no common ancestor under the specified reading.

Renaming internal wires or spelling out a wire connection leaves weighted cell counts unchanged. The two-rule example goes from zero to one cell of kind `f` on either branch. The single-rule example goes from one to two. These are counts for the displayed examples.

[Follow the last cell through a wire](NET-MARKS.md). Coloring the newly produced cell distinguishes the histories in the single-rule example. In the two-rule example, both steps create the same `f`, but only one also creates the neighboring `e`. The single-rule outputs agree on every additive cell count even with the colors visible. A separate theorem checks a proposed common predecessor when a single presentation exposes the two complete outputs in separate positions.

## Where the result stops

Counts lose the identity of individual cells. There is a second subtlety about what counts as the same graph. The predicate `QuotientNoClash` compares outputs up to changes of presentation but requires literally identical inputs. Renaming a bound wire can defeat that test. The experiment uses `IsolatedInverse` to compare both ends up to equivalence. Its conclusions concern this reading of the rules and leave other interpretations of Proposition 6 open.

## Next question

For a literally reversible table with cell-producing rules, does disjointness of the two sets of new cells guarantee a joint presentation of both complete outputs? [Open problem on GitHub](https://github.com/maxinelevesque/tree-semantics/issues/1)

## Read the proof

Start with [IxRevSalNetSquare](../../experiments/TreeCalculus/IxRevSalNetSquare.lean). Follow `top`, `arm` and `bottom` to `net_square`. Compare the [two-rule obstruction](../../experiments/TreeCalculus/IxRevSalNetObstruction.lean) and [cell counts](../../experiments/TreeCalculus/IxRevSalNetCells.lean).

[Replay the experiments](../../experiments/README.md) · [Tree evaluation on nets](../../TreeCalculus/IxTreeEager.lean)

<details>
<summary>Source files for IN · Tree calculus on interaction nets</summary>

**Library**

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

**Experiments outside the library**

- [IxRevSalNetMarks](../../experiments/TreeCalculus/IxRevSalNetMarks.lean)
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

</details>
