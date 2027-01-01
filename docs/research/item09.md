# How much evidence does a refusal need?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

A program can refuse a dangerous request for a good reason and still lack the budget to prove that its refusal was safe. Where does the checker first accept the evidence?

## What we know

For a single claim about running a closed program, the ordinary proof representation and the one that shares repeated pieces fit exactly the same budgets under the assumption set `gpwAx0`. For some fuel value `n` that makes evaluation succeed, the bound is `n + 1 + f.size + x.size + 7 ≤ B`. Here `f` is the program, `x` its input and `B` the proof budget. The examples cross from rejection to acceptance at that threshold.

## Where the result stops

This equality concerns individual evaluation claims in two specific systems. An earlier construction starts with an accepted direct proof, adds an assumption and then applies a rule about provability called Löb’s rule. The resulting certificate is larger. Neither measure pays for searching for the proof or assembling it.

## Next question

What happens for an implication whose premise itself costs something to prove? Measure how much it costs to recover a direct proof.

## Read the proof

Start with [GatRefusalPushAtomic](../../TreeCalculus/GatRefusalPushAtomic.lean). Read the budget condition before looking at [how a proof is extracted](../../TreeCalculus/GatRefusalPushEliminate.lean).

Related question · [Why one expensive proof is inconclusive](item03.md)

<details>
<summary>Source files for Item09 · Affordable reflection and safe refusal</summary>

**Library**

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

</details>
