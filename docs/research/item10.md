# What changes when a program can ask an oracle?

[All topics](README.md) · [Computability](../learn/programs.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

Suppose a program can ask a helper for the answer to a numerical question. In the source language, each call to this oracle is one abstract request. What does it take to run the same computation as a tree?

## What we know

For a computable oracle, the compiler builds a tree specialized to that helper. The tree receives the program and input when it runs. The partial version allows a helper that may never return, provided it is partial recursive. For a given source execution the work and sequence of queries are determined.

## Where the result stops

The helper is built into the tree. The result supplies no way to run an arbitrary noncomputable oracle. The source model charges zero work for a query. The tree result guarantees some evaluation cost without bounding it. In the producer and consumer example an equation connects two separate runs.

## Next question

How much does a nonconstant helper cost? Compare the same program, input and sequence of queries in both models.

## Read the proof

Start with [PcaOraclePushDynamic](../../mathlib/TreeCalculusMathlib/PcaOraclePushDynamic.lean). Check which arguments are supplied at runtime, then compare [the tree implementation](../../mathlib/TreeCalculusMathlib/PcaOraclePushTree.lean).

Related question · [How compilation affects resource bounds](item11.md)

<details>
<summary>Source files for Item10 · Oracle computation and changes of computational universe</summary>

**Library**

- [PcaOracle15Collapse](../../mathlib/TreeCalculusMathlib/PcaOracle15Collapse.lean)
- [PcaOracle15Extract](../../mathlib/TreeCalculusMathlib/PcaOracle15Extract.lean)
- [PcaOracle15Reduction](../../mathlib/TreeCalculusMathlib/PcaOracle15Reduction.lean)
- [PcaOracle15Substitution](../../mathlib/TreeCalculusMathlib/PcaOracle15Substitution.lean)
- [PcaOraclePushAssembly](../../mathlib/TreeCalculusMathlib/PcaOraclePushAssembly.lean)
- [PcaOraclePushBoundary](../../mathlib/TreeCalculusMathlib/PcaOraclePushBoundary.lean)
- [PcaOraclePushCode](../../mathlib/TreeCalculusMathlib/PcaOraclePushCode.lean)
- [PcaOraclePushDegree](../../mathlib/TreeCalculusMathlib/PcaOraclePushDegree.lean)
- [PcaOraclePushDynamic](../../mathlib/TreeCalculusMathlib/PcaOraclePushDynamic.lean)
- [PcaOraclePushExamples](../../mathlib/TreeCalculusMathlib/PcaOraclePushExamples.lean)
- [PcaOraclePushFused](../../mathlib/TreeCalculusMathlib/PcaOraclePushFused.lean)
- [PcaOraclePushNat](../../mathlib/TreeCalculusMathlib/PcaOraclePushNat.lean)
- [PcaOraclePushPartial](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartial.lean)
- [PcaOraclePushPartialControls](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartialControls.lean)
- [PcaOraclePushPartialDomain](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartialDomain.lean)
- [PcaOraclePushPartialOrdinary](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartialOrdinary.lean)
- [PcaOraclePushPartialSubstitution](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartialSubstitution.lean)
- [PcaOraclePushPartialSupport](../../mathlib/TreeCalculusMathlib/PcaOraclePushPartialSupport.lean)
- [PcaOraclePushProduction](../../mathlib/TreeCalculusMathlib/PcaOraclePushProduction.lean)
- [PcaOraclePushRun](../../mathlib/TreeCalculusMathlib/PcaOraclePushRun.lean)
- [PcaOraclePushSubstitution](../../mathlib/TreeCalculusMathlib/PcaOraclePushSubstitution.lean)
- [PcaOraclePushTree](../../mathlib/TreeCalculusMathlib/PcaOraclePushTree.lean)
- [PcaOraclePushUnique](../../mathlib/TreeCalculusMathlib/PcaOraclePushUnique.lean)
- [PcaOraclePushWitness](../../mathlib/TreeCalculusMathlib/PcaOraclePushWitness.lean)

</details>
