# Evidence and scope

The [research catalog](research/README.md) distinguishes results in the modular library, open questions and source drafts. A library result refers to the precise theorem in the linked source. Comments such as “draft” or “compiled” can record an earlier stage. Check the exact revision you use with [the modular workflow](BUILDING.md).

## What the index covers

The [generated index](../index/CLAIMS.md) covers 1,783 modules including the roots, 42,943 declarations and 24,704 theorems. The [module list](../index/modules.json) includes the roots. The [audit](../mathlib/TreeCalculusMathlib/AxiomAudit.lean) requests 8,049 reports for 8,047 distinct names. See the [index format](../index/README.md).

Some older source comments describe an uncompiled draft or an earlier review. These are historical labels. Use the build at the revision under inspection for elaboration evidence. The [worked examples](research/EXAMPLES.md) identify which claims are library results and which require the separate experiment check.

## Reproduction notes

The modular check covers the core, bridge, selected axioms, seven document inputs and generated index. Lean 4.34.1 may report four deprecated uses of `if_neg` in [GatFormationPushErase](../TreeCalculus/GatFormationPushErase.lean). Each warning can appear again when the build reuses that module.

The separate interaction-net audit was run with all 31 reports. Its selected dependencies were confined to `propext`, `Classical.choice` and `Quot.sound`. The other experimental groups remain outside this check. See [replay instructions](../experiments/README.md).

## What to verify

1. Start from the [core](../TreeCalculus.lean) and [bridge](../mathlib/TreeCalculusMathlib.lean) imports. The [source map](source-map.json) records file digests and lexical imports. It cannot establish elaboration.
2. Inspect the theorem's assumptions and cost model. Proof size, search work, evaluation rules, compiler weight, serialized bytes, allocation and peak live space answer different questions. When composing results, follow the same program, inputs, certificate, returned state and budget.
3. Inspect the [selected axiom audit](../mathlib/TreeCalculusMathlib/AxiomAudit.lean) and the [index exporter](../mathlib/ProofIndex/Export.lean). The exporter checks the library declarations it enumerates. The claims are a curated selection. Status labels belong to each statement, and the associated readings of disp are interpretations.
4. Treat [experiments](../experiments/README.md) as research leads. They are outside the modular build, axiom selection and generated index. A compilation of one experiment leaves its mathematical review open.

## Manuscripts

The manuscripts reflect the questions and evidence at the time of writing. The build checks cited names. It does not certify the prose, reproduce external experiments or typeset PDFs.

- [Categorical semantics](out/preprint/main.tex)
- [Scheduling and parallelism](out/preprint-scheduling/main.tex)
- [Synthesis of the semantics and operational readings](out/synthesis/main.tex)
- [Checking programs with symbolic values](out/checker/main.tex)
- [Bounded Löb and proof budgets](out/preprint-lob/main.tex)
- [Tree calculus on interaction nets](out/preprint-inets/main.tex)

See the [disp snapshots](DISP.md) before applying any historical observation to another version.
