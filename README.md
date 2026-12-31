# Tree semantics

What can a tree program learn about its own code, and what does that cost? This Lean 4 development connects the categorical semantics of tree calculus to evaluation, proof checking, recursion and interaction nets.

For a concrete starting point, consider [when installing a transformed program pays for itself](docs/research/item06.md). In one fixed example it takes 2,013 queries. The comparison includes the cost of admission, assumes a preinstalled baseline and counts formal evaluation rules. A different receiver or a physical machine needs its own accounting.

- Work through [five examples](docs/research/EXAMPLES.md) with concrete inputs, controls and theorem links.
- Browse [19 research questions](docs/research/README.md) and follow each result to its sources and limits.
- Read the [semantics guide](docs/out/for-disp/tree-calculus-for-disp.md) or one of the [six manuscripts](docs/STATE.md).
- Inspect the [core](TreeCalculus.lean), [Mathlib bridge](mathlib/TreeCalculusMathlib.lean), [source map](docs/source-map.json) and [claims index](index/CLAIMS.md).
- Reproduce the [build](docs/BUILDING.md), explore [experimental sources](experiments/README.md) or [contribute](CONTRIBUTING.md).

## Reading the evidence

This is a human-directed, AI-assisted formalization. Early work used Claude and later work used additional agents and separate source reviews. Lean checks a statement under its definitions and hypotheses. Novelty, the fit between prose and definitions, and applicability to a real implementation each require additional judgment. See [evidence and scope](docs/STATE.md).

Zya Swift's disp and LTC designs motivated several comparisons. [The revision record](docs/DISP.md) identifies the snapshot for each study. No claim here concerns the behavior of the latest disp release.

## Reuse

The Lean sources, scripts and tooling use the [Apache License 2.0](LICENSE). Documents in `docs/` use [CC BY 4.0](LICENSE-docs.txt). Please cite the [software record](CITATION.cff) with the revision you used. External works remain attributed to their authors.
