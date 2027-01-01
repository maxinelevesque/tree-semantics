# How to check a claim

[Home](../README.md) · [First tree program](START.md) · [Build instructions](BUILDING.md)

The word “checked” has several meanings here. For example, Lean can prove that a program uses exactly 688 evaluation rules per query in a given model. To predict seconds on a laptop, you would also need an implementation and measurements.

## Find the statement

1. Start with the [main results](RESULTS.md), [find a theorem by name](FIND.md), or choose a [research question](research/README.md) and follow its **Read the proof** link.
2. Read the assumptions and the conclusion before the proof. Are the program, input, budget and observations the ones you care about? [See a short example](START.md#read-a-theorem).
3. Look up the [units](GLOSSARY.md#costs). If a result connects two stages, check whether the second uses the state the first actually returned.
4. Record the revision you read. Check which build included that file. Some source comments still describe the drafting stage.

## What the checks cover

| Evidence | What you can conclude |
| --- | --- |
| [Public source check](../scripts/check-release.py) | The source map, references, experiment hashes and document inputs agree. No Lean proofs run here. |
| [Modular build](../scripts/check-all.sh) | Lean checks the imported library and seven lists of names used in the documents. The build prints selected assumptions and compares the regenerated index with the committed files. |
| [Experiment replay](../experiments/README.md) | Only the selected files and audit belong to this run. The [net audit](../experiments/README.md) grew from 31 reports in v0.1.0 to 42 with the marked examples, using only `propext`, `Classical.choice` and `Quot.sound`. |
| [Historical disp tests](../tests/README.md) | The vectors describe a particular evaluator revision and configuration. [Find the revision for each comparison](DISP.md). |

The library has two entry points. The [core](../TreeCalculus.lean) defines the computation rules and develops programs. The [bridge](../mathlib/TreeCalculusMathlib.lean) connects to Mathlib for more mathematics. [Experiments](../experiments/README.md) sit outside both imports.

<details>
<summary>Index coverage and reproducibility details for v0.1.0</summary>

The [index](../index/README.md) lists 1,783 modules including the roots, 42,943 declarations and 24,704 theorems. The claims list selects examples from the full inventory. The [source map](source-map.json) gives file digests and imports. The [audit](../mathlib/TreeCalculusMathlib/AxiomAudit.lean) requests 8,049 reports for 8,047 distinct names. The [exporter](../mathlib/ProofIndex/Export.lean) produces the declaration index.

Lean 4.34.1 may warn about four deprecated uses of `if_neg` in [GatFormationPushErase](../TreeCalculus/GatFormationPushErase.lean). Cached builds may repeat these warnings.

</details>

## Manuscripts

The [manuscript guide](PAPERS.md) links the six papers to [lessons and exercises](README.md). For an overview, start with [Meaning and cost](out/synthesis/main.tex). It connects what a program denotes with the steps used to evaluate it. The links here open LaTeX sources. For prose you can read directly in the browser, try the [historical guide for disp readers](out/for-disp/tree-calculus-for-disp.md).

| Question | Manuscript |
| --- | --- |
| What mathematical structures interpret tree programs? | [Categorical semantics](out/preprint/main.tex) |
| When can independent work run in parallel? | [Recursion, usage and scheduling](out/preprint-scheduling/main.tex) |
| What if some input values are unknown? | [Symbolic evaluation](out/checker/main.tex) |
| How do limits on proof size affect programs reasoning about one another? | [Bounded Löb and proof budgets](out/preprint-lob/main.tex) |
| What changes when computation runs on a graph? | [Interaction nets, cost and causal time](out/preprint-inets/main.tex) |

The manuscripts reflect their dates of writing. Checking the names cited in a manuscript leaves its prose, interpretation, external experiments and typesetting for separate review.
