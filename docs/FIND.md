# Find a result in the library

[Handbook](README.md) · [Manuscripts](PAPERS.md) · [Main results](RESULTS.md) · [Evidence](STATE.md)

If you remember a question, try the [results by subject](RESULTS.md#browse-the-claims-index-by-subject). If you remember the proof’s name, search for the last part of it in the source file. In Lean, a **namespace** groups related names. A theorem called `Tree.Eval.det` may be written as `theorem Eval.det` inside `namespace Tree`.

## Follow one example

1. Open [Meaning.lean](../TreeCalculus/Meaning.lean). Find `theorem intensional_observation`. Read the four parts separated by `∧`. The first two begin with “for every z”. The last two give particular executions.
2. Scroll up to the definitions of `idT`, `idT'` and `probe`. Reconstruct the [probe calculation](learn/equality.md). The proof uses `Eval.tfork`. To see what that rule requires, find `inductive Eval` in [Algebra.lean](../TreeCalculus/Algebra.lean).
3. Compare the [larger claim about equality](../index/CLAIMS.md#equalitytwo-equalities). The example establishes one part. The impossibility of choosing a canonical program for each behaviour requires additional theorems.

## Search a local copy

From the repository root, use Python 3 with the [offline search script](../scripts/lookup.py). It reads the committed index. You can use it without a Lean installation.

```sh
python3 scripts/lookup.py --detail Tree.intensional_observation
python3 scripts/lookup.py --kind module "parallel" "span"
python3 scripts/lookup.py --kind claim --detail --limit 1 checker.sealing-parametricity
python3 scripts/lookup.py --limit 5 "EvalC" "budget"
```

Every search term must occur, in any order. Matching ignores case. Exact names come first, then names containing all the words, then other matches. A declaration result includes its path and line. For modules, `--detail` prints the file introduction. For claims it includes caveats and evidence names. A hit in a statement can be a use of a definition. Check the name in the first column to find the definition itself.

## Where to look next

| If you need… | Look here |
| --- | --- |
| The imported core and library of programs | [Core root](../TreeCalculus.lean) · [files](../TreeCalculus/) |
| Connections to established mathematical definitions | [Mathlib root](../mathlib/TreeCalculusMathlib.lean) · [files](../mathlib/TreeCalculusMathlib/) |
| Human explanations tied to selected statements | [Claims](../index/CLAIMS.md) · [structured records](../index/claims.json) |
| All indexed names, including results outside the papers | [Declaration records](../index/declarations.json) · [module introductions](../index/modules.json) · [format](../index/README.md) |
| Which file imports which other file | [Source map](source-map.json) with module paths and hashes |
| A later investigation with many related files | [Subject guide](research/README.md) · [topic inventory](research/catalog.json) |
| Work outside the library imports | [Experiment guide](../experiments/README.md) · [experiment inventory](../experiments/catalog.json) |

The declaration index is large enough that a browser may decline to render it. It describes the exported library revision. To find a new local edit or a separate experiment, search the source directly. For example, `git grep -n 'cap_full_marks' -- experiments` searches the tracked experiments.

When citing a result, save its name, repository revision, assumptions and cost unit. The [build guide](BUILDING.md) explains how to regenerate the index and check the proofs.
