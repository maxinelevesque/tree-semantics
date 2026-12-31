# Building the modular library

Use a clean checkout on a machine provisioned for Lean and Mathlib. You need Git, Bash, Python 3.10 or newer and an elan installation. Both packages pin Lean 4.34.1. The [bridge manifest](../mathlib/lake-manifest.json) pins Mathlib and its dependencies. Run from the repository root.

## Inspect sources without Lean

```sh
python3 -B scripts/check-release.py
```

The script checks the map, project imports, experiment hashes, catalog coverage, local Markdown paths and the document checks. To refresh the map after a source change, run `python3 -B scripts/update-source-map.py`. Each manuscript directory contains a name-table generator. The interaction-net generator also needs ripgrep.

## Run all modular checks

```sh
(cd mathlib && lake exe cache get)
bash scripts/check-all.sh
```

This builds the core and bridge, prints selected axioms, checks the seven document inputs, regenerates the index and rejects any difference from the committed files. For a core-only change, `lake build` at the root is a useful first test. The full check is still needed before release.

If an intentional change affects the index, review the generated diff, record which build produced it and repeat the full check from a clean checkout of the proposed revision. Never edit generated index entries by hand. Retain the complete log, revision, exit code and evidence for any exceptional assumptions. The [disp vectors](../tests/README.md) are a separate historical comparison.
