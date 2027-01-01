# Run the checks

[Home](../README.md) · [What the checks mean](STATE.md) · [Contributing](../CONTRIBUTING.md)

You can [read the examples](research/EXAMPLES.md) in a browser. To check a local copy, choose the smallest test that answers your question. Run the commands below from the repository root.

## Inspect sources without Lean

With Git and Python 3.10 or newer, start from a fresh copy of the public repository.

```sh
git clone https://github.com/maxinelevesque/tree-semantics.git
cd tree-semantics
git rev-parse HEAD
python3 -I -B scripts/check-release.py
```

The last line should end with “Offline checks passed.” This is the check that runs on public pull requests. It compares the source map, project imports, experiment hashes, topic coverage, local Markdown paths and lists of document checks. After the clone it needs no network access.

To inspect the first release instead, use `git switch --detach v0.1.0` in the clean copy and repeat the check. For a new contribution, branch from current `main`.

## Run all modular checks

Use a clean machine with room for the Lean toolchain, Mathlib and build outputs. Install Bash and [elan](https://github.com/leanprover/elan) first. Lake is the build tool supplied with Lean. Both packages pin Lean 4.34.1. The [bridge manifest](../mathlib/lake-manifest.json) pins the dependencies.

Review the revision and its build scripts before running contributor code. Use an isolated environment without credentials. The first command downloads prebuilt Mathlib files.

```sh
(cd mathlib && lake exe cache get)
bash scripts/check-all.sh
```

The script builds the core and Mathlib bridge, prints selected axiom dependencies, checks seven lists of names from the documents and regenerates the index. A successful run ends with “Modular integration checks passed.” Keep the complete output and exit status. Review the reported assumptions before drawing conclusions.

For an early check of core changes, `lake build` at the root builds only the core package. Use the [separate instructions for experiments](../experiments/README.md) to reproduce the interaction-net examples.

## If a check fails

- **Stale source map.** After an intentional source change, run `python3 -B scripts/update-source-map.py` and inspect the diff.
- **A cited name changed.** Check the corresponding manuscript and its name-table generator. The interaction-net generator also needs ripgrep.
- **The generated index changed.** Inspect the build’s file diff. Keep intentional changes from that exact build, record the revision and repeat the full check from a clean checkout. Never edit the generated entries by hand.
- **Unexpected axiom or warning.** Keep the log with the commit and command. Compare it with the [audit and known warnings](STATE.md) before treating the result as validated.
