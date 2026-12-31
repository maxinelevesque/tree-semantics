# Contributing

Start with a [research question](docs/research/README.md). Describe the statement you want to establish or the example that challenges it. Include the exact definitions and hypotheses, a small example or counterexample and the resource measure if a cost is involved.

Use a topic branch and a pull request. Keep unfinished modules in [experiments](experiments/README.md). When proposing a library result, submit a coherent dependency closure, extend the audit and update the relevant research page, catalog and source map. Run the [checks](docs/BUILDING.md) and record the revision, command, numeric exit and any outstanding review. Document failed approaches when they narrow the question.

Review code, dependencies and build commands before execution. Use a clean environment without credentials for contributor code. Keep private data, caches and local logs out of commits. A change to the statement or the checker needs an explicit explanation and fresh review.

Use the [worked examples](docs/research/EXAMPLES.md) as a guide. Include one control that could expose a mistaken interpretation. If a change crosses two topics, identify the exact state returned by the first computation and consumed by the second.

## Pull request checks

GitHub Actions fetches the public merge commit anonymously on a fresh hosted runner and runs the [offline consistency check](scripts/check-release.py) with no repository permissions. Run `python3 -I -B scripts/check-release.py` locally to check the same files. This covers source metadata, import reachability, experiment hashes, topic coverage, local links and the list of document checks.

A passing source check leaves Lean elaboration, axiom inspection and index regeneration to the [full modular build](docs/BUILDING.md). Keep that build separate from the pull request job and review any changes to the checks themselves.
