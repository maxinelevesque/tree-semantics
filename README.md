# Tree semantics

In tree calculus, the same kind of tree can serve as a program or as its input. A program can examine another program’s shape, build a replacement and run it. How do we know the replacement still does what we want? When is the change worth its cost?

This repository uses [Lean 4](https://lean-lang.org/) to define the rules of computation and check proofs about them. You can follow the first examples without installing anything.

**[Start here · Evaluate a tree by hand](docs/START.md)**

## Try a question

- **[When does an upgrade pay for itself?](docs/research/EXAMPLES.md#when-does-an-installation-pay-for-itself)** One example saves 60 evaluation steps per request. It takes 2,013 requests to recover the extra setup cost.
- **[Can a checker reject a true statement?](docs/research/EXAMPLES.md#what-did-the-negative-answer-reject)** Follow two translations of a proof and see why only one passes the installed check.
- **[Can you run a computation backwards?](docs/research/EXAMPLES.md#why-can-two-failed-inverse-tests-have-different-outcomes)** Trace two paths to the same result and look for a shared starting point.

[Browse all 19 questions by subject](docs/research/README.md) · [Look up a term](docs/GLOSSARY.md)

## Where to go next

| If you want to… | Start with |
| --- | --- |
| Read the mathematics | [Six manuscripts and a reading guide](docs/STATE.md#manuscripts) |
| Find a formal statement | [How to read a theorem](docs/START.md#read-a-theorem) or the [claims index](index/CLAIMS.md) |
| Check a result yourself | [Build instructions](docs/BUILDING.md) and [what each check establishes](docs/STATE.md) |
| Explore unfinished work | [Experiments](experiments/README.md) and [open research problems](https://github.com/maxinelevesque/tree-semantics/issues) |
| Submit a change | [Contributor guide](CONTRIBUTING.md) |

## Background and reuse

Zya Swift’s disp and LTC designs motivated several questions. The [comparison guide](docs/DISP.md) ties each observation to the version studied. The tree calculus definitions stand on their own.

This is a human-directed, AI-assisted formalization. Lean checks the stated conclusions under their hypotheses. Assessing novelty, interpreting the definitions and relating formal costs to a machine require separate judgment. [Read about the evidence](docs/STATE.md).

The Lean sources, scripts and tooling use the [Apache License 2.0](LICENSE). Documents in `docs/` use [CC BY 4.0](LICENSE-docs.txt). External works retain their attribution. Please cite the [software record](CITATION.cff) and the revision you used.
