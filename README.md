# Tree semantics

In Barry Jay’s **tree calculus**, programs and data have the same form. Values are finite ordered trees with zero, one or two children at each node. A program can apply another tree to an argument or inspect its shape. This repository formalizes the five-rule **triage** calculus in [Lean 4](https://lean-lang.org/), a language for machine-checked proofs, and studies what an implementation must preserve when it changes a program.

**[Start with a picture](#why-trees)** · [Mathematical statements and proofs](docs/RESULTS.md) · [Six original manuscripts](docs/PAPERS.md) · [Handbook](docs/README.md)

## Main findings

- **[Meaning and equality](docs/RESULTS.md#meaning-and-equality).** Reduction is confluent. Equality of lazy trees is the largest consistent theory identifying all terms without head normal form. Two trees can agree on every call and still be distinguished by a third tree reading their code.
- **[Models and computability](docs/RESULTS.md#models-and-computability).** Every nontrivial tree algebra distinguishes all finite trees, yet contains distinct elements that agree on every argument. Convertibility is exactly validity in all lax tree-reflexive models. No strict tree-reflexive model has precisely that theory. On numerals, trees compute exactly the partial recursive functions.
- **[Realizability](docs/RESULTS.md#realizability).** The category built from sets with realized equality is an elementary topos. Coding trees as numbers preserves and reflects realizability entailment for Kleene’s first algebra.
- **[Recursion and parallel cost](docs/RESULTS.md#recursion-and-parallel-cost).** In strict evaluation, work is at most `(s + 1) × span`, where `s` counts uses of the rule that shares an argument. On the series-parallel cost graphs, greedy scheduling takes at most twice the time of any schedule on the same number of processors.
- **[Symbolic checking](docs/RESULTS.md#symbolic-checking).** Every successful sealed run gives a concrete run for every filling of its unknowns, preserving the filled result and the exact step count in the model of the language [disp](docs/DISP.md).
- **[Bounded provability](docs/RESULTS.md#bounded-provability).** A short enough proof of `□ₖ ψ → ψ` yields a proof of ψ within budget k under explicit size bounds. Above a derived threshold, FairBot and PrudentBot cooperate with themselves and each other in the four-program game.
- **[Graph execution](docs/RESULTS.md#graph-execution).** The eager interaction net for a call normalizes exactly when strict evaluation returns. Every finishing schedule pays the same interaction count, including the cost of copying and erasure.

See the [rules and theorem statements](docs/RESULTS.md) for assumptions, cost units and Lean names, or [selected later results](docs/RESULTS.md#selected-extensions) for applications.

## Why trees?

**Can two programs give the same answer on every input and still be told apart by a third program?** Try it with a drawing. The only operation you need is application, giving one tree to another as an input.

Start with a dot. Give it one child and you have a *stem*. Give it two children and you have a *fork*. Left and right matter. Every child is itself a tree, so those three choices are enough to describe a tree of any finite depth.

```text
  leaf             stem leaf             fork leaf (stem leaf)

    •                  •                          •
                       |                         / \
                       •                        •   •
                                                    |
                                                    •
```

To run a tree, give it another tree as input. The shape of the program determines which rule to use. Here are three rules you can try immediately. The letters stand for whole trees.

| Program | Input | Result | What happened? |
| --- | --- | --- | --- |
| `leaf` | `z` | `stem z` | Put a node above the input. |
| `stem u` | `z` | `fork u z` | Keep the old child on the left and put the input on the right. |
| `fork leaf y` | `z` | `y` | Return the stored right child. |

Take the rightmost drawing as a program. Its left child is a leaf, so the third rule applies. On input `leaf` it returns `stem leaf`. Now give it the entire drawing as input. It still returns `stem leaf`.

The program `leaf` also returns `stem leaf` on that first test. **Can you find an input that separates the two programs?** [Check your answer and learn to read the corresponding theorem](docs/START.md).

## What if every test agrees?

Here are the two programs behind the opening question. Their names in the library are `idT` and `idT'`.

```text
           idT                      idT'

            •                         •
           / \                       / \
          •   •                     •   •
          |                         |   |
          •                         •   •
          |                         |
          •                         •
```

Both programs return whatever tree you give them. Look at the drawings again. The right child of one is a leaf and the right child of the other is a stem. Tree calculus has a rule for examining a shape, so a third program can see that difference too.

[Work through the two executions](docs/learn/application.md) and [build the test that separates them](docs/learn/equality.md). In [the Lean proof](TreeCalculus/Meaning.lean), search for `intensional_observation`. It puts all four facts together in one statement.

Suppose a compiler replaces one identity program with the other. A caller that applies it to a tree gets the same answer. The same replacement can change the answer when a caller reads its code. A useful correctness claim has to say what the caller is allowed to do.

## From this example to the library

A **semantics** specifies how to interpret programs. The [handbook](docs/README.md) follows the identity puzzle through five parts, from the rules for executing trees to a graph implementation. [Start with your first program](docs/START.md).

The [six manuscripts](docs/PAPERS.md) develop the mathematical arguments. Later work asks what changes when programs [replace themselves, exchange proofs or try to reverse a computation](docs/research/README.md). In [one benchmark](docs/research/EXAMPLES.md#when-does-an-installation-pay-for-itself), a replacement returns the same observations and saves 60 evaluation rules per request. Its installation cost makes the upgrade worthwhile only from request 2,013 onward.

## Reading the evidence

The [core library](TreeCalculus.lean) and [Mathlib bridge](mathlib/TreeCalculusMathlib.lean) contain the formal development. [Find a theorem](docs/FIND.md) or [check what the evidence covers](docs/STATE.md). [Experiments](experiments/README.md) have separate checks.

To inspect a local copy without installing Lean, run `python3 -I -B scripts/check-release.py` from the repository root. This checks source and documentation consistency. [Full build instructions](docs/BUILDING.md) explain how to check proofs and regenerate the declaration index.

This is a human-directed, AI-assisted formalization. Lean checks conclusions under their stated hypotheses. Novelty, interpretation and applicability to a physical implementation require separate judgment. Zya Swift’s programming language disp and the LTC designs motivated several comparisons. The [revision guide](docs/DISP.md) identifies the version studied in each case.

## Contribute or cite

A small counterexample, a clearer explanation of a prerequisite or a proof of a missing implication can all help. See the [open problems](https://github.com/maxinelevesque/tree-semantics/issues) and [contributor guide](CONTRIBUTING.md).

Please cite the [software record](CITATION.cff) and the revision you used. The Lean sources, scripts and tooling use the [Apache License 2.0](LICENSE). Documents in `docs/` use [CC BY 4.0](LICENSE-docs.txt). External works retain their attribution.
