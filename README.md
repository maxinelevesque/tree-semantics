# Tree semantics

**Can two programs give the same answer on every input and still be told apart by a third program?**

Yes. In tree calculus you can give a program to another program in two ways. You can ask the second program to *run* the first, or let it *inspect* the first as a piece of data. The difference matters when you replace code, check a proof about an unknown input, or try to undo a computation.

This repository develops the mathematics of that distinction in [Lean 4](https://lean-lang.org/), a language for writing definitions and machine-checkable proofs. It also studies how much work, memory and communication the programs need. Some of the questions come from [disp](docs/DISP.md), a programming language built on tree calculus. The [handbook](docs/README.md) starts with pictures and calculations you can do on paper. You can read it without knowing Lean, logic or category theory.

[Learn from the beginning](docs/START.md) · [Read the original papers](docs/PAPERS.md) · [Browse the results](docs/RESULTS.md) · [Look up a term](docs/GLOSSARY.md) · [Reproduce the checks](docs/BUILDING.md)

## A program you can draw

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

Here are the two programs behind the opening question. Their names in the library are `idT` and `idT'`. A dot with one line below it is a stem.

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

Both programs return whatever tree you give them. No choice of input separates them by their answers. Yet you can see a difference in the drawings. The right child of one is a leaf and the right child of the other is a stem. Tree calculus has a rule for examining a shape, so a third program can see that difference too.

[Work through the two executions](docs/learn/application.md) and [build the test that separates them](docs/learn/equality.md). In [the Lean proof](TreeCalculus/Meaning.lean), search for `intensional_observation`. It puts all four facts together in one statement.

This gives an optimizer a problem. Replacing one identity program by the other preserves the answer when a caller applies it to a tree. The same replacement can change the answer when a caller reads its code. A useful correctness claim has to say what the caller is allowed to do.

## What does “semantics” mean here?

A semantics gives precise rules for interpreting a program. Even with these tiny trees, several questions come apart.

- **What does it compute?** Some applications return a finite tree. Others keep asking for another application. Sometimes a rewrite can reveal an answer that an eager evaluator misses. [Compare ways to run a program](docs/learn/evaluation.md).
- **What counts as the same answer?** A user may care only about the result of a call. A checker may need the exact code. A mathematical model tells us which distinctions it preserves. [Go from equalities to models](docs/learn/models.md).
- **How do we know?** A successful test checks one input. A proof can quantify over every input, including cases where a computation never returns. The hypotheses determine what that proof actually covers. [Read a proof and try changing a hypothesis](docs/learn/proofs.md).
- **What did it cost?** Keeping the same answer can change the work, the longest chain of dependent steps, or the memory needed along the way. [Count the steps of the two identity programs](docs/learn/cost.md).

The formal development uses the **triage** version of tree calculus, where a program can choose a branch according to the shape of its input. Several versions of tree calculus exist. The [calculus chapter](docs/learn/application.md#other-presentations) explains which rules the results use.

## The main results and the original papers

This work starts from Barry Jay’s tree calculus. It raises an unusual question for the mathematics of programming languages. A familiar way to describe a function is to list what it returns for each input. Our two identity programs show what that description leaves out. How much of the program itself must a mathematical account keep?

The [categorical semantics manuscript](docs/PAPERS.md#categorical-semantics) starts with that problem. It constructs a model that can describe even a partially revealed result. It also asks how powerful tree programs are. Encode numbers as chains of stems and you recover exactly the partial recursive functions, the familiar class of algorithms on numbers that may fail to terminate. [See both directions of the comparison](docs/learn/programs.md).

The [recursion and scheduling manuscript](docs/PAPERS.md#recursion-and-parallel-scheduling) asks what an implementation can exploit. The rule that sends one input to two branches is also the one that opens up parallel work. The paper connects how often a program reads its argument to what a compiler can safely copy or start early.

**[Meaning and cost](docs/PAPERS.md#meaning-and-cost)** brings those two accounts together. From there, three manuscripts follow particular questions further.

| Question | Try it by hand | Follow the paper |
| --- | --- | --- |
| Can a checker run a function before it knows the argument? | [Fill a hole in a tree](docs/learn/symbolic.md) | [Symbolic evaluation](docs/PAPERS.md#symbolic-evaluation) |
| Can two programs cooperate by searching for proofs about each other? | [Work out what a proof budget buys](docs/learn/evidence.md) | [Bounded Löb and the classic bots](docs/PAPERS.md#bounded-löb) |
| What happens to a discarded input in a graph implementation? | [Count the eraser steps](docs/learn/nets.md) | [Interaction nets, cost and causal time](docs/PAPERS.md#interaction-nets) |

The [manuscript guide](docs/PAPERS.md) links directly to the relevant sections and explains which arguments overlap. The [handbook](docs/README.md) teaches the background through examples, including a third identity program you can compare with the first two.

## Choose a way through the repository

| I want to… | Start here | Continue with |
| --- | --- | --- |
| Learn the subject from scratch | [First tree program](docs/START.md) | [Lessons, exercises and suggested routes](docs/README.md) |
| Understand programming language design | [Equality and observation](docs/learn/equality.md) | [Types and unknown inputs](docs/learn/types.md) |
| Understand the mathematics | [Sets, relations and proofs](docs/learn/proofs.md) | [Models](docs/learn/models.md) and [realizability](docs/learn/realizability.md) |
| Study implementations | [Work, parallel time and memory](docs/learn/cost.md) | [Interaction nets](docs/learn/nets.md) and [the evaluator tests](tests/README.md) |
| Explore the research | [Five worked examples](docs/research/EXAMPLES.md) | [19 questions by subject](docs/research/README.md) |
| Find a result or reproduce it | [Results by question](docs/RESULTS.md) | [Search the library](docs/FIND.md) and [run the checks](docs/BUILDING.md) |

## Later research built on these ideas

**Can an upgrade repay its own cost?** One program saves 60 evaluation rules on each later request. In a fixed example, 2,012 requests leave it 43 rules behind. One more puts it 17 ahead. [Check the arithmetic](docs/research/EXAMPLES.md#when-does-an-installation-pay-for-itself) and [see which program the driver uses](docs/research/item06.md).

**Can a checker reject a true claim?** Two translations install successfully. Only one carries evidence accepted for a particular query. A separate proof establishes the claim in their common target. [Trace the two answers](docs/learn/evidence.md).

**Can you reconstruct the past from a graph?** Two rewrites can leave the same graph behind. Even counting every kind of cell can miss the relevant difference. [Follow the wires in a small experiment](docs/research/NET-MARKS.md).

**When can a probability hide a difference?** Two transformations agree on the probabilities of every measured outcome in a given basis. Recombining their outputs before measuring separates them. [Do the calculation with two halves](docs/learn/quantum.md).

## Reading the evidence

The [core library](TreeCalculus.lean) and [Mathlib bridge](mathlib/TreeCalculusMathlib.lean) contain the formal development. The [six manuscripts](docs/PAPERS.md) explain the arguments. The [claims index](index/CLAIMS.md) distinguishes checked statements, partly checked interpretations and arguments. The [experiments](experiments/README.md) have their own checks. A successful library build alone tells you nothing about an experiment outside its imports.

To inspect a local copy without installing Lean, run `python3 -I -B scripts/check-release.py` from the repository root. This checks source and documentation consistency. [Full build instructions](docs/BUILDING.md) explain how to check proofs and regenerate the declaration index.

This is a human-directed, AI-assisted formalization. Lean checks conclusions under their stated hypotheses. Novelty, interpretation and applicability to a physical implementation require separate judgment. Zya Swift’s disp and LTC designs motivated several comparisons. The [revision guide](docs/DISP.md) identifies the version studied in each case.

## Contribute or cite

A small counterexample, a clearer explanation of a prerequisite or a proof of a missing implication can all help. See the [open problems](https://github.com/maxinelevesque/tree-semantics/issues) and [contributor guide](CONTRIBUTING.md).

Please cite the [software record](CITATION.cff) and the revision you used. The Lean sources, scripts and tooling use the [Apache License 2.0](LICENSE). Documents in `docs/` use [CC BY 4.0](LICENSE-docs.txt). External works retain their attribution.
