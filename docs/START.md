# Your first tree program

[Home](../README.md) · [Handbook](README.md) · [Glossary](GLOSSARY.md) · [Research by subject](research/README.md)

Suppose you want a program that always returns the same value, whatever input it gets. In tree calculus you can build that program from three shapes.

## Build a tree

| Expression | Shape | Example |
| --- | --- | --- |
| `leaf` | A node with no children | `leaf` |
| `stem x` | A node with one child | `stem leaf` |
| `fork x y` | A node with two ordered children | `fork leaf (stem leaf)` |

The letters stand for whole trees. Parentheses group a subtree. You can already read the [definition of Tree](../TreeCalculus/Algebra.lean) by searching for `inductive Tree where`.

## Run it by hand

Take the tree on the left as the program. The rule we need says that when the left child of a fork is a leaf, the program returns its right child.

```text
       fork
       /  \
    leaf  stem       applied to any input   →   stem
            |                                     |
           leaf                                  leaf
```

Try the input `leaf`. The result is `stem leaf`. Now try the larger input `fork leaf leaf`. You get the same result. The rule never inspects the input. In the source this rule is called `Eval.k`.

**What changes when the program is just a leaf?** The rule `Eval.leaf` wraps the input in a stem. On our first input the two programs agree. On the second, the leaf program returns `stem (fork leaf leaf)`. A single test would have missed the difference.

These are two of the seven cases of [evaluation](../TreeCalculus/Algebra.lean). Some other cases make further applications. Those applications may continue indefinitely.

## Read a theorem

Search the same file for `Eval.det`. The essential part of its statement is

```lean
(h : Eval a b c) (h' : Eval a b c') : c = c'
```

Read `Eval a b c` as “program a applied to input b gives result c.” The two hypotheses describe evaluations of the same program on the same input. The conclusion says their results agree. This property is called **determinism**. A program that never returns supplies neither evaluation, so the theorem leaves termination open.

Lean checks the proof after `:= by`. On a first reading, stop there. Identify which inputs stay fixed, what the hypotheses require and what the conclusion promises.

## Count the work

[EvalC](../TreeCalculus/Programs.lean) adds a fourth argument. In `EvalC a b c n`, the number `n` counts applications of evaluation rules, including those inside subcomputations. Given already constructed trees, returning the right child above costs one rule, regardless of the size of the input. Constructing, storing or transmitting that input is a different question.

Now consider a program that costs more to install but less to run. [Work out when the savings cover the installation](research/EXAMPLES.md#when-does-an-installation-pay-for-itself). The same distinction between an answer and the work needed to get it matters for [reusing proofs](research/item05.md) and [sharing memory](research/item04.md).

## Continue with the main material

[Learn all seven rules](learn/application.md) and try the two identity programs. Then [read a proof](learn/proofs.md) or [choose a route through the original papers](PAPERS.md). The [handbook](README.md) has worked answers and a problem you can take through the whole course.

## Later applications

- **Programming languages.** Follow [program changes](research/item06.md) into [running certified code](research/item11.md).
- **Logic.** Start with [a rejected proof](research/N3.md), then ask [what a checker can prove about itself](research/item07.md).
- **Distributed computation.** Try [a cycle of three agents](research/N1.md) and [a receiver that changes its policy](research/N5.md).
- **Reversible computation.** Compare [two ways to undo a graph rewrite](research/IN.md) with [recovering phase information](research/item12.md).

For the formal development, [find a claim and check its scope](STATE.md) or [run the checks](BUILDING.md).
