# How the original manuscripts fit together

[Handbook](README.md) · [Main theorems and hypotheses](RESULTS.md) · [Evidence](STATE.md)

The original question was what mathematical structures can interpret a language in which programs can read other programs. A second question grew alongside it. If we know a replacement has the right meaning, how do we know whether running it takes more work? The semantics and scheduling manuscripts approach these questions from opposite ends. **Meaning and cost** brings their arguments together. Three further manuscripts develop a checker, a logic of bounded proofs and a graph implementation.

These are manuscript sources. A folder’s `main.tex` gives the running order. The section links below open the argument directly. When you see `\lean{Tree.Eval.det}`, use [the name inside the braces](FIND.md) to find the current statement. Historical descriptions of coverage and file counts belong to the versions the authors worked with.

## Meaning and cost

[Full synthesis](out/synthesis/main.tex) · [Start with the rule card](learn/application.md)

Choose a running example, such as two identity programs that differ in shape. Ask three questions as you read.

1. **Which reductions count as an answer?** The [calculus](out/synthesis/sec-calculus.tex) distinguishes reduction from running a particular evaluator. The [meaning chapter](out/synthesis/sec-meaning.tex) explains why two ways of reaching a finished answer must agree.
2. **What can a caller observe?** [Programs](out/synthesis/sec-programs.tex) constructs functions and studies the limits of code inspection. [Types](out/synthesis/sec-types.tex) restrict which observations a caller can make. [Realizability](out/synthesis/sec-realizability.tex) turns the same question into one about evidence.
3. **What can a compiler change?** Compare [cost](out/synthesis/sec-cost.tex), [copying](out/synthesis/sec-copies.tex) and [strictness](out/synthesis/sec-strictness.tex). Skipping a call can change whether evaluation finishes. Starting it early needs a reason.

Finish with the [implementation readings](out/synthesis/sec-readings.tex) and [limits](out/synthesis/sec-limits.tex). If you read this synthesis first, you can skip the repeated rule introductions in the two earlier manuscripts.

## Categorical semantics

[Full manuscript](out/preprint/main.tex) · [Models](learn/models.md) · [Evidence as computation](learn/realizability.md)

Start with [tree algebras](out/preprint/sec-algebra.tex). When reading the introduction’s shape isomorphism, use the definition in that section for the exact assumption. It requires [one direction of the round trip](learn/models.md#from-observations-to-meaning). What must a model remember about a value so that all five rules remain valid? Then follow [meaning](out/preprint/sec-meaning.tex) into [programs](out/preprint/sec-programs.tex). A model can distinguish the shapes of two identities even when both compute the same function on numbers.

Read the detailed [tripos](out/preprint/sec-tripos.tex), [topos](out/preprint/sec-topos.tex) and [effective comparison](out/preprint/sec-effective.tex) sections together. Follow a single piece of evidence as a tree, then as a number coding that tree. Check where the argument invokes the standard tripos-to-topos construction. [The evidence record](../index/CLAIMS.md#foundationseffective-topos) explains the qualification on the final identification.

For a design question independent of the category theory, try [why these arities](out/preprint/sec-arity.tex). Which distinctions belong to the calculus and which can be implemented by an encoding?

## Recursion and parallel scheduling

[Full manuscript](out/preprint-scheduling/main.tex) · [Recursion](learn/recursion.md) · [Counting work](learn/cost.md)

Read [evaluation](out/preprint-scheduling/sec-evaluation.tex) before using any constants from this paper. It models disp’s shortcuts. Then pick one of two routes.

- To justify a recursive optimization, compare [the four recursion arguments](out/preprint-scheduling/sec-recursion.tex) and [the stream example](out/preprint-scheduling/sec-guarded.tex). Decide whether you need termination, a relation between results, or a bound on the change in cost.
- To decide what can run simultaneously, draw the [parallel graph](out/preprint-scheduling/sec-parallel.tex). Find where [usage](out/preprint-scheduling/sec-usage.tex) bounds repeated reads and [strictness](out/preprint-scheduling/sec-strictness.tex) justifies starting work. Compare the resulting guarantee with the [complexity bound](out/preprint-scheduling/sec-complexity.tex).

The [test vectors](../tests/README.md) compare particular runs with an evaluator revision. The scheduling theorem quantifies over formal graphs. They answer different questions.

## Symbolic evaluation

[Full manuscript](out/checker/main.tex) · [Sealed inputs](learn/symbolic.md)

Imagine checking a function on a value whose shape is unknown. [Sealing](out/checker/sec-sealing.tex) shows when one run represents all fillings. [Calls](out/checker/sec-calls.tex) adds unknown functions. [Splitting](out/checker/sec-split.tex) permits a question about shape when all permitted answers are covered.

Now read [the paused machine](out/checker/sec-machine.tex) and [type formation](out/checker/sec-forming.tex). For each result ask who supplies the answers to unknown calls and which assumptions rule out getting stuck. Compare the [limits](out/checker/sec-limits.tex) with the [historical checker observations](out/checker/sec-disp.tex).

## Bounded Löb

[Full manuscript](out/preprint-lob/main.tex) · [Checking and searching](learn/evidence.md)

Start with the [FairBot policy](out/preprint-lob/sec-fairbot.tex). Work backwards to [the proof rules](out/preprint-lob/sec-system.tex) and [the bounded theorem](out/preprint-lob/sec-lob.tex). Circle every occurrence of a size limit. Which limit constrains a proof being searched for, and which constrains the proof that describes the search?

Then compare [PrudentBot](out/preprint-lob/sec-prudent.tex) with FairBot. Why does predicting a failed search require a stronger second system here? Read the [threshold constants](out/preprint-lob/sec-constants.tex) before interpreting the examples as runnable games. The [semantics of budgets](out/preprint-lob/sec-budgets.tex) develops the logical side separately.

## Interaction nets

[Full manuscript](out/preprint-inets/main.tex) · [A graph calculation](learn/nets.md)

Follow a K call from [ports and wires](out/preprint-inets/sec-nets.tex) through [compilation](out/preprint-inets/sec-tree.tex) to [the interaction count](out/preprint-inets/sec-cost.tex). Where did the discarded argument go? Then ask which interactions must precede others in [causal time](out/preprint-inets/sec-causal.tex).

The later sections change the question. [Lazy execution](out/preprint-inets/sec-lazy.tex) studies fragments that suspend work. [History](out/preprint-inets/sec-history.tex) asks what records preserve. Keep the [inverse experiments](research/IN.md) separate when citing the forward compiler result.

## Engineering notes and background

The early [guide for disp readers](out/for-disp/tree-calculus-for-disp.md) presents eight consequences in ordinary prose. It covers disp at `d57cfcf`. The [walker note](out/for-disp/walker-head-gap.md), [kernel study](out/for-disp/kernel-soundness-note.md) and [interaction calculus survey](interaction-nets/disp-ic.md) discuss other revisions. Consult the [revision table](DISP.md) before applying any observation to an implementation.

The [related-work notebook](RELATED_WORK_NOTES.md) records the original literature search, including sources the author could not verify. Each manuscript’s related-work section and bibliography give the context for its claims. The [full library inventory](FIND.md) includes later work outside all six manuscripts.
