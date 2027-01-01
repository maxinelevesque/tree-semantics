# What does an unfinished program mean?

[Handbook](../README.md) · [Part II](../README.md#programs-and-models) · Lesson 7 of 13 · [Result](../RESULTS.md#models-and-computability) · [Paper](../PAPERS.md#categorical-semantics)

A program may reveal the top of a tree long before it finishes its children. Imagine receiving a picture over a slow connection. You have seen a fork and its left leaf. The right half is still blank.

```text
      •                  •
     / \                / \
    •   ?              •   •
                           |
                           ?
```

The second picture contains more information. A blank, written `⊥`, means no shape is available there. A leaf is a positive observation, so replacing a blank by a leaf teaches you something. Replacing a leaf by a stem would contradict what you already knew.

## From observations to meaning

A **model** assigns mathematical objects to expressions and gives an operation interpreting application. To check a model you have to show that the two sides of every rewrite agree in it. A model of these rules is called a **tree algebra**.

The lazy model records every finite observation that reduction makes possible. A single result may have infinitely many levels. You can also have a stem whose child never reveals any shape. A strict evaluator waiting for a finished tree can miss that distinction.

The [algebra chapter](../out/preprint/sec-algebra.tex) asks how an evaluator can read a shape from an object. Write D for the collection of objects. The shapes are a blank, a leaf, a stem containing one D, or a fork containing an ordered pair of D’s. A map `c` packs a shape into an object. Another map `d` inspects an object. The [formal definition](../../TreeCalculus/Meaning.lean) requires a **retraction**.

```text
shape s  →  pack with c  →  inspect with d  →  the same shape s
```

Does the reverse trip always recover the same object? Imagine objects with an extra colour tag. Inspection forgets the tag and packing always chooses blue. Every shape still survives its round trip, but a red object returns blue. This illustrates the one required equation `d(c(s)) = s`. A full model must also define application and satisfy its recursive equations.

The introduction to the paper uses an isomorphism symbol `≅`, which would require both round trips. The definition of `TreeReflexive` used in the proofs only needs the direction drawn above.

[`Tm.den_eq_tree_iff`](../../TreeCalculus/ToposCore.lean) gives a test for the model. An expression has the meaning of a given finite tree exactly when it reduces to that tree. This connection between the model and computation is called **adequacy**.

## How much can we identify?

The **theory** of a model collects the equations it validates. Replacing a subexpression by an equal one must preserve equality in larger expressions. The [lazy theory](../../TreeCalculus/Meaning.lean) has a striking property. Start with all its equations. Now declare two previously distinct meanings equal. Under the theory laws this collapses every pair of terms to equality. Search for `bt_maximal`.

**Try it.** Could this theory identify our two identity trees just because they have the same answers?

<details>
<summary>Put them in a larger expression</summary>

Apply the [probe](equality.md) to each. The proposed equation would also identify the two different finite answer labels. The lazy model distinguishes them. Equality on all calls forgets a distinction that application in the other position can reveal.

</details>

For a deeper question, ask [which theories actually come from models](../../index/CLAIMS.md#foundationstheories). Allowing [weaker structure](../../index/CLAIMS.md#foundationslax-completeness) changes the answer.

[← Previous](types.md) · [Next → Evidence, categories and recoding](realizability.md) · [Glossary](../GLOSSARY.md)
