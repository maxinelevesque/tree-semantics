# What does an unfinished program mean?

[Handbook](../README.md) · [Previous](cost.md) · [Glossary](../GLOSSARY.md)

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

Read `D ≅ (1 + D + D × D)⊥` in the [algebra chapter](../out/preprint/sec-algebra.tex) from the inside out. The 1 offers a single leaf choice. A D supplies one child. A product `D × D` supplies an ordered pair. The plus signs keep the choices distinct. The bottom marker adds the possibility of no answer yet. The symbol `≅` says that unpacking and repacking go both ways.

[`Tm.den_eq_tree_iff`](../../TreeCalculus/ToposCore.lean) gives a test for the model. An expression has the meaning of a given finite tree exactly when it reduces to that tree. This connection between the model and computation is called **adequacy**.

## How much can we identify?

The **theory** of a model collects the equations it validates. Replacing a subexpression by an equal one must preserve equality in larger expressions. The [lazy theory](../../TreeCalculus/Meaning.lean) has a striking property. Start with all its equations. Now declare two previously distinct meanings equal. Under the theory laws this collapses every pair of terms to equality. Search for `bt_maximal`.

**Try it.** Could this theory identify our two identity trees just because they have the same answers?

<details>
<summary>Put them in a larger expression</summary>

Apply the [probe](equality.md) to each. The proposed equation would also identify the two different finite answer labels. The lazy model distinguishes them. Equality on all calls forgets a distinction that application in the other position can reveal.

</details>

For a deeper question, ask [which theories actually come from models](../../index/CLAIMS.md#foundationstheories). Allowing [weaker structure](../../index/CLAIMS.md#foundationslax-completeness) changes the answer.

[Next → Realizability](realizability.md) · [Result finder](../RESULTS.md)
