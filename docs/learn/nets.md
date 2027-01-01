# What does a tree cost as a graph?

[Handbook](../README.md) · [Part V](../README.md#graph-execution) · Lesson 13 of 13 · [Result](../RESULTS.md#graph-execution) · [Paper](../PAPERS.md#interaction-nets)

Take the constant program `fork leaf y` and give it a tree with a thousand nodes. It returns y in one strict rule. What happens to those thousand nodes? If every node occupies storage, discarding a reference and clearing the structure can be very different operations.

## Make the connections explicit

An **interaction net** is a graph built from cells. Each cell has one special connection point, its principal port, and may have other ports. Two cells connected at their principal ports make an **active pair**. A matching rule removes the pair, inserts replacement cells and reconnects the exposed wires.

```text
external wires ── [cell A] •────• [cell B] ── external wires
                           active pair
```

The [tree compiler](../out/preprint-inets/sec-tree.tex) turns a tree call into a net. In the eager version an eraser travels through the discarded input and a duplicator materializes copies. The [exact count](../../TreeCalculus/IxTreeCost.lean) ties a strict evaluation to the length of every finishing run of its compiled application.

For the K case on an already supplied tree z, the [interaction count](../out/preprint-inets/sec-cost.tex) is `2 + size(z)`. A leaf needs three interactions. A thousand nodes need 1,002. The answer remains y. This comparison counts different operations from the [strict rule counter](cost.md).

## Follow one eraser

Apply `fork leaf y` to a leaf. Here are the three interactions from the [eager rule table](../out/preprint-inets/sec-tree.tex). The symbols name the cells that meet at their principal ports.

```text
A •──• F    Application meets the function fork. Send T to its left child.
T •──• L    T sees a leaf. Keep y as the result and send E to the argument.
E •──• L    The eraser consumes the argument leaf.
```

The leaves on the last two lines come from different places. The first selects K. The second is the discarded input.

**Try it.** Replace the input by `fork leaf leaf`. The eraser meeting a fork sends one eraser to each child. How many interactions are there? Which ones can exchange places?

<details>
<summary>Count cells touched by the eraser</summary>

The first two interactions are unchanged. Erasing the input takes three more, one for the fork and one for each leaf. This gives five in total. Once the fork has been erased, either child can go first. The dependency order leaves that choice open.

</details>

## Which event happened first?

Imagine two independent interactions A and B whose results are both required by C. The lists ABC and BAC are different histories, each consistent with the same dependencies. Neither list makes A an unavoidable cause of B.

The [causal order](../out/preprint-inets/sec-causal.tex) puts A before B when *every* finishing run does. A **linear extension** is a list containing each event once that respects that order. For a well-formed source with a finishing run and a well-formed deterministic table, [every such list can be realized](../../TreeCalculus/IxEventEnable.lean). The longest chain tells us how many rounds remain if we fire all available events at each round.

**Try it.** If A and B each take one round and C needs both, which event can come last? What if we remove C?

<details>
<summary>Draw the two orders</summary>

With C, it must be last. Without it, both AB and BA are valid. A fixed final graph or length need not select a unique last event.

</details>

[History nets](../out/preprint-inets/sec-history.tex) store extra records. The later [inverse examples](../research/NET-MARKS.md) ask a different question in a separate formalism. Given two possible last steps, can their sources have a common predecessor? Forward agreement on an answer alone cannot settle this.

[← Previous](evidence.md) · [Next → Compare the three identities](../README.md#a-problem-to-carry-through-the-course) · [Glossary](../GLOSSARY.md)
