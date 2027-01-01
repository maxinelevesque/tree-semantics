# What does a tree cost as a graph?

[Handbook](../README.md) · [Previous](evidence.md) · [Glossary](../GLOSSARY.md)

Take the constant program `fork leaf y` and give it a tree with a thousand nodes. It returns y in one strict rule. What happens to those thousand nodes? If every node occupies storage, discarding a reference and clearing the structure can be very different operations.

## Make the connections explicit

An **interaction net** is a graph built from cells. Each cell has one special connection point, its principal port, and may have other ports. Two cells connected at their principal ports make an **active pair**. A matching rule removes the pair, inserts replacement cells and reconnects the exposed wires.

```text
external wires ── [cell A] •────• [cell B] ── external wires
                           active pair
```

The [tree compiler](../out/preprint-inets/sec-tree.tex) turns a tree call into a net. In the eager version an eraser travels through the discarded input and a duplicator materializes copies. The [exact count](../../TreeCalculus/IxTreeCost.lean) ties a strict evaluation to the length of every finishing run of its compiled application.

For the K case on an already supplied tree z, the [interaction count](../out/preprint-inets/sec-cost.tex) is `2 + size(z)`. A leaf needs three interactions. A thousand nodes need 1,002. The answer remains y. This comparison counts different operations from the [strict rule counter](cost.md).

## Which event happened first?

Imagine two independent interactions A and B whose results are both required by C. The lists ABC and BAC are different histories, each consistent with the same dependencies. Neither list makes A an unavoidable cause of B.

The [causal order](../out/preprint-inets/sec-causal.tex) puts A before B when *every* finishing run does. A **linear extension** is a list containing each event once that respects that order. For a well-formed source with a finishing run and a well-formed deterministic table, [every such list can be realized](../../TreeCalculus/IxEventEnable.lean). The longest chain tells us how many rounds remain if we fire all available events at each round.

**Try it.** If A and B each take one round and C needs both, which event can come last? What if we remove C?

<details>
<summary>Draw the two orders</summary>

With C, it must be last. Without it, both AB and BA are valid. A fixed final graph or length need not select a unique last event.

</details>

[History nets](../out/preprint-inets/sec-history.tex) store extra records. The later [inverse examples](../research/NET-MARKS.md) ask a different question in a separate formalism. Given two possible last steps, can their sources have a common predecessor? Forward agreement on an answer alone cannot settle this.

[Next → Phase and measurement](quantum.md) · [Result finder](../RESULTS.md)
