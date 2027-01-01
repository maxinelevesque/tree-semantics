# How much proof can a program afford?

[Handbook](../README.md) · [Previous](symbolic.md) · [Glossary](../GLOSSARY.md)

Imagine a game between two programs. Each gets to see the other’s code. Each chooses whether to cooperate. Always trusting the other side is risky. What if a program cooperates precisely when it can find a short proof that its opponent will cooperate with it?

## Put a checker inside the game

A **formula** encodes a claim. A **proof** is a tree recording how the claim follows from allowed rules. A **checker** inspects the tree and the claim. A **search** tries candidates. In the [bounded Löb manuscript](../out/preprint-lob/sec-system.tex), both checking and searching can be run by tree programs. Lean is used outside the game to prove facts about what those programs do.

Write `□ₖ P` for “there is an accepted proof of P of size at most k” in the specified system. The box here refers to provability. The [box on a type](types.md) restricted equality to code.

Suppose the only accepted proof in a tiny example has six nodes. A complete size-five search can come up empty even when P is true. At six it must find a witness. Neither number tells us how many rejected candidates the search visited.

## Let the programs meet themselves

Call the policy above FairBot. For a meeting of identical bots, write P for the claim that FairBot cooperates with itself. The program inspects proofs of precisely this claim. Its behaviour gives the system a way to establish `□ₖ P → P`.

Why does that help? An ordinary implication alone does not supply its premise. The [bounded Löb argument](../out/preprint-lob/sec-lob.tex) uses the proof system’s ability to describe its own proofs, build self-referential statements and bound the cost of combining proofs. When the defining implication has a sufficiently short proof and the budget covers the construction, the argument produces a proof of P. The [FairBot chapter](../out/preprint-lob/sec-fairbot.tex) tracks those conditions. The thresholds are enormous. The outcomes are proved mathematically without executing a search of that size.

[PrudentBot](../out/preprint-lob/sec-prudent.tex) asks a further question about the opponent’s response to a defector. Here is the [outcome table](../../TreeCalculus/GatPrudentBotGames.lean) for the common system, assuming the budget k meets `gpbThr ≤ k`. Each entry is the **row player’s** action against the column player. C means cooperate and D means defect.

| Player | Always defects | Always cooperates | FairBot | PrudentBot |
| --- | --- | --- | --- | --- |
| Always defects | D | D | D | D |
| Always cooperates | C | C | C | C |
| FairBot | D | C | C | C |
| PrudentBot | D | D | C | C |

Read both directions of the second and fourth players’ meeting. The unconditional cooperator offers cooperation. PrudentBot declines because that opponent would also cooperate with a defector. Find `gpbTable` and compare its last four conclusions with the last row.

**Try it.** A checker rejects a proof that `b = a` in a theory containing `a = b`. What can you conclude?

<details>
<summary>Find another route</summary>

That submission failed. Cite the law and use symmetry to derive its reverse. In the [migration example](../research/EXAMPLES.md#what-did-the-negative-answer-reject), the host checker verifies a common proof even though two installed programs disagree about their carried evidence. Neither installed program automatically searches for that extra proof.

</details>

For what a budget permits you to infer, read the [logic of budgets](../out/preprint-lob/sec-budgets.tex). For the difference between the cost of one proof and a lower bound on all proofs, try [the cheaper alternative](../research/item03.md).

[Next → Interaction nets](nets.md) · [Result finder](../RESULTS.md)
