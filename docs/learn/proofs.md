# How to read a mathematical claim

[Handbook](../README.md) · [Part I](../README.md#calculus-and-observation) · Lesson 2 of 13 · [Result](../RESULTS.md#meaning-and-equality) · [Paper](../PAPERS.md#meaning-and-cost)

Start with the claim “the same call cannot return two different answers.” To see what a proof must do, imagine writing down every successful call on a slip of paper. Each slip has three entries, the program, input and output.

A **set** is a collection. A **relation** selects allowed combinations of entries. The allowed triples here form the relation `Eval`. A **function** assigns exactly one result to each input. A **partial function** may leave some inputs unanswered.

## Read from the outside in

Here is [`Eval.det`](../../TreeCalculus/Algebra.lean) with the hidden variables made explicit in mathematical notation.

```text
∀ a b c d, Eval a b c → Eval a b d → c = d
```

Pick any four trees. Suppose you have a slip for `a,b,c` and another for `a,b,d`. You must show that `c` and `d` are the same tree. In Lean a named assumption such as `(h : Eval a b c)` lets the proof refer to the first slip as `h`. The colon in a Lean expression reads “has type” or, for a proof, “is evidence for”.

| Read | As | What would suffice? |
| --- | --- | --- |
| `∀ x, P x` | for every x | An argument for an arbitrary x |
| `∃ x, P x` | for some x | A witness and a proof it works |
| `P → Q` | if P then Q | Derive Q assuming P |
| `P ↔ Q` | exactly when | Prove both directions |
| `P ∧ Q` | both | Supply both proofs |
| `P ∨ Q` | at least one | Supply either proof |
| `¬ P` | P is impossible | Derive a contradiction from P |

## Where do the slips come from?

The [rule card](application.md#a-rule-card) generates them. A K slip needs no smaller slips. An S slip needs three. Lay those three above it and keep going until every branch ends in a rule with no further requirements. This finite object is a **derivation**.

That gives us a proof technique called **induction**. Prove the claim for the simplest derivations. At each larger one, you may use the claim for its smaller parts. For S, two proposed runs have the same left and right subcalls. Induction makes their respective answers equal. Now the last subcalls have identical inputs too, so one more use of induction settles the result. The outer shapes rule out a competing K or triage derivation.

## Match the argument to the Lean proof

Open [`Eval.det`](../../TreeCalculus/Algebra.lean) and find the line beginning `induction h`. It opens one case for each of the seven rules. In the S case the code names the three smaller arguments `ih1`, `ih2` and `ih3`. The letters “ih” stand for induction hypothesis.

```lean
have e1 := ih1 h1
have e2 := ih2 h2
subst e1 e2
exact ih3 h3
```

The first two lines name the equalities of the intermediate answers. The third replaces equals by equals. Only then can the final line apply the third induction hypothesis to the matching final call. Cover the code and try to explain why the last line would be premature at the top.

**Try it.** Compare `∀ a b, ∃ c, Eval a b c` with `∃ c, ∀ a b, Eval a b c`. Would determinism prove either?

<details>
<summary>Move the choice of c</summary>

The first promises an answer to every call. The second chooses one answer for all calls. Determinism promises neither. A divergent program defeats the first. Running `leaf` on two different inputs already defeats the second. To see what a theorem about divergence looks like, find `Tree.exists_divergent` using the [library search](../FIND.md).

</details>

[← Previous](application.md) · [Next → A loop and a discarded branch](evaluation.md) · [Glossary](../GLOSSARY.md)
