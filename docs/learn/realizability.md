# When a program is evidence

[Handbook](../README.md) · [Part II](../README.md#programs-and-models) · Lesson 8 of 13 · [Result](../RESULTS.md#realizability) · [Paper](../PAPERS.md#categorical-semantics)

Suppose a supplier knows a number n. You receive a tree a as a receipt for n and promise to return a receipt for n + 1. The catch is that nobody tells you n separately.

Let `P(n,a)` mean “a is the numeral for n”, using [our stem encoding](types.md). Let `Q(n,b)` mean “b is the numeral for n + 1”. A single program solves the problem for every n. Run `leaf` on a. It adds a stem.

## Read a formula as a job description

A **predicate** describes a condition. In realizability we say which pieces of evidence, called **realizers**, support the condition. Here is the [entailment relation](../out/preprint/sec-tripos.tex) in the notation of these lessons.

```text
∃ e, ∀ n a, P(n,a) → ∃ b, Eval e a b ∧ Q(n,b)
```

You must choose e before seeing n. The output b can depend on the actual run. If you have evidence for two claims, you can pair the receipts. To support a choice between them, tag the receipt with the side it belongs to. To support an implication, provide a program that converts evidence. This is how logical operations acquire computational content.

**Try it.** Change P so that the only receipt for every n is the same leaf. Can you still produce the correct successor numeral?

<details>
<summary>Compare zero and one</summary>

Your program gets exactly the same input both times. It would have to return both the numeral one and the numeral two. [Determinism](proofs.md) rules that out. Choosing a different program for each n would move the existential quantifier inside the universal one.

</details>

## Why the paper talks about categories

A **category** has objects and arrows you can compose. Every object has an identity arrow, and grouping consecutive compositions makes no difference. Think of sets and functions. Now equip each element of a set with at least one possible receipt. Such a set is an **assembly**. An arrow must have a single program that turns receipts for inputs into receipts for their images. Composing two arrows means passing the first receipt on to the second program.

## What changes when we number the programs?

Compose the successor converter with itself. On the receipt `leaf` for zero, the first run gives `stem leaf`. The second gives `stem (stem leaf)`. We have a single procedure that takes a receipt for n to one for n + 2.

Now change how we store the receipts. [`Tree.code`](../../TreeCalculus/Machine.lean) assigns zero to a leaf and `2k + 1` to a stem whose child has code k. Look at the two runs again.

| Receipt | Number it represents | Code of the whole tree |
| --- | ---: | ---: |
| `leaf` | 0 | 0 |
| `stem leaf` | 1 | 1 |
| `stem (stem leaf)` | 2 | 3 |

**Try it.** If someone sends the code 3, which number does the next receipt represent and what code should you send back?

<details>
<summary>Separate the message from its encoding</summary>

The incoming receipt represents two. Its successor represents three, with code `2 × 3 + 1 = 7`. Applying arithmetic successor directly to the code would give 4.

</details>

The [categorical paper](../out/preprint/sec-effective.tex) asks whether *every* entailment survives a change between tree programs and numbered programs. A translation can preserve the existence of evidence converters while still giving different codes to the two identity trees. It need not erase their visible differences.

## A preview of the categorical result

A **tripos** organizes predicates, their logic and how they change when you substitute inputs. A **topos** is a category with enough structure to reason about objects, maps and predicates internally. In the [topos construction](../out/preprint/sec-topos.tex), equality itself carries evidence. Look for three landmarks.

- Finite limits let us form products and impose equations.
- Exponentials give objects representing maps.
- A subobject classifier lets an arrow describe membership in a subobject.

[`elementaryTopos`](../../mathlib/TreeCalculusMathlib/Exponentials.lean) packages the structure using Mathlib. [`effective_tripos`](../../mathlib/TreeCalculusMathlib/Partrec.lean) compares entailment to a familiar numbering of computable programs. The [identification with the effective topos](../../index/CLAIMS.md#foundationseffective-topos) also uses a standard mathematical passage from triposes to toposes. The manuscript flags that step as external to the formal proof.

[← Previous](models.md) · [Next → Fixed points, countdowns and streams](recursion.md) · [Glossary](../GLOSSARY.md)
