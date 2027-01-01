# A type says which differences matter

[Handbook](../README.md) · [Part II](../README.md#programs-and-models) · Lesson 6 of 13 · [Result](../RESULTS.md#meaning-and-equality) · [Paper](../PAPERS.md#meaning-and-cost)

Suppose we encode zero as `leaf`, one as `stem leaf`, and each next number by adding a stem. The program `leaf` now serves as successor. If someone passes it a fork it still runs. The result falls outside our chosen number encoding.

To specify a function on numbers we need a way to say which inputs belong and when two outputs count as equal. One relation can do both jobs.

## Build a small type

Write `x ~ y` when x and y are encodings of the same number. Ask three questions.

| Pair | Related? | Why? |
| --- | --- | --- |
| `leaf` and `leaf` | yes | Both encode zero. |
| `leaf` and `stem leaf` | no | They encode different numbers. |
| `fork leaf leaf` and itself | no | Neither occurrence encodes a number. |

The relation is **symmetric** (you can exchange the two sides) and **transitive** (if x agrees with y and y agrees with z, x agrees with z). This is a **partial equivalence relation**, or PER. The values that belong to the type are exactly those related to themselves. “Partial” allows the last row.

## What does a function promise?

For the function type `A → B`, give two functions any related inputs at A. They must return related outputs at B. For our number type, the two identities pass together, as do two copies of successor. Compare successor with identity on zero. Both return, but one gives one and the other gives zero. Their outputs are unrelated. A program diverging on zero fails even when paired with itself.

The **code type** `□A` keeps the values of A and requires literal equality between related values. A proof that two functions agree on numbers cannot promote them to identical code. The [probe](equality.md) explains the danger of doing so.

An **environment** gives a value to each free variable in an expression. The [abstraction theorem](../out/synthesis/sec-types.tex) says that for a well-typed expression, related environments give related results. To use it for an optimization, put the proposed replacements into two environments, leaving the other variables alone. Show that the replacements are related at the type the expression assigns to the hole. The theorem then gives the result at the output type. [Trace the declarations](../../index/CLAIMS.md#optimizerrewrite-positions).

**Try it.** Can you exchange the two identities in a hole of type `□(Number → Number)` by that argument?

<details>
<summary>Check the relation at the hole</summary>

No. They pass the function test but fail the extra literal equality check. A specific expression may still ignore the difference. The general proof needs the stronger premise.

</details>

In a **dependent** function type, written `Π x : A, B x`, the output specification can depend on the input. For example, given a number n, return a list of length n. This is one reason a [checker working with unknown inputs](symbolic.md) needs to track what it has learned.

[← Previous](programs.md) · [Next → The meaning of a partial result](models.md) · [Glossary](../GLOSSARY.md)
