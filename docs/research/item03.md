# What fits in a proof budget?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

Two programs each look for a proof about the other. Both have a limit on proof size. You find a way of proving a claim that soon exceeds that limit. Could another proof of the same claim still fit?

## What we know

In the original typed proof system, one construction supplies an argument to a rule named `R1`. The argument eventually exceeds every bound of the form `a × n + b` with fixed constants. The proof follows the particular argument selected during the construction.

## Where the result stops

There is a cheaper way to prove the same statement about provability. The large argument therefore gives no lower bound on the size of every proof. The behavior of the original two programs at equal budgets remains open.

## Next question

Can we find a cost that every substitute proof must pay? A replacement that avoids a proposed cost would also answer a useful question.

## Read the proof

Start with [GatBarePushHeadGrowth](../../TreeCalculus/GatBarePushHeadGrowth.lean). Read the construction alongside [the selection rule](../../TreeCalculus/GatBarePushDemandSelective.lean). Watch which proof is being measured.

Related question · [An exact budget threshold](item09.md)

<details>
<summary>Source files for Item03 · Original proof systems and bare budget bots</summary>

**Library**

- [GatBare15Family](../../TreeCalculus/GatBare15Family.lean)
- [GatBarePushDemandFragment](../../TreeCalculus/GatBarePushDemandFragment.lean)
- [GatBarePushDemandSelective](../../TreeCalculus/GatBarePushDemandSelective.lean)
- [GatBarePushHeadGrowth](../../TreeCalculus/GatBarePushHeadGrowth.lean)
- [GatBarePushNoReentry](../../TreeCalculus/GatBarePushNoReentry.lean)

</details>
