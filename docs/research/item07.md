# What can a checker prove about itself?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

An outside mathematician can verify that a checker handles a particular case correctly. Can the reasoning system that contains the checker express and prove that fact using its own rules?

## What we know

The model represents operations by numbers. In a fixed setting where operations are constant, the internal interpretation handles the zero case and five rules called B6 through B10. The construction includes decoding by parity, recursion and substitution. A separate receiver routes checked evidence and uses installed state later.

## Where the result stops

Lean can produce a proof for each chosen input while the smaller system still lacks a single proof covering all inputs. The last lookup case and the step combining it with the earlier cases remain open.

## Next question

Can we give a finite certificate for the lookup and substitution required by rule B11, then test it on an actual receiver?

## Read the proof

Start with [GatInternalPushRules](../../TreeCalculus/GatInternalPushRules.lean). Identify the cases covered and look at [how expressions are decoded](../../TreeCalculus/GatInternalPushDecode.lean).

Related question · [Proving a refusal safe](item09.md)

<details>
<summary>Source files for Item07 · Internal checker facts and relative soundness</summary>

**Library**

- [GatInternalPushAdmission](../../TreeCalculus/GatInternalPushAdmission.lean)
- [GatInternalPushCodeSubstitution](../../TreeCalculus/GatInternalPushCodeSubstitution.lean)
- [GatInternalPushDecode](../../TreeCalculus/GatInternalPushDecode.lean)
- [GatInternalPushInvariant](../../TreeCalculus/GatInternalPushInvariant.lean)
- [GatInternalPushRules](../../TreeCalculus/GatInternalPushRules.lean)

</details>
