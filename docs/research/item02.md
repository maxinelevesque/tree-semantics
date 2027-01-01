# Can different proof systems cooperate?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

Imagine three programs passing a request around a loop. Each has its own language for describing acceptable requests. If one changes the rules, can the next still check the request and do the job?

## What we know

In the three-participant example, each program translates an earlier request, checks it under its current rules and uses the operation installed in its returned state. An incoming message can change what a participant can do.

## Where the result stops

Each participant starts with specified background information and installs once. The proof about what information is necessary concerns an observer who cannot inspect raw state, measure timing or ask questions early.

## Next question

Can a second installation reuse the translations and the balances left by the first? What if a participant then withdraws an assumption?

## Read the proof

Start with [GatNetworkPushSignalCycle](../../TreeCalculus/GatNetworkPushSignalCycle.lean). Follow the request around the cycle. Compare [the information available to each observer](../../TreeCalculus/GatNetworkPushSignalNecessity.lean).

Related questions · [Local agreement](N1.md) and [changing languages](N3.md)

<details>
<summary>Source files for Item02 · Heterogeneous reasoning and mutual change</summary>

**Library**

- [GatNetworkPushCompatibility](../../TreeCalculus/GatNetworkPushCompatibility.lean)
- [GatNetworkPushMutual](../../TreeCalculus/GatNetworkPushMutual.lean)
- [GatNetworkPushSignalCycle](../../TreeCalculus/GatNetworkPushSignalCycle.lean)
- [GatNetworkPushSignalNecessity](../../TreeCalculus/GatNetworkPushSignalNecessity.lean)

</details>
