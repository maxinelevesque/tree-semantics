# When can a search reuse old work?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

A service answers a series of proof requests. It could start over each time or save earlier results. If the rules change between requests, which saved answers can it still trust?

## What we know

In one fixed workload at search grade five, starting fresh takes 667,276 evaluation rules and 32 root checks. Saving work between requests takes 374,339 rules and 17 checks. The service passes the state it returns to the next request, rechecks saved entries after a change of theory and can pause and resume a search.

## Where the result stops

These counts include early stopping on this workload. The invalidation test concerns what can be proved within a size bound in a particular formal system. A measure of compiled syntax alone tells us neither execution cost nor memory usage.

## Next question

How do the savings change as the request stream grows and the rules change more often? Compare identical answers and starting conditions, including the cost of keeping the saved entries.

## Read the proof

Start with [GatSearchPushService](../../TreeCalculus/GatSearchPushService.lean). Look for how one request hands state to the next. Then see [which entries become invalid](../../TreeCalculus/GatSearchPushInvalidate.lean).

Related question · [Storage and sharing](item04.md)

<details>
<summary>Source files for Item05 · Incremental proof search and retained work</summary>

**Library**

- [GatSearchPushFamily](../../TreeCalculus/GatSearchPushFamily.lean)
- [GatSearchPushGames](../../TreeCalculus/GatSearchPushGames.lean)
- [GatSearchPushInvalidate](../../TreeCalculus/GatSearchPushInvalidate.lean)
- [GatSearchPushResume](../../TreeCalculus/GatSearchPushResume.lean)
- [GatSearchPushService](../../TreeCalculus/GatSearchPushService.lean)

**Experiments outside the library**

- [GatSearch15Incremental](../../experiments/TreeCalculus/GatSearch15Incremental.lean)

</details>
