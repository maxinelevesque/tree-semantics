# Item05 · Incremental proof search and retained work

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Avoid repeating already-paid certificate enumeration/checking, preserve exact answers under an explicit theory, and connect retained search to funded reasoning agents. The long-term goal includes persistent strategic use and honest implementation costs.

## What the evidence shows

In one grade-five workload, retained search uses 374,339 evaluation rules and 17 root checks. Cold search uses 667,276 rules and 32 checks. The service passes returned state between queries, rechecks retained rows after a theory change and can suspend and resume first-order work.

## Limits

The measured saving is for one workload with early stopping. The invalidation test concerns bounded syntactic provability. Conservation of compiler weight does not count individual tree steps or physical memory.

## Next question

Compare cold and retained search on a growing stream with identical answers and initialization. Vary invalidation frequency and count the storage needed for the retained rows.

## Start in the library

- [GatSearchPushFamily](../../TreeCalculus/GatSearchPushFamily.lean)
- [GatSearchPushGames](../../TreeCalculus/GatSearchPushGames.lean)
- [GatSearchPushInvalidate](../../TreeCalculus/GatSearchPushInvalidate.lean)
- [GatSearchPushResume](../../TreeCalculus/GatSearchPushResume.lean)
- [GatSearchPushService](../../TreeCalculus/GatSearchPushService.lean)

## Experiments outside the library

- [GatSearch15Incremental](../../experiments/TreeCalculus/GatSearch15Incremental.lean)
