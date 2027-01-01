# Can a program safely delegate a decision?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

Suppose a service replaces the procedure that decides which requests to accept. The replacement can change some answers. Which promises made by the old service still hold, and how much evidence must it carry forward?

## What we know

A small, fixed checker examines evidence before running the installed procedure. The proof follows the state each call returns into the next call. Across a finite sequence of changes, the specified commitment survives even when a later procedure answers the same request differently.

Sharing matters here. One family stores repeated pieces of evidence once. The compact state grows polynomially, while spelling out every use separately takes exponential space in the syntax.

## Where the result stops

An outside process supplies the sequence of changes. The proof fixes the checker, allowed procedures and initial conditions. The size comparison concerns representations. An execution time comparison would require counting the work of using them.

## Next question

If an assumption is withdrawn, can the service find replacement evidence and renew or refuse the delegation before it spends its budget?

## Read the proof

Start with [GatDagPushKernel](../../TreeCalculus/GatDagPushKernel.lean). Identify the check that stays fixed. Then follow the returned state in [the execution](../../TreeCalculus/GatDagPushExecute.lean).

Related question · [Which earlier proofs can be reused?](item05.md)

<details>
<summary>Source files for Item01 · Shared evidence and persistent safe delegation</summary>

**Library**

- [GatDagPushExecute](../../TreeCalculus/GatDagPushExecute.lean)
- [GatDagPushKernel](../../TreeCalculus/GatDagPushKernel.lean)
- [GatDagPushPersistentFamily](../../TreeCalculus/GatDagPushPersistentFamily.lean)

</details>
