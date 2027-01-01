# How can a decision adapt to a reply?

[All topics](README.md) · [Proofs and checking](../learn/evidence.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

A program sends a probe and uses the reply to decide what to do. If it already has a trusted copy of the expected answer, how much has it actually learned?

## What we know

One procedure compares the entire record after the probe with a trusted reference. On success it pays for the comparison plus nine evaluation rules. Another example, CodeLoop, passes state from one call to the next inside one tree program.

## Where the result stops

The exact comparison assumes the expected contents are known. A recorded key alone gives no authentication. The complete accepting example uses a fixed opponent. The Formation statement relates three separate evaluations, and its individual cost parameters still need executions to justify them.

## Next question

Can a policy chosen before the reply accept two previously unseen answers and reject a third, using a probe chosen from the actual history?

## Read the proof

Start with [GatAdaptivePushCodeLoop](../../TreeCalculus/GatAdaptivePushCodeLoop.lean). Follow the state through `gapCodeTwice` and compare [the three separate evaluations](../../TreeCalculus/GatAdaptivePushFormation.lean).

Related question · [A receiver that installs a policy](N5.md)

<details>
<summary>Source files for Item08 · Grounding limits and adaptive evidence-driven agents</summary>

**Library**

- [GatAdaptivePushArena](../../TreeCalculus/GatAdaptivePushArena.lean)
- [GatAdaptivePushBoundary](../../TreeCalculus/GatAdaptivePushBoundary.lean)
- [GatAdaptivePushCodeLoop](../../TreeCalculus/GatAdaptivePushCodeLoop.lean)
- [GatAdaptivePushFormation](../../TreeCalculus/GatAdaptivePushFormation.lean)
- [GatAdaptivePushGenerated](../../TreeCalculus/GatAdaptivePushGenerated.lean)
- [GatAdaptivePushHistory](../../TreeCalculus/GatAdaptivePushHistory.lean)
- [GatAdaptivePushPinned](../../TreeCalculus/GatAdaptivePushPinned.lean)
- [GatAdaptivePushReciprocal](../../TreeCalculus/GatAdaptivePushReciprocal.lean)
- [GatAdaptivePushRecovery](../../TreeCalculus/GatAdaptivePushRecovery.lean)
- [GatAdaptivePushSeedSession](../../TreeCalculus/GatAdaptivePushSeedSession.lean)
- [GatAdaptivePushStorage](../../TreeCalculus/GatAdaptivePushStorage.lean)

</details>
