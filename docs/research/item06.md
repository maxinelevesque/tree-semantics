# Item06 · Intensional recursion and source-faithful code change

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Give programs that inspect their own code a precise source semantics, then justify open code transformation and actual installation. Binder-aware transformation is an intermediate milestone toward modular intensional recursion and a proof-based source agent.

## What the evidence shows

For the fixed zero-parameter benchmark, the preinstalled driver costs 157 + 688k rules. The original paid driver costs 120885 + 628k. Returning status and projecting the installed state costs 120920 + 628k. All three produce the same query observations. Both paid drivers first win at 2,013 queries.

## Limits

The pair receiver adds 27 rules. Projecting the installed state and discarding status adds eight. At 2,013 queries the saving falls from 52 to 17 rules. The original numeric receiver already admits once. Savings against a different, double-checking status agent on a multi-update stream do not transfer here. The preinstalled state differs from the installed state. These are EvalC counts.

## Next question

Keep the status observable across a sequence of updates. Prove agreement after a malformed request and recovery, including all preparation and the literal source visible under quotation.

The build labels at the top of Numeric and Pair date from their drafting. Both files are part of the modular check for this distribution.

## Start in the library

- [IntRecNextPairNumeric](../../TreeCalculus/IntRecNextPairNumeric.lean)
- [IntRecNextAgent](../../TreeCalculus/IntRecNextAgent.lean)
- [IntRecNextLoop](../../TreeCalculus/IntRecNextLoop.lean)
- [IntRecNextNumeric](../../TreeCalculus/IntRecNextNumeric.lean)
- [IntRecNextPair](../../TreeCalculus/IntRecNextPair.lean)
- [IntRecNextRuntime](../../TreeCalculus/IntRecNextRuntime.lean)
- [IntRecNextStatus](../../TreeCalculus/IntRecNextStatus.lean)
- [IntRecNextStream](../../TreeCalculus/IntRecNextStream.lean)
- [IntRecNextStreamExact](../../TreeCalculus/IntRecNextStreamExact.lean)
- [IntRecPushAmortized](../../TreeCalculus/IntRecPushAmortized.lean)
- [IntRecPushBoundary](../../TreeCalculus/IntRecPushBoundary.lean)
- [IntRecPushCosts](../../TreeCalculus/IntRecPushCosts.lean)
- [IntRecPushHorizon](../../TreeCalculus/IntRecPushHorizon.lean)
- [IntRecPushResidual](../../TreeCalculus/IntRecPushResidual.lean)
- [IntRecPushRuntime](../../TreeCalculus/IntRecPushRuntime.lean)
