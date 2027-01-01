# When is it worth replacing a program?

[All topics](README.md) · [Counting work](../learn/cost.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

An upgrade costs more at installation but saves work on every later request. [Try the arithmetic](EXAMPLES.md#when-does-an-installation-pay-for-itself) before opening the proof.

## What we know

For `k` queries in the fixed zero-parameter example, keeping the installed program costs `157 + 688k` evaluation rules. Installing a replacement costs `120885 + 628k`. Asking the receiver to return a status alongside the state and then selecting the state costs `120920 + 628k`. The three answer lists agree. Both upgrades first save work at 2,013 queries.

## Where the result stops

Returning the pair adds 27 rules and selecting the state adds eight. The driver discards the status. At 2,013 queries the saving falls from 52 to 17 rules. The stored states differ. The original receiver already checks admission once, so savings from avoiding duplicate checks in another example do not apply. The counts use `EvalC`.

## Next question

Can a sequence of updates keep the status visible and recover from a malformed request? Count all preparation and compare the actual source a program can inspect.

## Read the proof

Start with [IntRecNextPairNumeric](../../TreeCalculus/IntRecNextPairNumeric.lean). Find `irnPairCrossover`. Compare the returned states before reading the final inequality. Older draft labels in Numeric and Pair predate their inclusion in the modular build.

Related question · [Can code run its own certified programs?](item11.md)

<details>
<summary>Source files for Item06 · Intensional recursion and source-faithful code change</summary>

**Library**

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

</details>
