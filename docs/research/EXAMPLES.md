# Five questions you can check by hand

[First tree program](../START.md) · [All topics](README.md) · [Glossary](../GLOSSARY.md)

Each example changes one thing and asks what you could observe. The first four lead to the Lean library. The last uses a separate experiment. To find a named theorem, open the linked source and search for its name.

## When does an installation pay for itself?

You can keep a program that is already installed or pay to replace it with one that answers each query more cheaply. Both give the same list of answers for this benchmark. Let `k` be the number of queries. Count one step for each use of a formal evaluation rule.

| Choice | Setup | Per query |
| --- | ---: | ---: |
| Keep the old program | 157 | 688 |
| Install the new program and return its state | 120,885 | 628 |
| Return status and state, then select the state | 120,920 | 628 |

Take the last option. You spend 120,763 extra steps up front and save 60 on every query. After 2,012 queries you have recovered 120,720 steps and still owe 43. The next query puts you 17 ahead.

Why does the middle option cross over at the same time? It saves 35 steps on setup. At 2,012 queries that still leaves a deficit of eight. At 2,013 it saves 52. No timing measurements enter this calculation.

**Check the claim.** In [irnPairCrossover](../../TreeCalculus/IntRecNextPairNumeric.lean), look for the three occurrences of `irnObs`. These outputs agree even though the stored programs differ. The final inequality gives the exact threshold for the last option. [How the receiver spends those 35 steps](item06.md)

## What did the negative answer reject?

Suppose a new system contains a law saying two expressions are equal. Ask whether the equality also holds in reverse. A proof can cite the law and use symmetry.

Two translations install successfully in the same target system. One carries a proof the new checker accepts for this question. The other carries a proof it rejects. The law is available in both cases. The difference lies in which evidence made the trip.

**Check the claim.** [n3pCommon_proof](../../TreeCalculus/GatDescentPushCommonProof.lean) gives the independent proof by symmetry. Declaration 5 is the fourth law because a sort and an operation come first and numbering starts at zero. Lean checks this additional proof at the host level. The installed programs still give different answers. [Follow the translations](N3.md)

## Can two valid messages lead to opposite decisions?

Ask a receiver to call operation 6 with no arguments. Before the call, send one of two checked messages. Each installs a different rule for how many arguments the operation takes.

| First claim in the message | Installed rule | Call with no arguments |
| --- | --- | --- |
| An empty list of assumptions is valid | Expect zero arguments | Accept |
| A particular term is valid | Expect one argument | Reject |

Both messages carry the same checked placeholder in their second slot. Now keep the term claim but attach the proof for the empty list. This time the receiver refuses the message itself, before the proposed policy can take effect.

**Check the claim.** [gfpContent_distinguish](../../TreeCalculus/GatFormationPushContent.lean) fixes the starting receiver and sender record. The receiver compares the first claim with a particular encoded value. [What remains to be checked about the sender](N5.md)

## Which experiment can detect a phase?

Imagine two transformations with the same probabilities of success and failure. Measuring only that flag cannot tell them apart. At input 5, keep both possibilities available and apply the inverse of the first transformation. Then ask whether the system returned to its starting state.

For the original transformation, the two contributions add to ½ + ½ = 1. For the alternative, they add to ½ − ½ = 0. Squaring the magnitude gives return probabilities of one and zero. The relative sign matters because the two contributions can interfere.

**Try a control.** At input 0 only the failure part is present. Changing the sign of the entire state leaves the probability unchanged. [qspReturn_observation](../../mathlib/TreeCalculusMathlib/QTreeSyncPushObservation.lean) proves the matrix calculation. [What changes after two stages?](item12.md)

## Why can two failed inverse tests have different outcomes?

Two different graph rewrites can end at the same graph. Can we find a graph one step before both starting points? Read each arrow as one rewrite. The labels count cells of a particular kind called `f`.

```text
Two rules                    One rule used twice

                                 start (0)
                                ↙         ↘
left (0)   right (0)        left (1)   right (1)
       ↘   ↙                       ↘   ↙
     end (1)                     end (2)
```

On the left, every rule produces an `f`, so neither starting point could be the result of a previous rewrite. On the right, [four actual rewrites](../../experiments/TreeCalculus/IxRevSalNetSquare.lean) supply the missing starting point. In both examples, the final graph alone admits competing explanations of the last step.

**Try to break the counting test.** Put an extra `f` on an unused connection in the left example. On paper its counts become 1, 1 and 2, just like the lower three graphs on the right. [peak_inventory](../../experiments/TreeCalculus/IxRevSalNetCells.lean) proves the original counts. [Try marking the newly produced cell](NET-MARKS.md) to see why its position matters even with the extra cell present. [Replay this experiment separately](../../experiments/README.md)
