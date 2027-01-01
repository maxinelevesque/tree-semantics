# Experiments

The [catalog](catalog.json) gives the paths and hashes of 27 modules outside the library. Use a clean, disposable copy of this distribution on a provisioned Lean machine. The commands below add only native sources to that copy. Run each group from a fresh copy, after inspecting the code. No project credentials are needed.

## Interaction nets

The [two peaks](../docs/research/IN.md) and their dependencies occupy 16 files. [Which cell did the last step produce?](../docs/research/NET-MARKS.md) walks through the marking test and the sufficient condition for a common predecessor. The audit driver is stored as a template outside the module inventory.

```sh
cp experiments/TreeCalculus/IxRevSalNet*.lean TreeCalculus/
cp experiments/audits/IxRevSalNetAudit.lean.in TreeCalculus/IxRevSalNetAudit.lean
lake build TreeCalculus.IxRevSalNetAudit
```

Check the exit code and the 42 selected axiom reports. If a cached build omits the reports, run `lake env lean TreeCalculus/IxRevSalNetAudit.lean` in the same disposable copy after the build. The driver imports the supporting modules. A successful run does not decide the interpretation of an external paper.

## Other probes

The four N2 Record probes and three N3 translation and co-import diagnostics are exploratory. For N2 copy the four GatAffinePushRecord files into TreeCalculus and build their respective module names. For N3 copy the three GatDescentPush files and optionally copy the [recurrence audit](audits/GatDescentPushRecurrenceAudit.lean.in) to TreeCalculus/GatDescentPushRecurrenceAudit.lean. Build the recurrence audit separately from the co-import and signature probes. These groups carry no validation claim for this distribution.

The four older alternatives GatAffine15, GatSearch15Incremental, ReflHeap15EvalCore and ReflHeap15EvalPrefix are historical sources. They may need adaptation. Keep them out of the root imports and the declaration index.
