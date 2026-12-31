# Item11 · Resource-certified reflection and full-grade hierarchy

[Research questions](README.md) · [Evidence and scope](../STATE.md)

Build a useful checked reflective language: independent machine compilation, execution of certified source in its own language, and hierarchy bounds covering time, output and retained-environment peak.

## What the evidence shows

For the clock family, the checkers assign degree d + 1 to time, output and peak. The lower bound for peak follows because the output itself must fit. The degree equality closes the earlier one-sided estimate.

## Limits

Checker grades need not be tight measurements of actual runtime. The output floor does not establish a lower bound on auxiliary storage. Compiled size is relative to program mass.

## Next question

Include the cost of producing a descriptor on the same reflective run, then isolate space used beyond the output.

## Start in the library

- [ReflGrade15SharpBound](../../TreeCalculus/ReflGrade15SharpBound.lean)
- [ReflPolyMachineChecked](../../TreeCalculus/ReflPolyMachineChecked.lean)
- [ReflPolyMachineReverse](../../TreeCalculus/ReflPolyMachineReverse.lean)
- [ReflPolyPushClockLower](../../TreeCalculus/ReflPolyPushClockLower.lean)
- [ReflPolyPushClockPeak](../../TreeCalculus/ReflPolyPushClockPeak.lean)
- [ReflPolyPushCompilerSize](../../TreeCalculus/ReflPolyPushCompilerSize.lean)
- [ReflPolyPushPeakExact](../../TreeCalculus/ReflPolyPushPeakExact.lean)
- [ReflPolyPushProductionObstruction](../../TreeCalculus/ReflPolyPushProductionObstruction.lean)
- [ReflPolyPushReflectCost](../../TreeCalculus/ReflPolyPushReflectCost.lean)
- [ReflPolyPushTransducer](../../TreeCalculus/ReflPolyPushTransducer.lean)
