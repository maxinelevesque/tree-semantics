# Can a program check its own resource bounds?

[All topics](README.md) · [Counting work](../learn/cost.md) · [Glossary](../GLOSSARY.md) · [How to check a claim](../STATE.md)

If the answer needs a thousand storage units, a machine that holds the whole answer needs at least that many. How much extra space does it need while computing?

## What we know

The language can run certified code. For a family indexed by a degree `d`, the checkers assign degree `d + 1` to time, output size and peak storage. The output itself must fit, which supplies the missing lower bound for the peak grade.

## Where the result stops

These degrees describe bounds assigned by checkers. They can overestimate the work of an execution. The output argument leaves open how much temporary storage is necessary. The compiled size bound depends on a separate measure of program size.

## Next question

Can we include the cost of producing the program description in the same run and measure space beyond the output?

## Read the proof

Start with [ReflPolyPushPeakExact](../../TreeCalculus/ReflPolyPushPeakExact.lean). Find `rppClock_peak_floor` and identify where the size of the result enters the argument.

Related question · [What counts as live memory?](item04.md)

<details>
<summary>Source files for Item11 · Resource-certified reflection and full-grade hierarchy</summary>

**Library**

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

</details>
