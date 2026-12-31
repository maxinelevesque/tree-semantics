/-
# The disjoint-sum execution formula and its trace laws

This umbrella module imports the partial-injection execution formula and
all six trace laws, stated with explicit transports and execution-order
composition (`comp f g` runs `f` first). **`trace_naturality`** allows
arbitrary partial injections on both external interfaces;
**`trace_sliding`** allows an arbitrary partial injection between feedback
objects; **`trace_vanishing_empty`** and **`trace_vanishing_sum`** eliminate
zero and two feedback interfaces; **`trace_superposing`** places an
independent partial injection beside execution; **`trace_yanking`** traces
the sum symmetry to the identity. **`trace_dagger`** commutes with reversal.

`Path` records a finite feedback list. **`path_bound`** bounds a successful
execution by support length plus one applications, and
**`bounded_trace_iff`** identifies bounded Option iteration with the trace
when the listed support covers the feedback type and the evaluator
implements the graph. `rtdProgram_dagger` identifies marker reversal of
six-rule reversible tree programs with graph converse.

Background: Joyal, Street and Verity, "Traced monoidal categories" (1996),
Math. Proc. Camb. Phil. Soc. 119(3), 447--468;
Haghverdi (2000) [from memory, unchecked];
Abramsky, Haghverdi and Scott, "Geometry of Interaction and linear
combinatory algebras" (2002), MSCS 12(5), 625--665; and
Abramsky, "A structural approach to reversible computation" (2005),
TCS 347(3), 441--464. The repository's `lit-categorical.md` sections 2.5
and 5 and `lit-core.md` give the checked bibliographic information for the
1996, 2002 and 2005 references; the original papers were not rechecked here.

Not proved here. Monoidal coherence diagrams and an abstract traced
symmetric monoidal category instance; the Int construction, exponential
functor and retractions needed for a GoI situation, the AHS linear
combinatory algebra and its induced PCA. The later interaction-net bridge
must identify paths through a hidden net interface with `Path` and show
that wire composition induces `trace`; Lafont's combinator execution
comparison additionally needs F7. Tree sum/product retractions alone do
not supply the missing GoI data.
-/
import TreeCalculus.PinjSliding
import TreeCalculus.PinjVanishing
import TreeCalculus.PinjSuperposing
