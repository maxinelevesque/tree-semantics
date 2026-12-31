/-
# Computed counts on common linear and repeated-application programs

For leaf applied to leaf, **`linear_counts`** proves eager 1, need 4, memo 0,
and heap evaluation 70 charged steps, 26 allocated unary words, one new
constructor cell, and zero dispatches. **`nets_beat_heap_fixed_overhead`** states
both net counts and both strict inequalities against that actual heap step count.
This is one fixed program and reflects the heap machine's constant overhead; no
growing nets-over-heap family is proved.

For S memoEx memoEx applied to leaf, **`repeated_counts`** proves eager 14,
need 19, memo 2, and heap 799 charged steps, 155 allocated words, one new
constructor cell, and two dispatches. The net executes both identical triage
applications; the memo answers the second from its full-key table.
**`memo_beats_need`** carries both computed counts and their strict inequality.

Not proved here. Heap observations exclude input conversion and output
serialization, and the inequalities compare specified abstract counters,
not elapsed implementations. The memo count omits constructor applications
and table operations, so no net-versus-memo runtime conclusion follows from
it. The repeated example is not a general need theorem for memoTower.
-/
import TreeCalculus.IxShareRepeatNeed
import TreeCalculus.IxShareFamilies
import TreeCalculus.IxShareHeapExamples

namespace TreeCalculus.Ix.Share

/-- The empty memo pays no charged dispatch for building a stem. -/
theorem linear_memo : Tree.EvalMS .app [] .leaf .leaf (.stem .leaf) 0
    [(.leaf, .leaf, .stem .leaf)] :=
  .leaf (fun _ h => by cases h)

/-- All four measures are inhabited on the very same one-application program. -/
theorem linear_counts :
    TC.Cost.EvalNet .leaf .leaf (.stem .leaf) 1 ∧
    NeedCount (Lazy.Spine.tower 1).syntax (.stem .leaf) 4 ∧
    Tree.EvalMS .app [] .leaf .leaf (.stem .leaf) 0 [(.leaf, .leaf, .stem .leaf)] ∧
    heapObservation 1 .leaf .leaf = some ⟨some (.stem .leaf), 0, 70, 26, 1⟩ :=
  ⟨.leaf _, linear_eager_need.2.1, linear_memo, linear_heap⟩

/-- Both net implementations use fewer counted interactions than this heap's
charged evaluation steps on the common fully linear application. A single fixed
program: the gap is the heap machine's constant overhead, not a growing family. -/
theorem nets_beat_heap_fixed_overhead :
    TC.Cost.EvalNet .leaf .leaf (.stem .leaf) 1 ∧
    NeedCount (Lazy.Spine.tower 1).syntax (.stem .leaf) 4 ∧
    heapObservation 1 .leaf .leaf = some ⟨some (.stem .leaf), 0, 70, 26, 1⟩ ∧
    1 < 70 ∧ 4 < 70 :=
  ⟨.leaf _, linear_eager_need.2.1, linear_heap, by decide, by decide⟩

namespace Repeated

/-- Both equal triage branches are evaluated by strict application. -/
theorem eager_count : TC.Cost.EvalNet function .leaf (.stem .leaf) 14 := by
  exact TC.Cost.EvalNet.s (.tleaf .leaf .leaf .leaf)
    (.tleaf .leaf .leaf .leaf) (.leaf .leaf)

/-- The memo's second equal application is a mandatory cache hit. -/
theorem memo_count : Tree.EvalMS .app [] function .leaf (.stem .leaf) 2
    [(function, .leaf, .stem .leaf), (.leaf, .leaf, .stem .leaf),
      (Tree.memoEx, .leaf, .leaf)] := Tree.memo_strict.1

/-- The two equal branch programs reach distinct real triage interactions. -/
theorem both_branches_dispatch :
    r7 = Lazy.Need.dispatchTranslation.rule
      (Lazy.eagerEmbedding.toMorphism.rule TC.ruleSelL) ∧
    r15 = Lazy.Need.dispatchTranslation.rule
      (Lazy.eagerEmbedding.toMorphism.rule TC.ruleSelL) ∧
    labels[7]? ≠ labels[15]? := by decide

end Repeated

/-- A common program with exact costs in eager nets, need nets, memo, and heap. -/
theorem repeated_counts :
    TC.Cost.EvalNet Repeated.function .leaf (.stem .leaf) 14 ∧
    NeedCount Repeated.source (.stem .leaf) 19 ∧
    (∃ M, Tree.EvalMS .app [] Repeated.function .leaf (.stem .leaf) 2 M) ∧
    heapObservation 3 Repeated.function .leaf =
      some ⟨some (.stem .leaf), 2, 799, 155, 1⟩ :=
  ⟨Repeated.eager_count, Repeated.need_count, ⟨_, Repeated.memo_count⟩, Repeated.heap_count⟩

/-- Sharing an argument occurrence does not memoize repeated application keys. -/
theorem memo_beats_need :
    NeedCount Repeated.source (.stem .leaf) 19 ∧
    (∃ M, Tree.EvalMS .app [] Repeated.function .leaf (.stem .leaf) 2 M) ∧ 2 < 19 :=
  ⟨Repeated.need_count, ⟨_, Repeated.memo_count⟩, by decide⟩

end TreeCalculus.Ix.Share
