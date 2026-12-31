/-
# Executable processor bounds for eager tree copying

**`copy_plan_lower`** says that a positive-p-processor plan needs at least
`max (treeDepth t + 1) ((Tree.size t + p - 1) / p)` rounds, using the ceiling
rather than the floor of work divided by capacity. **`copy_greedy_runs`**
provides an actual greedy plan and a finishing serialization meeting Graham's
bound `p * rounds ≤ size t + (p - 1) * (treeDepth t + 1)`.

The schedules are F9's bounded-capacity causal plans on F3's intrinsic event
carrier. F9's unconditional execution theorem realizes their serializations
as actual eager-table runs; no additional enabling assumption is supplied.

Not proved here. A round's events are executed by sequential serialization;
processor-local overhead, communication, spatial routing and hardware timing
are not modelled. No algorithmic implementation of list scheduling is given.
-/
import TreeCalculus.IxEventCopySpan
import TreeCalculus.CausalRunSched
import TreeCalculus.CausalRunExecFull

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- F9's processor plans, specialized to the concrete closed copy input. -/
abbrev CopyPlan (t : Tree) (c : Finishing eagerTable (copyNet t)) (p : Nat) :=
  Causal.Run.Plan c eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) p

/-- The exact span and ceiling-work lower bounds for every processor plan. -/
theorem copy_plan_lower (t : Tree) (c : Finishing eagerTable (copyNet t))
    {p : Nat} (hp : 0 < p) (s : CopyPlan t c p) :
    max (treeDepth t + 1) ((t.size + p - 1) / p) ≤ s.rounds := by
  have bounds := Causal.Run.plan_lower c eagerTable_wellFormed
    eagerTable_deterministic (copyNet_wf t) s
  rw [copy_span, copy_work] at bounds
  apply Nat.max_le.mpr
  refine ⟨bounds.1, ?_⟩
  rw [Nat.div_le_iff_le_mul hp]
  have hh : t.size ≤ s.rounds * p := by simpa only [Nat.mul_comm] using bounds.2
  omega

/-- Every copy plan's chosen serialization executes to the same normal form. -/
theorem copy_plan_runs (t : Tree) (c : Finishing eagerTable (copyNet t))
    {p : Nat} (s : CopyPlan t c p) :
    Run eagerTable (copyNet t)
      (Causal.Run.serialization c eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) s)
      c.target :=
  Causal.Run.run_serialization c eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) s

/-- A positive processor count admits an executable greedy copy schedule with
Graham's bound, expressed entirely in the input tree's size and depth. -/
theorem copy_greedy_runs (t : Tree) (c : Finishing eagerTable (copyNet t))
    (p : Nat) (hp : 0 < p) :
    ∃ s : CopyPlan t c p, Causal.Sched.Greedy s ∧
      p * s.rounds ≤ t.size + (p - 1) * (treeDepth t + 1) ∧
      Run eagerTable (copyNet t)
        (Causal.Run.serialization c eagerTable_wellFormed eagerTable_deterministic (copyNet_wf t) s)
        c.target := by
  obtain ⟨s, hg, hb, hr⟩ := Causal.Run.greedy_runs c eagerTable_wellFormed
    eagerTable_deterministic (copyNet_wf t) p hp
  exact ⟨s, hg, by simpa only [copy_work, copy_span] using hb, hr⟩

end TreeCalculus.Ix.Event.Copy
