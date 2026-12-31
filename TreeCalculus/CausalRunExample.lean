/-
# Processor plans for the three-event rewiring computation

**`rewireOrder`** is the intrinsic finite causal order of F3's `rewireNet`
on W1's `combTable`. **`rewire_costs`** proves work three and span two.
**`rewireOnePlan`** uses three one-processor rounds, and
**`rewireTwoPlan`** uses two two-processor rounds: the independent gamma
and epsilon events share round zero, then the old epsilon pair fires.
`rewire_one_optimal` and `rewire_two_optimal` prove both horizons minimal.

Not proved here. No general unconditional round-execution theorem is used.
The concrete labelled runs witnessing the example's reductions are F3's
`rewire_run`, `rewire_swap_run`, and `rewire_ACB_run`. Generic conditional
serialization is in `CausalRunExec`; maximal-parallel semantics is not defined.
-/
import TreeCalculus.CausalRunSched
import TreeCalculus.IxEventExample

namespace TreeCalculus.Causal.Run

/-- The example order enumerates only the three intrinsically occurring events. -/
noncomputable def rewireOrder := finiteOrder Ix.Event.rewireComputation
  Ix.combTable_wellFormed Ix.combTable_deterministic Ix.Event.rewire_wf

/-- Finite-order costs agree with the example's independently proved F3 costs. -/
theorem rewire_costs : rewireOrder.work = 3 ∧ rewireOrder.span = 2 :=
  ⟨Ix.Event.rewire_intrinsic_work, Ix.Event.rewire_span⟩

/-- Sequential stages in the exhibited A, B, C finishing order. -/
def rewireOneStage (e : Ix.Event.Events Ix.combTable Ix.Event.rewireNet) : Nat :=
  if e.val = Ix.Event.rewireA then 0 else if e.val = Ix.Event.rewireB then 1 else 2

/-- A and B share the first round; C waits for the gamma rewiring. -/
def rewireTwoStage (e : Ix.Event.Events Ix.combTable Ix.Event.rewireNet) : Nat :=
  if e.val = Ix.Event.rewireC then 1 else 0

/-- An explicit one-processor plan of length three. -/
noncomputable def rewireOnePlan : Sched.Plan rewireOrder 1 where
  layering :=
    { stage := rewireOneStage
      strict := by
        intro d e h
        obtain ⟨hd, he⟩ := (Ix.Event.rewire_causal_order d.property e.property).mp h
        simp [rewireOneStage, hd, he, Ix.Event.rewireA, Ix.Event.rewireB, Ix.Event.rewireC] }
  rounds := 3
  fits e := by
    change rewireOneStage e < 3
    unfold rewireOneStage
    split <;> (try split) <;> decide
  capacity t _ := by
    change (if 0 = t then 1 else 0) +
      ((if 1 = t then 1 else 0) + ((if 2 = t then 1 else 0) + 0)) ≤ 1
    by_cases h0 : 0 = t <;> by_cases h1 : 1 = t <;> by_cases h2 : 2 = t <;>
      simp_all <;> omega

/-- An explicit two-processor plan of length two. -/
noncomputable def rewireTwoPlan : Sched.Plan rewireOrder 2 where
  layering :=
    { stage := rewireTwoStage
      strict := by
        intro d e h
        obtain ⟨hd, he⟩ := (Ix.Event.rewire_causal_order d.property e.property).mp h
        simp [rewireTwoStage, hd, he, Ix.Event.rewireA, Ix.Event.rewireC] }
  rounds := 2
  fits e := by
    change rewireTwoStage e < 2
    unfold rewireTwoStage
    split <;> decide
  capacity t _ := by
    change (if 0 = t then 1 else 0) +
      ((if 0 = t then 1 else 0) + ((if 1 = t then 1 else 0) + 0)) ≤ 2
    by_cases h0 : 0 = t <;> by_cases h1 : 1 = t <;> simp_all <;> omega

/-- No one-processor plan can improve the exhibited three rounds. -/
theorem rewire_one_optimal (other : Sched.Plan rewireOrder 1) :
    rewireOnePlan.rounds ≤ other.rounds := by
  change 3 ≤ other.rounds
  have h := other.lower.2
  rw [rewire_costs.1] at h
  simpa only [Nat.one_mul] using h

/-- No two-processor plan can improve the exhibited two rounds. -/
theorem rewire_two_optimal (other : Sched.Plan rewireOrder 2) :
    rewireTwoPlan.rounds ≤ other.rounds := by
  have h := other.lower.1
  rw [rewire_costs.2] at h
  exact h

end TreeCalculus.Causal.Run
