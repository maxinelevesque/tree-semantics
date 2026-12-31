/-
# Processor bounds for the causal events of a net run

`Plan` specializes bounded-capacity causal layering to a finishing net run.
**`plan_lower`** gives the span and work lower bounds, including the explicit
division bound `work / p ≤ rounds`. **`greedy_exists`**, **`greedy_graham`**,
and **`greedy_two_competitive`** instantiate the general finite-order results.
No enabling premise is needed for these order-theoretic scheduling results.

Not proved here. A plan is a layering, not an execution certificate.
`CausalRunExec` gives serialization and round-boundary enabling conditionally
on F3's open `EnabledAfterCauses`. No series-parallel comparison is made.
-/
import TreeCalculus.CausalRun

namespace TreeCalculus.Causal.Run

variable {S : Ix.Signature} {T : Ix.Table S} {N : Ix.Net S}
variable (c : Ix.Event.Finishing T N)
variable (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N)

/-- A causal event layering with at most p events per round. -/
abbrev Plan (p : Nat) := Sched.Plan (finiteOrder c ht hd hw) p

/-- Both universal processor lower bounds, stated in F3's costs. -/
theorem plan_lower {p : Nat} (s : Plan c ht hd hw p) :
    c.span ht hd hw ≤ s.rounds ∧ c.work ht hd hw ≤ p * s.rounds := s.lower

/-- The integer work-per-processor lower bound for positive capacity. -/
theorem plan_div_lower {p : Nat} (hp : 0 < p) (s : Plan c ht hd hw p) :
    c.work ht hd hw / p ≤ s.rounds := by
  have h := (plan_lower c ht hd hw s).2
  have hdiv := Nat.div_le_div_right h (c := p)
  simpa [Nat.mul_div_cancel_left _ hp] using hdiv

/-- Greedy causal plans exist on every positive processor count. -/
theorem greedy_exists (p : Nat) (hp : 0 < p) :
    ∃ s : Plan c ht hd hw p, Sched.Greedy s :=
  Sched.greedy_exists (finiteOrder c ht hd hw) p hp

/-- Graham's integer bound in intrinsic net work and span. -/
theorem greedy_graham {p : Nat} {s : Plan c ht hd hw p}
    (g : Sched.Greedy s) (hp : 0 < p) :
    p * s.rounds ≤ c.work ht hd hw + (p - 1) * c.span ht hd hw :=
  Sched.greedy_graham g hp

/-- Every greedy net-event plan is twice competitive with every competitor. -/
theorem greedy_two_competitive {p : Nat} {s : Plan c ht hd hw p}
    (g : Sched.Greedy s) (hp : 0 < p) (other : Plan c ht hd hw p) :
    s.rounds ≤ 2 * other.rounds := Sched.greedy_two_competitive g hp other

/-- Existence and Graham's bound together, without an execution assumption. -/
theorem exists_graham (p : Nat) (hp : 0 < p) :
    ∃ s : Plan c ht hd hw p, Sched.Greedy s ∧
      p * s.rounds ≤ c.work ht hd hw + (p - 1) * c.span ht hd hw :=
  Sched.exists_graham (finiteOrder c ht hd hw) p hp

/-- Events sharing a processor round are causally incomparable. -/
theorem same_round_incomparable {p : Nat} (s : Plan c ht hd hw p)
    {d e : Ix.Event.Events T N} (h : s.layering.stage d = s.layering.stage e) :
    ¬ Ix.Event.Causes T N d.val e.val ∧ ¬ Ix.Event.Causes T N e.val d.val :=
  s.layering.equal_round_incomparable h

end TreeCalculus.Causal.Run
