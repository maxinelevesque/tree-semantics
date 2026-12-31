/-
# Suspension is essential even on a concrete finite net run

`CPred.shift_not_mono_of_step` proves a computational obstruction on any
causal order with a minimal event and a strict causal edge: forcing thunks
is an entailment, but shifting it would force every thunk with one total
program, contradicting `Tree.GPred.no_total_force`.

**`rewire_shift_not_mono`** instantiates this obstruction on the actual
three-event rewiring computation. **`rewire_later_mono`** gives the suspended
replacement there. The causal edge is gamma rewiring followed by the old
epsilon event, as proved operationally in `IxEventExample`.

Not proved here. No new net termination or guarded execution theorem is
claimed. The example is an obstruction to uniform computation and its
suspended repair, not another formulation of well-founded induction.
-/
import TreeCalculus.CausalTriposNat
import TreeCalculus.CausalTriposConstant
import TreeCalculus.CausalRunExample

namespace TreeCalculus.Causal.Tripos

open Tree

universe u

namespace CPred
variable {E : Type u} {T : Time E}

/-- Knowing a tree's code, held constant over causal time. -/
def codePred : CPred T Tree := ⟨fun x _ a => a = x, fun _ h => h⟩

/-- Minimal events require totality; any later causal edge requires forcing.
These requirements are incompatible with the eager evaluator. -/
theorem shift_not_mono_of_step (m : E) (minimal : ∀ d, ¬ T.lt d m)
    {d e : E} (edge : T.lt d e) :
    CEnt (thunk (codePred : CPred T Tree)) codePred ∧
      ¬ CEnt (shift (thunk (codePred : CPred T Tree))) (shift codePred) := by
  refine ⟨thunk_ent _, ?_⟩
  rintro ⟨r, hr⟩
  apply Tree.GPred.no_total_force
  refine ⟨r, fun t => ?_, fun t w hw => ?_⟩
  · obtain ⟨b, hb, _⟩ := hr leaf m t (fun k hk => False.elim (minimal k hk))
    exact ⟨b, hb⟩
  · obtain ⟨b, hb, hp⟩ := hr w e t (fun _ _ => ⟨w, hw, rfl⟩)
    have heq : b = w := hp d edge
    exact heq ▸ hb

end CPred

/-- The intrinsic carrier of the concrete rewiring run. -/
abbrev RewireEvent := Ix.Event.Events Ix.combTable Ix.Event.rewireNet

/-- The initially enabled gamma event of the concrete finishing run. -/
def rewireFirst : RewireEvent :=
  ⟨Ix.Event.rewireA, ⟨_, _, Ix.Event.rewire_run, Ix.Event.rewire_final_normal, by simp⟩⟩

/-- The old epsilon event enabled by gamma rewiring. -/
def rewireLast : RewireEvent :=
  ⟨Ix.Event.rewireC, ⟨_, _, Ix.Event.rewire_run, Ix.Event.rewire_final_normal, by simp⟩⟩

/-- The causal time is the same carrier/order used by `Run.rewireOrder`. -/
abbrev rewireTime : Time RewireEvent := Ix.Event.rewireComputation.time

/-- No event precedes the initially enabled gamma event. -/
theorem rewireFirst_minimal (d : RewireEvent) : ¬ rewireTime.lt d rewireFirst := by
  intro h
  have he := ((Ix.Event.rewire_causal_order d.property rewireFirst.property).mp h).2
  have hne : Ix.Event.rewireA ≠ Ix.Event.rewireC := by decide
  exact hne he

/-- The example uses an operationally proved strict causal edge. -/
theorem rewireFirst_lt_last : rewireTime.lt rewireFirst rewireLast := Ix.Event.rewire_cause

/-- Plain shift fails on this finite run, despite its well-founded event order. -/
theorem rewire_shift_not_mono :
    CEnt (CPred.thunk (CPred.codePred : CPred rewireTime Tree)) CPred.codePred ∧
      ¬ CEnt (CPred.shift (CPred.thunk (CPred.codePred : CPred rewireTime Tree)))
        (CPred.shift CPred.codePred) :=
  CPred.shift_not_mono_of_step rewireFirst rewireFirst_minimal rewireFirst_lt_last

/-- Suspended later does transport the very same forcing entailment uniformly. -/
theorem rewire_later_mono :
    CEnt (CPred.later (CPred.thunk (CPred.codePred : CPred rewireTime Tree)))
      (CPred.later CPred.codePred) :=
  CPred.later_mono (CPred.thunk_ent _)

end TreeCalculus.Causal.Tripos
