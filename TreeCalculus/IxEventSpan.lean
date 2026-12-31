/-
# Height and abstract schedules of intrinsic net events

**`Finishing.span`** is the height of the finite operational causal order.
**`Finishing.span_le_rounds`** and **`Finishing.depth_fits_span`** prove that
it is exactly the least number of rounds of a strictly causal schedule.
**`Finishing.span_independent`** proves independence of the reference finishing
run. **`Finishing.span_le_work`** bounds the height by the interaction count.
The empty computation has span zero; nonempty span is one plus maximum depth.

Not proved here. A causal schedule is an order-theoretic layering. Its rounds
are not yet proved executable as simultaneous net firings, because the enabling
characterization and linear-extension converse in `IxEventOrder` are open.
Processor bounds, greedy optimality, maximal-parallel rounds, and the F2 copy
example remain for later work.
-/
import TreeCalculus.IxEventOrder

namespace TreeCalculus.Ix.Event

variable {S : Signature} {T : Table S} {N : Net S}

/-- Height, in numbers of levels, of the intrinsic finite causal order. -/
noncomputable def Finishing.span (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : Nat :=
  Causal.span (c.finitePast ht hd hw) (c.enumerate ht hd hw)

/-- Canonical causal depth gives a schedule fitting in exactly span rounds. -/
theorem Finishing.depth_fits_span (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (e : Events T N) :
    Causal.depth (c.finitePast ht hd hw) e < c.span ht hd hw :=
  Causal.depth_fits_span _ _ (c.mem_enumerate ht hd hw) e

/-- Every strict causal schedule takes at least the height many rounds. -/
theorem Finishing.span_le_rounds (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (s : Causal.Schedule c.time) (rounds : Nat)
    (fits : ∀ e, s.stage e < rounds) : c.span ht hd hw ≤ rounds :=
  Causal.span_le_rounds _ _ s rounds (fun e _ => fits e)

/-- Span is characterized by existence of an abstract causal layering. -/
theorem Finishing.span_le_iff (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (rounds : Nat) :
    c.span ht hd hw ≤ rounds ↔
      ∃ s : Causal.Schedule c.time, ∀ e, s.stage e < rounds := by
  constructor
  · intro hr
    exact ⟨Causal.depth_schedule (c.finitePast ht hd hw),
      fun e => Nat.lt_of_lt_of_le (c.depth_fits_span ht hd hw e) hr⟩
  · rintro ⟨s, hs⟩
    exact c.span_le_rounds ht hd hw s rounds hs

/-- Finishing positions provide an executable sequential schedule of the order. -/
def Finishing.positionSchedule (c : Finishing T N) : Causal.Schedule c.time where
  stage e := c.events.idxOf e.val
  strict h := c.causes_rank h

/-- Causal height is at most the schedule-independent interaction count. -/
theorem Finishing.span_le_work (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : c.span ht hd hw ≤ TreeCalculus.Ix.Event.work c.events := by
  apply c.span_le_rounds ht hd hw c.positionSchedule (TreeCalculus.Ix.Event.work c.events)
  intro e
  exact List.idxOf_lt_length_of_mem
    ((event_invariance ht hd hw c.run c.normal e.val).mp e.property)

/-- The height bound expressed directly in intrinsic event cardinality. -/
theorem Finishing.span_le_intrinsic_work (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : c.span ht hd hw ≤ c.work ht hd hw := by
  rw [c.work_eq_length ht hd hw]
  exact c.span_le_work ht hd hw

/-- Height does not depend on the reference finishing run or its event order. -/
theorem Finishing.span_independent (c d : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) : c.span ht hd hw = d.span ht hd hw := by
  apply Nat.le_antisymm
  · exact c.span_le_rounds ht hd hw
      (Causal.depth_schedule (d.finitePast ht hd hw)) _ (d.depth_fits_span ht hd hw)
  · exact d.span_le_rounds ht hd hw
      (Causal.depth_schedule (c.finitePast ht hd hw)) _ (c.depth_fits_span ht hd hw)

/-- No events means no causal levels. -/
theorem Finishing.span_empty (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (he : c.events = []) :
    c.span ht hd hw = 0 := by
  have hh := c.span_le_work ht hd hw
  simp [TreeCalculus.Ix.Event.work, he] at hh
  exact hh

/-- Nonempty height is one plus the maximum event depth. -/
theorem Finishing.span_eq_succ_max (c : Finishing T N) (ht : WellFormed T)
    (hd : Deterministic T) (hw : WF N) (he : c.events ≠ []) :
    c.span ht hd hw =
      Causal.maxWeight (Causal.depth (c.finitePast ht hd hw)) (c.enumerate ht hd hw) + 1 := by
  apply Causal.span_eq_succ_max
  intro hempty
  have hl := c.enumerate_length ht hd hw
  rw [hempty] at hl
  exact he (List.length_eq_zero_iff.mp hl.symm)

end TreeCalculus.Ix.Event
