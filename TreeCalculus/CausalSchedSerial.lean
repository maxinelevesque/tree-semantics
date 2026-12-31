/-
# Existence of processor schedules on finite causal orders

**`serialPlan`** gives a plan on every positive processor count. It numbers
events by `depth * work + index`, using the event list only to break ties.
The numbering is injective and strictly respects causality; consequently
no round has more than one event. Empty rounds are permitted in this
initial witness, which is used by the greedy-existence argument.

Not proved here. This serial witness is not claimed to be efficient or
greedy. Greedy existence is proved in `CausalSchedExist`; no graph or net
translation is constructed.
-/
import TreeCalculus.CausalSched

namespace TreeCalculus.Causal.Sched

universe u

variable {E : Type u} {T : Time E} (F : FiniteOrder T)

/-- A position in the exhaustive event list. -/
noncomputable def eventIndex (e : E) : Nat := by
  classical
  exact F.events.idxOf e

theorem eventIndex_lt (e : E) : eventIndex F e < F.work := by
  classical
  exact List.idxOf_lt_length_of_mem (F.complete e)

theorem eventIndex_injective {d e : E} (h : eventIndex F d = eventIndex F e) : d = e := by
  classical
  have hd : F.events[eventIndex F d]? = some d :=
    List.getElem?_eq_some_iff.mpr ⟨eventIndex_lt F d,
      List.getElem_idxOf (x := d) (xs := F.events) (eventIndex_lt F d)⟩
  have he : F.events[eventIndex F e]? = some e :=
    List.getElem?_eq_some_iff.mpr ⟨eventIndex_lt F e,
      List.getElem_idxOf (x := e) (xs := F.events) (eventIndex_lt F e)⟩
  rw [h] at hd
  exact Option.some.inj (hd.symm.trans he)

/-- Depth first, with a unique list position as a tie-breaker. -/
noncomputable def serialStage (e : E) : Nat := depth F.past e * F.work + eventIndex F e

/-- Distinct depths have separated blocks of serial stage numbers. -/
theorem serialStage_of_depth_lt {d e : E} (h : depth F.past d < depth F.past e) :
    serialStage F d < serialStage F e := by
  have hi := eventIndex_lt F d
  have hm := Nat.mul_le_mul_right F.work (Nat.succ_le_of_lt h)
  simp only [Nat.succ_mul] at hm
  unfold serialStage
  omega

/-- Causality is strictly respected by the serial numbering. -/
theorem serialStage_strict {d e : E} (h : T.lt d e) : serialStage F d < serialStage F e :=
  serialStage_of_depth_lt F (depth_strict F.past h)

/-- Serial stage numbers never identify two different events. -/
theorem serialStage_injective {d e : E} (h : serialStage F d = serialStage F e) : d = e := by
  have he : depth F.past d = depth F.past e := by
    by_cases hd : depth F.past d < depth F.past e
    · have := serialStage_of_depth_lt F hd; omega
    · by_cases hd' : depth F.past e < depth F.past d
      · have := serialStage_of_depth_lt F hd'; omega
      · omega
  apply eventIndex_injective F
  unfold serialStage at h
  rw [he] at h
  omega

/-- A list with no event assigned to t has load zero at t. -/
theorem load_zero_of_absent (stage : E → Nat) (t : Nat) (es : List E)
    (h : ∀ e, e ∈ es → stage e ≠ t) : load stage t es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [load, ite_eq_right (h e (by simp)), Nat.zero_add]
    exact ih (fun d hd => h d (by simp [hd]))

/-- Injective assignments on a duplicate-free list use at most one slot per round. -/
theorem load_le_one (stage : E → Nat) (t : Nat) (es : List E) (hn : es.Nodup)
    (hi : ∀ d, d ∈ es → ∀ e, e ∈ es → stage d = stage e → d = e) :
    load stage t es ≤ 1 := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons e es ih =>
    have hnd := List.nodup_cons.mp hn
    by_cases he : stage e = t
    · have hz : load stage t es = 0 := load_zero_of_absent stage t es (by
        intro d hd hs
        have hed := hi e (by simp) d (by simp [hd]) (he.trans hs.symm)
        exact hnd.1 (hed.symm ▸ hd))
      simp [load, he, hz]
    · have hb := ih hnd.2 (fun d hd a ha => hi d (by simp [hd]) a (by simp [ha]))
      simpa [load, he] using hb

/-- A serial schedule exists on every positive number of processors. -/
noncomputable def serialPlan (p : Nat) (hp : 0 < p) : Plan F p where
  layering := ⟨serialStage F, serialStage_strict F⟩
  rounds := maxWeight (fun e => serialStage F e + 1) F.events
  fits e := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (weight_le_max (fun a => serialStage F a + 1) (F.complete e))
  capacity t _ := Nat.le_trans
    (load_le_one (serialStage F) t F.events F.nodup
      (fun _ _ _ _ h => serialStage_injective F h)) hp

end TreeCalculus.Causal.Sched
