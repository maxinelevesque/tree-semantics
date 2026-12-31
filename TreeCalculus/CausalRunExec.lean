/-
# Conditional execution of net-event processor plans

**`serialization`** sorts the actual event labels by a plan's assigned round.
It is a permutation of the finishing list and a causal linear extension.
**`execute_serialization`** turns it into a finishing labelled net run,
conditionally on F3's open `EnabledAfterCauses`, using
`realization_of_enabledAfterCauses`. **`execute_ordered`** allows any
tie-breaking within rounds. **`enabled_at_round`** proves that every
unexecuted event of a round is enabled once all earlier rounds have run,
under exactly the same enabling hypothesis.

**`executable_greedy_exists`** combines conditional execution and Graham's
bound. The unconditional plan existence and bounds remain in `CausalRunSched`.

Not proved here. `EnabledAfterCauses` is not established or imported as a
theorem. Execution means a sequential serialization respecting the rounds,
with round-boundary enabling; no simultaneous graph-rewrite relation or
runtime implementation is defined. No unconditional parallel-execution or
maximal-parallel characterization is claimed.
-/
import TreeCalculus.CausalRunSched

namespace TreeCalculus.Causal.Run

variable {S : Ix.Signature} {T : Ix.Table S} {N : Ix.Net S}
variable (c : Ix.Event.Finishing T N)
variable (ht : Ix.WellFormed T) (hd : Ix.Deterministic T) (hw : Ix.WF N)
variable {p : Nat}

/-- Extend a plan to absent labels only to sort lists; absent labels get zero. -/
noncomputable def labelStage (s : Plan c ht hd hw p) (e : Ix.Event.Label) : Nat := by
  classical
  exact if h : Ix.Event.Occurs T N e then s.layering.stage ⟨e, h⟩ else 0

/-- On the intrinsic carrier, the extension is the original assigned round. -/
theorem labelStage_event (s : Plan c ht hd hw p) (e : Ix.Event.Events T N) :
    labelStage c ht hd hw s e.val = s.layering.stage e := by
  classical
  simp [labelStage, e.property]

/-- A nondecreasing stage list places strictly earlier stages at earlier indices. -/
theorem stage_lt_idxOf {es : List Ix.Event.Label} (stage : Ix.Event.Label → Nat)
    (hs : es.Pairwise (fun a b => stage a ≤ stage b))
    {a b : Ix.Event.Label} (ha : a ∈ es) (hb : b ∈ es) (hab : stage a < stage b) :
    es.idxOf a < es.idxOf b := by
  have hai := List.idxOf_lt_length_of_mem ha
  have hbi := List.idxOf_lt_length_of_mem hb
  by_cases hlt : es.idxOf a < es.idxOf b
  · exact hlt
  · by_cases he : es.idxOf a = es.idxOf b
    · have heq : a = b := by
        calc
          a = es[es.idxOf a] := (List.getElem_idxOf hai).symm
          _ = es[es.idxOf b] := by simp only [he]
          _ = b := List.getElem_idxOf hbi
      subst b
      omega
    · have hrev : es.idxOf b < es.idxOf a := by omega
      have hle := hs.rel_getElem_of_lt hbi hai hrev
      simp only [List.getElem_idxOf] at hle
      omega

/-- Any full permutation sorted by assigned round is a causal linear extension. -/
theorem ordered_linearExtension (s : Plan c ht hd hw p) (es : List Ix.Event.Label)
    (hp : es.Perm c.events)
    (hs : es.Pairwise (fun a b => labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b)) :
    Ix.Event.LinearExtension T N es := by
  refine ⟨hp.symm.nodup (c.run.nodup ht hw), ?_, ?_⟩
  · intro e
    exact hp.mem_iff.trans (Ix.Event.event_invariance ht hd hw c.run c.normal e).symm
  · intro a b ha hb hc
    have ham := hp.mem_iff.mpr ((Ix.Event.event_invariance ht hd hw c.run c.normal a).mp ha)
    have hbm := hp.mem_iff.mpr ((Ix.Event.event_invariance ht hd hw c.run c.normal b).mp hb)
    apply stage_lt_idxOf _ hs ham hbm
    have hstrict := s.layering.strict (d := ⟨a, ha⟩) (e := ⟨b, hb⟩) hc
    simpa only [labelStage_event c ht hd hw s ⟨a, ha⟩,
      labelStage_event c ht hd hw s ⟨b, hb⟩] using hstrict

/-- Canonical serialization: sort actual labels by round, retaining arbitrary ties. -/
noncomputable def serialization (s : Plan c ht hd hw p) : List Ix.Event.Label :=
  c.events.mergeSort (fun a b => decide (labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b))

/-- Serialization retains exactly the actual events, with no multiplicity changes. -/
theorem serialization_perm (s : Plan c ht hd hw p) :
    (serialization c ht hd hw s).Perm c.events := List.mergeSort_perm _ _

/-- Assigned rounds are nondecreasing throughout the serialization. -/
theorem serialization_ordered (s : Plan c ht hd hw p) :
    (serialization c ht hd hw s).Pairwise
      (fun a b => labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b) := by
  have hs := List.pairwise_mergeSort
    (le := fun a b => decide (labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b))
    (by intro a b d hab hbd; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    c.events
  unfold serialization
  exact hs.imp (fun h => of_decide_eq_true h)

/-- The sorted round serialization is unconditionally a causal linear extension. -/
theorem serialization_linearExtension (s : Plan c ht hd hw p) :
    Ix.Event.LinearExtension T N (serialization c ht hd hw s) :=
  ordered_linearExtension c ht hd hw s _ (serialization_perm c ht hd hw s)
    (serialization_ordered c ht hd hw s)

/-- Conditional execution works for every tie-breaking that respects round order. -/
theorem execute_ordered (henable : Ix.Event.EnabledAfterCauses T N)
    (s : Plan c ht hd hw p) (es : List Ix.Event.Label) (hp : es.Perm c.events)
    (hs : es.Pairwise (fun a b => labelStage c ht hd hw s a ≤ labelStage c ht hd hw s b)) :
    Ix.Event.Run T N es c.target :=
  Ix.Event.realization_of_enabledAfterCauses c ht hd hw henable es
    (ordered_linearExtension c ht hd hw s es hp hs)

/-- The plan's own serialization executes if all causes suffice for enabling. -/
theorem execute_serialization (henable : Ix.Event.EnabledAfterCauses T N)
    (s : Plan c ht hd hw p) :
    Ix.Event.Run T N (serialization c ht hd hw s) c.target :=
  Ix.Event.realization_of_enabledAfterCauses c ht hd hw henable _
    (serialization_linearExtension c ht hd hw s)

/-- At a round boundary, every remaining event in that round is enabled,
conditionally on the open enabling characterization. -/
theorem enabled_at_round (henable : Ix.Event.EnabledAfterCauses T N)
    (s : Plan c ht hd hw p) {pre : List Ix.Event.Label} {M : Ix.Net S}
    (hr : Ix.Event.Run T N pre M) (e : Ix.Event.Events T N) (he : e.val ∉ pre)
    (hearlier : ∀ d : Ix.Event.Events T N,
      s.layering.stage d < s.layering.stage e → d.val ∈ pre) :
    ∃ F, Ix.Event.LStep T M e.val F := by
  apply henable pre M hr e.val e.property he
  intro a ha hc
  exact hearlier ⟨a, ha⟩ (s.layering.strict hc)

/-- Conditional executable greedy plans retain the same integer Graham bound. -/
theorem executable_greedy_exists (henable : Ix.Event.EnabledAfterCauses T N)
    (p : Nat) (hp : 0 < p) :
    ∃ s : Plan c ht hd hw p, Sched.Greedy s ∧
      p * s.rounds ≤ c.work ht hd hw + (p - 1) * c.span ht hd hw ∧
      Ix.Event.Run T N (serialization c ht hd hw s) c.target := by
  obtain ⟨s, hg, hb⟩ := exists_graham c ht hd hw p hp
  exact ⟨s, hg, hb, execute_serialization c ht hd hw henable s⟩

end TreeCalculus.Causal.Run
