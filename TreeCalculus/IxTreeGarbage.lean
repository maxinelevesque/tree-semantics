/-
# Removing discarded regions beside a retained circuit

`GarbageShape` is a finite list of erasers facing constructor regions.
**`clean_garbage`** removes all of them while preserving a disjoint circuit,
with exact support replacement and unchanged loops. **`clean_then_eval`**
then executes a supplied evaluation plan for that retained circuit.

Not proved here. Garbage is restricted to erasers on value regions, and
application correctness is supplied by `EvalPlan`, rather than assumed globally.
-/
import TreeCalculus.IxTreeCircuitEval
import TreeCalculus.IxTreeEraseAll

namespace TreeCalculus.Ix.TC

/-- A finite collection of independently erasable value regions. -/
inductive GarbageShape (N : Net treeSig) : List Name → Prop where
  | nil : GarbageShape N []
  | cons {e t es gs} : N.agents e = some .E →
      RegionShape N (.principal e) t es → GarbageShape N gs →
      GarbageShape N ((e :: es) ++ gs)

theorem GarbageShape.present {N : Net treeSig} {ns : List Name}
    (h : GarbageShape N ns) : ∀ c ∈ ns, (N.agents c).isSome := by
  induction h with
  | nil => intro c hc; cases hc
  | @cons e t es gs he hr hg ih =>
    intro c hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_cons.mp hm with heq | hm
      · subst c; rw [he]; rfl
      · obtain ⟨k, hk, _⟩ := hr.producers c hm
        rw [hk]; rfl
    · exact ih c hm

theorem GarbageShape.frame_change {N G : Net treeSig} {gs bs as : List Name}
    (h : GarbageShape N gs) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ gs, c ∉ bs) : GarbageShape G gs := by
  induction h with
  | nil => exact .nil
  | @cons e t es gs he hr hg ih =>
    have en : e ∉ bs := hn e (by simp)
    exact .cons (hc.preserve_agent he en)
      (hr.frame_change hc (fun c hm => hn c (by simp [hm])) (by
        intro c hm heq; exact en ((Option.some.inj heq) ▸ hm)))
      (ih (fun c hm => hn c (by simp [hm])))

/-- Cleanup by a bound on the finite garbage support. -/
theorem clean_garbage_bounded (fuel : Nat) {N : Net treeSig} {gs ks : List Name}
    {q : Port} {m : Tm} (hg : GarbageShape N gs) (hc : CircuitShape N q m ks) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c)
    (hsize : gs.length ≤ fuel) :
    ∃ n G, Steps eagerTable N n G ∧ Circuit G q m ks ∧ LocalChange N G (gs ++ ks) ks := by
  induction fuel generalizing N gs with
  | zero =>
    have eg : gs = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst gs
    exact ⟨0, N, .refl _, ⟨hc, by simpa using hn, by simpa using hq⟩,
      by simpa using LocalChange.refl N ks hc.present⟩
  | succ fuel ih =>
    cases hg with
    | nil =>
      exact ⟨0, N, .refl _, ⟨hc, by simpa using hn, by simpa using hq⟩,
        by simpa using LocalChange.refl N ks hc.present⟩
    | @cons e t es gs he hr hg =>
      have ndAll : ((e :: es) ++ (gs ++ ks)).Nodup := by
        simpa only [List.append_assoc] using hn
      have nd := List.nodup_append.mp ndAll
      have nde := List.nodup_cons.mp nd.1
      obtain ⟨C, hs, hl⟩ := erase_local N e t es hw he
        (hr.at_consumer nde.2 he rfl rfl) nd.1
      have away : ∀ c ∈ gs ++ ks, c ∉ e :: es := by
        intro c hm he'
        exact nd.2.2 c he' c hm rfl
      have newG := hg.frame_change hl (fun c hm => away c (List.mem_append_left _ hm))
      have newC := hc.frame_change hl (fun c hm => away c (List.mem_append_right _ hm)) (by
        intro c hm; exact hq c (List.mem_append_left _ (List.mem_append_left _ hm)))
      have kept : ∀ c ∈ gs ++ ks, (C.agents c).isSome := by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · exact newG.present c hm
        · exact newC.present c hm
      have hlKeep := hl.keep kept
      have hlKeep' : LocalChange N C (((e :: es) ++ gs) ++ ks) (gs ++ ks) := by
        simpa only [List.nil_append, List.append_assoc] using hlKeep
      have sz : gs.length ≤ fuel := by
        simp only [List.length_append, List.length_cons] at hsize
        omega
      obtain ⟨n, G, hs', circ, hl'⟩ := ih newG newC (hs.wf eagerTable_wellFormed hw) nd.2.1
        (by intro c hm; exact hq c (by simp [hm])) sz
      exact ⟨treeSize t + n, G, hs.trans hs', circ, hlKeep'.trans hl' hw⟩

/-- Remove all discarded regions, leaving precisely the retained circuit. -/
theorem clean_garbage {N : Net treeSig} {gs ks : List Name} {q : Port} {m : Tm}
    (hg : GarbageShape N gs) (hc : CircuitShape N q m ks) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c) :
    ∃ n G, Steps eagerTable N n G ∧ Circuit G q m ks ∧ LocalChange N G (gs ++ ks) ks :=
  clean_garbage_bounded gs.length hg hc hw hn hq (Nat.le_refl _)

/-- Clean discarded regions and then run the retained finite application plan. -/
theorem clean_then_eval {N : Net treeSig} {gs ks : List Name} {q : Port} {m : Tm} {v : Tree}
    (hg : GarbageShape N gs) (hc : CircuitShape N q m ks) (he : EvalPlan m v) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c) :
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (gs ++ ks) vs := by
  obtain ⟨n, C, hs, circ, hl⟩ := clean_garbage hg hc hw hn hq
  obtain ⟨k, G, vs, hs', hr, hl'⟩ := eval_circuit_local he C q ks
    (hs.wf eagerTable_wellFormed hw) circ
  exact ⟨n + k, G, vs, hs.trans hs', hr, hl.trans hl' hw⟩

end TreeCalculus.Ix.TC
