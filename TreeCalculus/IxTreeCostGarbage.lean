/-
# Exact constructor-volume cleanup

**`clean_garbage_n`** removes discarded regions in exactly their summed
constructor volume. **`clean_then_eval_n`** adds this volume to an indexed
circuit plan, preserving exact support replacement and scalar loops.

Not proved here. No surrounding context activity is charged to these local
runs; their result need not be globally normal.
-/
import TreeCalculus.IxTreeCostLocal
import TreeCalculus.IxTreeGarbage

namespace TreeCalculus.Ix.TC.Cost

/-- Discarded value regions indexed by total constructor volume. -/
inductive GarbageN (N : Net treeSig) : List Name → Nat → Prop where
  | nil : GarbageN N [] 0
  | cons {e t es gs n} : N.agents e = some .E →
      RegionShape N (.principal e) t es → GarbageN N gs n →
      GarbageN N ((e :: es) ++ gs) (treeSize t + n)

/-- Forgetting the volume gives the existing garbage representation. -/
theorem GarbageN.shape {N : Net treeSig} {gs : List Name} {n : Nat}
    (h : GarbageN N gs n) : GarbageShape N gs := by
  induction h with
  | nil => exact .nil
  | cons he hr _ ih => exact .cons he hr ih

/-- Garbage volume is unchanged by disjoint local replacement. -/
theorem GarbageN.frame_change {N G : Net treeSig} {gs bs as : List Name} {n : Nat}
    (h : GarbageN N gs n) (hc : LocalChange N G bs as)
    (hn : ∀ c ∈ gs, c ∉ bs) : GarbageN G gs n := by
  induction h with
  | nil => exact .nil
  | @cons e t es gs n he hr hg ih =>
    have en : e ∉ bs := hn e (by simp)
    exact .cons (hc.preserve_agent he en)
      (hr.frame_change hc (fun c hm => hn c (by simp [hm])) (by
        intro c hm heq; exact en ((Option.some.inj heq) ▸ hm)))
      (ih (fun c hm => hn c (by simp [hm])))
/-- Cleanup by a bound on the finite garbage support. -/
theorem clean_garbage_bounded_n (fuel : Nat) {N : Net treeSig} {gs ks : List Name} {n : Nat}
    {q : Port} {m : Tm} (hg : GarbageN N gs n) (hc : CircuitShape N q m ks) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c)
    (hsize : gs.length ≤ fuel) :
    ∃ G, Steps eagerTable N n G ∧ Circuit G q m ks ∧ LocalChange N G (gs ++ ks) ks := by
  induction fuel generalizing N gs n with
  | zero =>
    have eg : gs = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
    subst gs
    cases hg
    exact ⟨N, .refl _, ⟨hc, by simpa using hn, by simpa using hq⟩,
      by simpa using LocalChange.refl N ks hc.present⟩
  | succ fuel ih =>
    cases hg with
    | nil =>
      exact ⟨N, .refl _, ⟨hc, by simpa using hn, by simpa using hq⟩,
        by simpa using LocalChange.refl N ks hc.present⟩
    | @cons e t es gs n he hr hg =>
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
        · exact newG.shape.present c hm
        · exact newC.present c hm
      have hlKeep := hl.keep kept
      have hlKeep' : LocalChange N C (((e :: es) ++ gs) ++ ks) (gs ++ ks) := by
        simpa only [List.nil_append, List.append_assoc] using hlKeep
      have sz : gs.length ≤ fuel := by
        simp only [List.length_append, List.length_cons] at hsize
        omega
      obtain ⟨G, hs', circ, hl'⟩ := ih newG newC (hs.wf eagerTable_wellFormed hw) nd.2.1
        (by intro c hm; exact hq c (by simp [hm])) sz
      exact ⟨G, hs.trans hs', circ, hlKeep'.trans hl' hw⟩

/-- Remove all discarded regions, leaving precisely the retained circuit. -/
theorem clean_garbage_n {N : Net treeSig} {gs ks : List Name} {n : Nat} {q : Port} {m : Tm}
    (hg : GarbageN N gs n) (hc : CircuitShape N q m ks) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c) :
    ∃ G, Steps eagerTable N n G ∧ Circuit G q m ks ∧ LocalChange N G (gs ++ ks) ks :=
  clean_garbage_bounded_n gs.length hg hc hw hn hq (Nat.le_refl _)

/-- Clean discarded regions and then run the retained finite application plan. -/
theorem clean_then_eval_n {N : Net treeSig} {gs ks : List Name} {n : Nat} {q : Port} {m : Tm} {v : Tree} {k : Nat}
    (hg : GarbageN N gs n) (hc : CircuitShape N q m ks) (he : EvalPlanN m v k) (hw : WF N)
    (hn : (gs ++ ks).Nodup) (hq : ∀ c ∈ gs ++ ks, q.owner ≠ some c) :
    ∃ G vs, Steps eagerTable N (n + k) G ∧ Region G q v vs ∧
      LocalChange N G (gs ++ ks) vs := by
  obtain ⟨C, hs, circ, hl⟩ := clean_garbage_n hg hc hw hn hq
  obtain ⟨G, vs, hs', hr, hl'⟩ := eval_circuit_local_n he C q ks
    (hs.wf eagerTable_wellFormed hw) circ
  exact ⟨G, vs, hs.trans hs', hr, hl.trans hl' hw⟩


end TreeCalculus.Ix.TC.Cost
