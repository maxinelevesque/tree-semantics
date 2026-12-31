/-
# Stem selection with complete cleanup

**`selection_stem_local`** performs the selector interaction, removes
both discarded value regions, and evaluates the retained circuit. It includes
exact support replacement, context framing, freshness, and unchanged loops.

Not proved here. Recursive application correctness is supplied explicitly
where needed; the complete induction on tree evaluation is assembled separately.
-/
import TreeCalculus.IxTreeSelect
import TreeCalculus.IxTreeGarbage
import TreeCalculus.IxTreeReturn

namespace TreeCalculus.Ix.TC

/-- Context-general simulation of the stem selection clause. -/
theorem selection_stem_local {w x y u r : Tree} (happ : ApplyAt x u r) :
    SelectionAt w x y (.stem u) r := by
  intro N a ws xs ys zs q h
  cases h.argument.shape with
  | @stem p b u vs hop hb hu =>
    have hw := h.wf
    have hen : Enabled N ruleSelS a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleSelS (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr h.kind hb hop
    have permOld : (a :: (((ws ++ xs) ++ ys) ++ (b :: vs))).Perm
        ([a, b] ++ (((ws ++ xs) ++ ys) ++ vs)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    have nd : a ≠ b ∧ a ∉ (((ws ++ xs) ++ ys) ++ vs) ∧ b ∉ (((ws ++ xs) ++ ys) ++ vs) ∧ (((ws ++ xs) ++ ys) ++ vs).Nodup := by
      simpa only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        not_or, and_assoc] using permOld.nodup_iff.mp h.distinct
    have apart : ∀ c ∈ (((ws ++ xs) ++ ys) ++ vs), c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have oldW : RegionShape N (ruleSelS.oldAux a b 0) w ws := by
      simpa [Rule.oldAux, ruleSelS, treeSig] using h.first.shape
    have oldX : RegionShape N (ruleSelS.oldAux a b 1) x xs := by
      simpa [Rule.oldAux, ruleSelS, treeSig] using h.second.shape
    have oldY : RegionShape N (ruleSelS.oldAux a b 2) y ys := by
      simpa [Rule.oldAux, ruleSelS, treeSig] using h.third.shape
    have oldU : RegionShape N (ruleSelS.oldAux a b 4) u vs := by
      simpa [Rule.oldAux, ruleSelS, treeSig] using hu
    have oldQ : N.wire (ruleSelS.oldAux a b 3) = some q := by
      simpa [Rule.oldAux, ruleSelS, treeSig] using hw.wiring.reverse h.result
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
    have newW := oldW.reconnect_frame (k := 1) (j := 0) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newX := oldX.reconnect_frame (k := 0) (j := 0) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newY := oldY.reconnect_frame (k := 2) (j := 0) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newU := oldU.reconnect_frame (k := 0) (j := 1) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have result : (fire N ruleSelS a b).wire q = some (.auxiliary (Name.made a b 0) 1) :=
      fire_boundary_to_cell hw hwr hen (i := 3) (k := 0) (j := 2)
        (by decide) oldQ (by decide) qAway
    have loops : (fire N ruleSelS a b).loops = N.loops := by
      apply fire_no_loops_external hw hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases ei with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldW.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldX.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · exact ⟨q, oldQ, qAway⟩
      · obtain ⟨c, hc, hm⟩ := oldU.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
    have fresh (i : Nat) : Name.made a b i ∉ (((ws ++ xs) ++ ys) ++ vs) := by
      simp only [List.mem_append, not_or]
      exact ⟨⟨⟨oldW.fresh_not_mem hw hpa i, oldX.fresh_not_mem hw hpa i⟩, oldY.fresh_not_mem hw hpa i⟩, oldU.fresh_not_mem hw hpa i⟩
    have head : LocalChange N (fire N ruleSelS a b) ([a, b] ++ (((ws ++ xs) ++ ys) ++ vs))
        ([Name.made a b 0, Name.made a b 1, Name.made a b 2] ++ (((ws ++ xs) ++ ys) ++ vs)) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        simp only [List.mem_append] at hm
        rcases hm with (((hm | hm) | hm) | hm)
        · obtain ⟨k, hk, _⟩ := newW.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newX.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newY.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newU.producers c hm
          rw [hk]; rfl)
    have ndAfter : ([Name.made a b 0, Name.made a b 1, Name.made a b 2] ++ (((ws ++ xs) ++ ys) ++ vs)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨by simp, nd.2.2.2, ?_⟩
      intro c hc d hd he
      subst d
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact fresh 0 hd
      · exact fresh 1 hd
      · exact fresh 2 hd
    have garbage : GarbageShape (fire N ruleSelS a b) ((Name.made a b 1 :: ws) ++ (Name.made a b 2 :: ys)) := by
      simpa only [List.append_nil] using
        (GarbageShape.cons (fire_agents_created N ruleSelS a b 1) newW
          (GarbageShape.cons (fire_agents_created N ruleSelS a b 2) newY .nil))
    have circuit : CircuitShape (fire N ruleSelS a b) q (.app (.value x) (.value u)) (Name.made a b 0 :: (xs ++ vs)) :=
      .app result (fire_agents_created N ruleSelS a b 0) (.value newX) (.value newU)
    have plan : EvalPlan (.app (.value x) (.value u)) r := .app (.value x) (.value u) happ
    have perm : (((Name.made a b 1 :: ws) ++ (Name.made a b 2 :: ys)) ++ (Name.made a b 0 :: (xs ++ vs))).Perm ([Name.made a b 0, Name.made a b 1, Name.made a b 2] ++ (((ws ++ xs) ++ ys) ++ vs)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    obtain ⟨n, G, vs', hs, hr, hc⟩ := clean_then_eval garbage circuit plan wfM
      (perm.nodup_iff.mpr ndAfter) (by
        intro c hm
        exact head.external_owner hw (by rw [h.result]; rfl)
          (fun c hc => h.external c (permOld.mem_iff.mpr hc)) c (perm.mem_iff.mp hm))
    have hc' : LocalChange (fire N ruleSelS a b) G ([Name.made a b 0, Name.made a b 1, Name.made a b 2] ++ (((ws ++ xs) ++ ys) ++ vs)) vs' :=
      hc.congr (fun _ => perm.mem_iff) (fun _ => Iff.rfl)
    exact ⟨1 + n, G, vs', (Ars.Run.single (hen.step (by decide))).trans hs, hr,
      (head.trans hc' hw).congr (fun _ => permOld.mem_iff.symm) (fun _ => Iff.rfl)⟩

end TreeCalculus.Ix.TC
