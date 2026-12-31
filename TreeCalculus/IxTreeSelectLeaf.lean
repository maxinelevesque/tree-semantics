/-
# Leaf selection with complete cleanup

**`selection_leaf_local`** performs the selector interaction, removes
both discarded value regions, and evaluates the retained circuit. It includes
exact support replacement, context framing, freshness, and unchanged loops.

Not proved here. Recursive application correctness is supplied explicitly
where needed; the complete induction on tree evaluation is assembled separately.
-/
import TreeCalculus.IxTreeSelect
import TreeCalculus.IxTreeGarbage
import TreeCalculus.IxTreeReturn

namespace TreeCalculus.Ix.TC

/-- Context-general simulation of the leaf selection clause. -/
theorem selection_leaf_local (w x y : Tree) :
    SelectionAt w x y .leaf w := by
  intro N a ws xs ys zs q h
  cases h.argument.shape with
  | @leaf p b hop hb =>
    have hw := h.wf
    have hen : Enabled N ruleSelL a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleSelL (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr h.kind hb hop
    have permOld : (a :: (((ws ++ xs) ++ ys) ++ [b])).Perm
        ([a, b] ++ ((ws ++ xs) ++ ys)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    have nd : a ≠ b ∧ a ∉ ((ws ++ xs) ++ ys) ∧ b ∉ ((ws ++ xs) ++ ys) ∧ ((ws ++ xs) ++ ys).Nodup := by
      simpa only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
        not_or, and_assoc] using permOld.nodup_iff.mp h.distinct
    have apart : ∀ c ∈ ((ws ++ xs) ++ ys), c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have oldW : RegionShape N (ruleSelL.oldAux a b 0) w ws := by
      simpa [Rule.oldAux, ruleSelL, treeSig] using h.first.shape
    have oldX : RegionShape N (ruleSelL.oldAux a b 1) x xs := by
      simpa [Rule.oldAux, ruleSelL, treeSig] using h.second.shape
    have oldY : RegionShape N (ruleSelL.oldAux a b 2) y ys := by
      simpa [Rule.oldAux, ruleSelL, treeSig] using h.third.shape
    have oldQ : N.wire (ruleSelL.oldAux a b 3) = some q := by
      simpa [Rule.oldAux, ruleSelL, treeSig] using hw.wiring.reverse h.result
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
    have newW : RegionShape (fire N ruleSelL a b) q w ws := by
      apply oldW.frame_retarget hw hwr hpa (fun c hm => apart c (by simp [hm]))
      intro c hc
      exact fire_boundary_to_boundary hw hwr hen (i := 3) (j := 0)
        (by decide) (by decide) oldQ hc (by decide) qAway (by
          simpa [Port.owner, not_or] using apart c (by simp [oldW.root_mem hc]))
    have newX := oldX.reconnect_frame (k := 0) (j := 0) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newY := oldY.reconnect_frame (k := 1) (j := 0) hw hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have loops : (fire N ruleSelL a b).loops = N.loops := by
      apply fire_no_loops_external hw hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases ei with rfl | rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldW.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldX.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · exact ⟨q, oldQ, qAway⟩
    have fresh (i : Nat) : Name.made a b i ∉ ((ws ++ xs) ++ ys) := by
      simp only [List.mem_append, not_or]
      exact ⟨⟨oldW.fresh_not_mem hw hpa i, oldX.fresh_not_mem hw hpa i⟩, oldY.fresh_not_mem hw hpa i⟩
    have head : LocalChange N (fire N ruleSelL a b) ([a, b] ++ ((ws ++ xs) ++ ys))
        ([Name.made a b 0, Name.made a b 1] ++ ((ws ++ xs) ++ ys)) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        simp only [List.mem_append] at hm
        rcases hm with ((hm | hm) | hm)
        · obtain ⟨k, hk, _⟩ := newW.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newX.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newY.producers c hm
          rw [hk]; rfl)
    have ndAfter : ([Name.made a b 0, Name.made a b 1] ++ ((ws ++ xs) ++ ys)).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨by simp, nd.2.2.2, ?_⟩
      intro c hc d hd he
      subst d
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact fresh 0 hd
      · exact fresh 1 hd
    have garbage : GarbageShape (fire N ruleSelL a b) ((Name.made a b 0 :: xs) ++ (Name.made a b 1 :: ys)) := by
      simpa only [List.append_nil] using
        (GarbageShape.cons (fire_agents_created N ruleSelL a b 0) newX
          (GarbageShape.cons (fire_agents_created N ruleSelL a b 1) newY .nil))
    have circuit : CircuitShape (fire N ruleSelL a b) q (.value w) ws :=
      .value newW
    have plan : EvalPlan (.value w) w := .value w
    have perm : (((Name.made a b 0 :: xs) ++ (Name.made a b 1 :: ys)) ++ ws).Perm ([Name.made a b 0, Name.made a b 1] ++ ((ws ++ xs) ++ ys)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    obtain ⟨n, G, vs', hs, hr, hc⟩ := clean_then_eval garbage circuit plan wfM
      (perm.nodup_iff.mpr ndAfter) (by
        intro c hm
        exact head.external_owner hw (by rw [h.result]; rfl)
          (fun c hc => h.external c (permOld.mem_iff.mpr hc)) c (perm.mem_iff.mp hm))
    have hc' : LocalChange (fire N ruleSelL a b) G ([Name.made a b 0, Name.made a b 1] ++ ((ws ++ xs) ++ ys)) vs' :=
      hc.congr (fun _ => perm.mem_iff) (fun _ => Iff.rfl)
    exact ⟨1 + n, G, vs', (Ars.Run.single (hen.step (by decide))).trans hs, hr,
      (head.trans hc' hw).congr (fun _ => permOld.mem_iff.symm) (fun _ => Iff.rfl)⟩

end TreeCalculus.Ix.TC
