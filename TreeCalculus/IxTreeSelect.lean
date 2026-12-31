/-
# Dispatching nested triage to selection

**`SelectionInput`** records the three arms and argument around a selector.
**`triage_fork_dispatch`** performs T·F with disjoint retained regions and
exact support replacement. `SelectionAt` states a fixed selector continuation;
**`triage_fork_of_selection`** composes it with the dispatch.

Not proved here. This dispatch does not decide which arm is taken or erase
untaken arms; those are the selector continuation obligations.
-/
import TreeCalculus.IxTreeDispatch

namespace TreeCalculus.Ix.TC

/-- Selector inputs in auxiliary order w,x,y, with result auxiliary three. -/
structure SelectionInput (N : Net treeSig) (a : Name) (w x y z : Tree)
    (ws xs ys zs : List Name) (q : Port) : Prop where
  wf : WF N
  kind : N.agents a = some .Sel
  argument : Region N (.principal a) z zs
  first : Region N (.auxiliary a 0) w ws
  second : Region N (.auxiliary a 1) x xs
  third : Region N (.auxiliary a 2) y ys
  distinct : (a :: (((ws ++ xs) ++ ys) ++ zs)).Nodup
  result : N.wire q = some (.auxiliary a 3)
  external : ∀ c ∈ a :: (((ws ++ xs) ++ ys) ++ zs), q.owner ≠ some c

/-- Context-general selection, including complete erasure of untaken arms. -/
def SelectionAt (w x y z v : Tree) : Prop :=
  ∀ (N : Net treeSig) (a : Name) (ws xs ys zs : List Name) (q : Port),
    SelectionInput N a w x y z ws xs ys zs q →
    ∃ n G vs, Steps eagerTable N n G ∧ Region G q v vs ∧
      LocalChange N G (a :: (((ws ++ xs) ++ ys) ++ zs)) vs

/-- T·F retains the arms and moves the selector principal onto the argument. -/
theorem triage_fork_dispatch (N : Net treeSig) (a : Name) (w x y z : Tree)
    (us ys zs : List Name) (q : Port) (h : TriageInput N a (.fork w x) y z us ys zs q) :
    ∃ C c ws xs, Steps eagerTable N 1 C ∧ SelectionInput C c w x y z ws xs ys zs q ∧
      LocalChange N C (a :: ((us ++ ys) ++ zs)) (c :: (((ws ++ xs) ++ ys) ++ zs)) := by
  cases h.operator.shape with
  | @fork p b w x ws xs hop hb hw hx =>
    have wf := h.wf
    have hen : Enabled N ruleTF a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleTF (by decide)
    have hpa := hen.active.left
    have wfC := fire_wf wf hwr h.kind hb hop
    have nd : a ≠ b ∧ a ∉ ((ws ++ xs) ++ ys) ++ zs ∧ b ∉ ((ws ++ xs) ++ ys) ++ zs ∧
        (((ws ++ xs) ++ ys) ++ zs).Nodup := by
      simpa only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, and_assoc]
        using h.distinct
    have apart : ∀ c ∈ ((ws ++ xs) ++ ys) ++ zs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have oldW : RegionShape N (ruleTF.oldAux a b 3) w ws := by
      simpa [Rule.oldAux, ruleTF, treeSig] using hw
    have oldX : RegionShape N (ruleTF.oldAux a b 4) x xs := by
      simpa [Rule.oldAux, ruleTF, treeSig] using hx
    have oldY : RegionShape N (ruleTF.oldAux a b 0) y ys := by
      simpa [Rule.oldAux, ruleTF, treeSig] using h.middle.shape
    have oldZ : RegionShape N (ruleTF.oldAux a b 1) z zs := by
      simpa [Rule.oldAux, ruleTF, treeSig] using h.argument.shape
    have newW := oldW.reconnect_frame (k := 0) (j := 1) wf hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newX := oldX.reconnect_frame (k := 0) (j := 2) wf hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newY := oldY.reconnect_frame (k := 0) (j := 3) wf hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newZ := oldZ.reconnect_frame (k := 0) (j := 0) wf hwr hen
      (fun c hm => apart c (by simp [hm])) (by decide) (by decide)
    have newK : (fire N ruleTF a b).agents (.made a b 0) = some .Sel :=
      fire_agents_created N ruleTF a b 0
    have oldQ : N.wire (ruleTF.oldAux a b 2) = some q := by
      simpa [Rule.oldAux, ruleTF, treeSig] using wf.wiring.reverse h.result
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
    have loops : (fire N ruleTF a b).loops = N.loops := by
      apply fire_no_loops_external wf hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by change i < 5 at hi; omega
      rcases ei with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldZ.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · exact ⟨q, oldQ, qAway⟩
      · obtain ⟨c, hc, hm⟩ := oldW.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
      · obtain ⟨c, hc, hm⟩ := oldX.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c (by simp [hm])⟩
    have hc : LocalChange N (fire N ruleTF a b) (a :: b :: (((ws ++ xs) ++ ys) ++ zs))
        (.made a b 0 :: (((ws ++ xs) ++ ys) ++ zs)) :=
      (fire_localChange wf hwr hen loops).keep (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · rcases List.mem_append.mp hm with hm | hm
            · obtain ⟨k, hk, _⟩ := newW.producers c hm
              rw [hk]; rfl
            · obtain ⟨k, hk, _⟩ := newX.producers c hm
              rw [hk]; rfl
          · obtain ⟨k, hk, _⟩ := newY.producers c hm
            rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newZ.producers c hm
          rw [hk]; rfl)
    have fresh : .made a b 0 ∉ ((ws ++ xs) ++ ys) ++ zs := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hw.fresh_not_mem wf hpa 0 hm
          · exact hx.fresh_not_mem wf hpa 0 hm
        · exact h.middle.shape.fresh_not_mem wf hpa 0 hm
      · exact h.argument.shape.fresh_not_mem wf hpa 0 hm
    refine ⟨fire N ruleTF a b, .made a b 0, ws, xs,
      Ars.Run.single (hen.step (by decide)), ?_, ?_⟩
    · constructor
      · exact wfC
      · exact newK
      · exact newZ.at_consumer h.argument.distinct newK rfl rfl
      · exact newW.at_consumer
          (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd.2.2.2).1).1).1
          newK rfl rfl
      · exact newX.at_consumer
          (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd.2.2.2).1).1).2.1
          newK rfl rfl
      · exact newY.at_consumer h.middle.distinct newK rfl rfl
      · exact List.nodup_cons.mpr ⟨fresh, nd.2.2.2⟩
      · exact fire_boundary_to_cell wf hwr hen (i := 2) (k := 0) (j := 4)
          (by decide) oldQ (by decide) qAway
      · exact hc.external_owner wf (by rw [h.result]; rfl)
          (by intro c hm; exact h.external c (by simpa only [List.cons_append] using hm))
    · simpa only [List.cons_append] using hc

/-- A selection continuation supplies the corresponding nested triage case. -/
theorem triage_fork_of_selection {w x y z v : Tree} (hs : SelectionAt w x y z v) :
    TriageAt (.fork w x) y z v := by
  intro N a us ys zs q h
  obtain ⟨C, c, ws, xs, hrun, hi, hc⟩ := triage_fork_dispatch N a w x y z us ys zs q h
  obtain ⟨n, G, vs, hrun', hr, hc'⟩ := hs C c ws xs ys zs q hi
  exact ⟨1 + n, G, vs, hrun.trans hrun', hr, hc.trans hc' h.wf⟩

end TreeCalculus.Ix.TC
