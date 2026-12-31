/-
# Exact local cost of K

**`apply_k_local_n`** charges two dispatches and exactly `treeSize z`
eraser interactions, with the complete local replacement certificate.

Not proved here. These local certificates do not make the surrounding context
normal or identify arbitrary context activity with the local evaluation.
-/
import TreeCalculus.IxTreeCostLocal
import TreeCalculus.IxTreeK

namespace TreeCalculus.Ix.TC.Cost

/-- K returns y and erases every node of z, in any well-formed context. -/
theorem triage_k_local_n (y z : Tree) : TriageAtN .leaf y z y (1 + treeSize z) := by
  intro N a us ys zs q h
  cases h.operator.shape with
  | @leaf p b hop hb =>
    have hw := h.wf
    have hen : Enabled N ruleTL a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleTL (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr h.kind hb hop
    have nd : a ≠ b ∧ a ∉ ys ++ zs ∧ b ∉ ys ++ zs ∧ (ys ++ zs).Nodup := by
      simpa only [List.singleton_append, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or, and_assoc]
        using h.distinct
    have apart : ∀ c ∈ ys ++ zs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have oldY : RegionShape N (ruleTL.oldAux a b 0) y ys := by
      simpa [Rule.oldAux, ruleTL, treeSig] using h.middle.shape
    have oldZ : RegionShape N (ruleTL.oldAux a b 1) z zs := by
      simpa [Rule.oldAux, ruleTL, treeSig] using h.argument.shape
    have oldQ : N.wire (ruleTL.oldAux a b 2) = some q := by
      simpa [Rule.oldAux, ruleTL, treeSig] using hw.wiring.reverse h.result
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
    have newY : RegionShape (fire N ruleTL a b) q y ys := by
      apply oldY.frame_retarget hw hwr hpa
        (fun c hm => apart c (List.mem_append_left _ hm))
      intro c hc
      exact fire_boundary_to_boundary hw hwr hen (i := 2) (j := 0)
        (by decide) (by decide) oldQ hc (by decide) qAway (by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ (oldY.root_mem hc)))
    have newZ := oldZ.reconnect_frame (k := 0) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
    have newE : (fire N ruleTL a b).agents (.made a b 0) = some .E :=
      fire_agents_created N ruleTL a b 0
    have loops : (fire N ruleTL a b).loops = N.loops := by
      apply fire_no_loops_external hw hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
      rcases ei with rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
      · obtain ⟨c, hc, hm⟩ := oldZ.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
      · exact ⟨q, oldQ, qAway⟩
    have hcHead : LocalChange N (fire N ruleTL a b) (a :: b :: (ys ++ zs))
        (.made a b 0 :: (ys ++ zs)) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newY.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newZ.producers c hm
          rw [hk]; rfl)
    obtain ⟨G, hs, hcErase⟩ := erase_local (fire N ruleTL a b) (.made a b 0) z zs wfM newE
      (newZ.at_consumer h.argument.distinct newE rfl rfl)
      (List.nodup_cons.mpr ⟨h.argument.shape.fresh_not_mem hw hpa 0, h.argument.distinct⟩)
    have yAway : ∀ c ∈ ys, c ∉ .made a b 0 :: zs := by
      intro c hm
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => h.middle.shape.fresh_not_mem hw hpa 0 (he ▸ hm),
        fun hz => (List.nodup_append.mp nd.2.2.2).2.2 c hm c hz rfl⟩
    have yFinal := newY.frame_change hcErase yAway (by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c
        exact owner_not_created hw hpa (by rw [h.result]; rfl) 0
      · exact h.external c (by simp [hm]))
    have hcKeep := hcErase.keep (kept := ys) (by
      intro c hm
      obtain ⟨k, hk, _⟩ := yFinal.producers c hm
      rw [hk]; rfl)
    have hcKeep' : LocalChange (fire N ruleTL a b) G (.made a b 0 :: (ys ++ zs)) ys := by
      apply hcKeep.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_comm, false_or]
    have total := hcHead.trans hcKeep' hw
    refine ⟨G, ys, (Ars.Run.single (hen.step (by decide))).trans hs,
      ⟨yFinal, h.middle.distinct, ?_⟩, ?_⟩
    · exact total.external_owner hw (by rw [h.result]; rfl) (by
        intro c hm; exact h.external c (by simpa using hm))
    · simpa only [List.singleton_append, List.cons_append, List.nil_append] using total

/-- Context-general simulation of the K evaluation clause. -/
theorem apply_k_local_n (y z : Tree) : ApplyAtN (.fork .leaf y) z y (1 + (1 + treeSize z)) :=
  apply_fork_of_triage_n (triage_k_local_n y z)


end TreeCalculus.Ix.TC.Cost
