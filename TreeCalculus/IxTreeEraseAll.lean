/-
# Erasing arbitrary constructor regions

**`erase_local`** proves `EraseSoundness`: an eraser facing any linear tree
region removes exactly that region and itself in one interaction per tree
node. The result preserves external agents, external wires, interface, and
scalar loop count. Contexts and canonical creation names are unrestricted.

Not proved here. Copying and application simulation require separate local
runs; this module establishes no termination result for arbitrary nets.
-/
import TreeCalculus.IxTreeCompose
import TreeCalculus.IxTreeErase

namespace TreeCalculus.Ix.TC

/-- Context-general erasure, with the exact constructor-volume count. -/
theorem erase_local : EraseSoundness := by
  intro N e t ns hw he hr hn
  induction t generalizing N e ns with
  | leaf => exact erase_leaf_local N e ns hw he hr
  | stem t ih =>
    cases hr.shape with
    | @stem q b t us hop hb hu =>
      have hen : Enabled N ruleES e b := ⟨he, hb, hop, .inl (by decide)⟩
      have hwr := eagerTable_wellFormed ruleES (by decide)
      have hpa := hen.active.left
      have nd : e ≠ b ∧ e ∉ us ∧ b ∉ us ∧ us.Nodup := by
        simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
      have apart : ∀ c ∈ us, c ≠ e ∧ c ≠ b := by
        intro c hc
        exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
      have old : RegionShape N (ruleES.oldAux e b 0) t us := by
        simpa [Rule.oldAux, ruleES, treeSig] using hu
      have newU := old.reconnect_frame (k := 0) (j := 0) hw hwr hen apart
        (by decide) (by decide)
      have newE : (fire N ruleES e b).agents (.made e b 0) = some .E :=
        fire_agents_created N ruleES e b 0
      have loops : (fire N ruleES e b).loops = N.loops := by
        apply fire_no_loops hw hwr hen rfl
        · intro i hi
          have ei : i = 0 := by change i < 1 at hi; omega
          subst i
          obtain ⟨c, hc, hm⟩ := old.root_exists
          exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c hm⟩
        · intro i hi
          have ei : i = 0 := by change i < 1 at hi; omega
          subst i
          exact ⟨0, 0, by decide⟩
      have hc := (fire_localChange hw hwr hen loops).keep (kept := us) (by
        intro c hm
        obtain ⟨k, hk, _⟩ := newU.producers c hm
        rw [hk]; rfl)
      have reg : Region (fire N ruleES e b) (.principal (.made e b 0)) t us :=
        ⟨newU, nd.2.2.2, by
          intro c hm heq
          exact hu.fresh_not_mem hw hpa 0 ((Option.some.inj heq) ▸ hm)⟩
      obtain ⟨G, hs, hg⟩ := ih (fire N ruleES e b) (.made e b 0) us
        (fire_wf hw hwr he hb hop) newE reg
        (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa 0, nd.2.2.2⟩)
      have hc' : LocalChange N (fire N ruleES e b) (e :: b :: us) (.made e b 0 :: us) := hc
      exact ⟨G, by simpa [treeSize] using Ars.Run.step (hen.step (by decide)) hs,
        hc'.trans hg hw⟩
  | fork t u iht ihu =>
    cases hr.shape with
    | @fork q b t u us vs hop hb hu hv =>
      have hen : Enabled N ruleEF e b := ⟨he, hb, hop, .inl (by decide)⟩
      have hwr := eagerTable_wellFormed ruleEF (by decide)
      have hpa := hen.active.left
      have nd : e ≠ b ∧ e ∉ us ++ vs ∧ b ∉ us ++ vs ∧ (us ++ vs).Nodup := by
        simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
      have apart : ∀ c ∈ us ++ vs, c ≠ e ∧ c ≠ b := by
        intro c hc
        exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
      have ndu := (List.nodup_append.mp nd.2.2.2).1
      have ndv := (List.nodup_append.mp nd.2.2.2).2.1
      have dis := (List.nodup_append.mp nd.2.2.2).2.2
      have oldU : RegionShape N (ruleEF.oldAux e b 0) t us := by
        simpa [Rule.oldAux, ruleEF, treeSig] using hu
      have oldV : RegionShape N (ruleEF.oldAux e b 1) u vs := by
        simpa [Rule.oldAux, ruleEF, treeSig] using hv
      have newU := oldU.reconnect_frame (k := 0) (j := 0) hw hwr hen
        (fun c hm => apart c (List.mem_append_left _ hm)) (by decide) (by decide)
      have newV := oldV.reconnect_frame (k := 1) (j := 0) hw hwr hen
        (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
      have newE₀ : (fire N ruleEF e b).agents (.made e b 0) = some .E :=
        fire_agents_created N ruleEF e b 0
      have newE₁ : (fire N ruleEF e b).agents (.made e b 1) = some .E :=
        fire_agents_created N ruleEF e b 1
      have loops : (fire N ruleEF e b).loops = N.loops := by
        apply fire_no_loops hw hwr hen rfl
        · intro i hi
          have ei : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
          rcases ei with rfl | rfl
          · obtain ⟨c, hc, hm⟩ := oldU.root_exists
            exact ⟨.principal c, hc, by
              simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
          · obtain ⟨c, hc, hm⟩ := oldV.root_exists
            exact ⟨.principal c, hc, by
              simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
        · intro i hi
          have ei : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
          rcases ei with rfl | rfl
          · exact ⟨0, 0, by decide⟩
          · exact ⟨1, 0, by decide⟩
      have wfM := fire_wf hw hwr he hb hop
      have regU : Region (fire N ruleEF e b) (.principal (.made e b 0)) t us :=
        ⟨newU, ndu, by
          intro c hm heq
          exact hu.fresh_not_mem hw hpa 0 ((Option.some.inj heq) ▸ hm)⟩
      have regV : Region (fire N ruleEF e b) (.principal (.made e b 1)) u vs :=
        ⟨newV, ndv, by
          intro c hm heq
          exact hv.fresh_not_mem hw hpa 1 ((Option.some.inj heq) ▸ hm)⟩
      obtain ⟨C, hsU, hcU⟩ := iht (fire N ruleEF e b) (.made e b 0) us wfM newE₀ regU
        (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa 0, ndu⟩)
      have awayV : ∀ c ∈ vs, c ∉ .made e b 0 :: us := by
        intro c hm
        simp only [List.mem_cons, not_or]
        exact ⟨fun heq => hv.fresh_not_mem hw hpa 0 (heq ▸ hm),
          fun hmu => dis c hmu c hm rfl⟩
      have awayE : .made e b 1 ∉ .made e b 0 :: us := by
        simp only [List.mem_cons, not_or]
        exact ⟨by simp, hu.fresh_not_mem hw hpa 1⟩
      have frameV := newV.frame_change hcU awayV (by
        intro c hm heq
        exact awayE ((Option.some.inj heq) ▸ hm))
      have eC := hcU.preserve_agent newE₁ awayE
      obtain ⟨G, hsV, hcV⟩ := ihu C (.made e b 1) vs
        (hsU.wf eagerTable_wellFormed wfM) eC ⟨frameV, regV.distinct, regV.external⟩
        (List.nodup_cons.mpr ⟨hv.fresh_not_mem hw hpa 1, ndv⟩)
      have hc₀ := (fire_localChange hw hwr hen loops).keep (kept := us ++ vs) (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newU.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newV.producers c hm
          rw [hk]; rfl)
      have hc₁ := hcU.keep (kept := .made e b 1 :: vs) (by
        intro c hm
        rcases List.mem_cons.mp hm with heq | hm
        · subst c; rw [eC]; rfl
        · obtain ⟨k, hk, _⟩ := frameV.producers c hm
          rw [hk]; rfl)
      have hc₁' : LocalChange (fire N ruleEF e b) C
          ([.made e b 0, .made e b 1] ++ (us ++ vs)) (.made e b 1 :: vs) := by
        apply hc₁.congr
        · intro c
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          simp only [or_assoc, or_left_comm, or_comm]
        · intro c; rfl
      have hc₀' : LocalChange N (fire N ruleEF e b) (e :: b :: (us ++ vs))
          ([.made e b 0, .made e b 1] ++ (us ++ vs)) := hc₀
      refine ⟨G, ?_, (hc₀'.trans hc₁' hw).trans hcV hw⟩
      simpa [treeSize] using Ars.Run.step (hen.step (by decide)) (hsU.trans hsV)

end TreeCalculus.Ix.TC
