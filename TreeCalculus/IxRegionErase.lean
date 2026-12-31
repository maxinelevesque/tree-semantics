/-
# Exact contextual erasure for generic constructor regions

**`erase_local`** removes an eraser and any linear constructor region in
exactly one interaction per constructor. The actual W1 run comes with an
exact local replacement, preserving surrounding cells, external wires,
the interface and scalar loops. The proof uses only the three standard
erasure rules in a table satisfying `ResourceShape`.

Not proved here. Erasing a pending computation is not covered: the input
must already be a constructor region. This theorem proves no strict
whole-program soundness or adequacy.
-/
import TreeCalculus.IxRegionRules

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} (R : Resources C)

/-- Exact contextual erasure, including support and scalar preservation. -/
def EraseSoundness (T : Table S) : Prop :=
  ∀ (N : Net S) (e : Name) (t : Tree) (ns : List Name),
    WF N → N.agents e = some R.erase → Region C N (.principal e) t ns →
    (e :: ns).Nodup →
    ∃ G, Steps T N (volume t) G ∧ LocalChange N G (e :: ns) []

/-- One eraser/leaf interaction removes precisely those two agents. -/
theorem erase_leaf_local {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T)
    (N : Net S) (e : Name) (ns : List Name) (hw : WF N)
    (he : N.agents e = some R.erase) (hr : Region C N (.principal e) .leaf ns) :
    ∃ G, Steps T N 1 G ∧ LocalChange N G (e :: ns) [] := by
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have hen : Enabled N (erasing R layout .leaf) e b := ⟨he, hkind, hwire, .inl R.erase_leaf⟩
    have hwr := hW _ (hT.erase_mem .leaf)
    have loops : (fire N (erasing R layout .leaf) e b).loops = N.loops := by
      simp [fire, erasing, Rule.joins, R.arity_erase, C.arity_leaf, Wire.compose]
    exact ⟨_, .step (hen.step (hT.erase_mem .leaf)) (.refl _),
      Lazy.fire_local_change hw hwr hen loops⟩

variable {R}

/-- Context-general erasure, with the exact constructor-volume count. -/
theorem erase_local {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T) : EraseSoundness R T := by
  intro N e t ns hw he hr hn
  induction t generalizing N e ns with
  | leaf => exact erase_leaf_local R hT hW N e ns hw he hr
  | stem t ih =>
    cases hr.shape with
    | @stem q b t us hop hb hu =>
      have hen : Enabled N (erasing R layout .stem) e b := ⟨he, hb, hop, .inl R.erase_stem⟩
      have hwr := hW _ (hT.erase_mem .stem)
      have hpa := hen.active.left
      have nd : e ≠ b ∧ e ∉ us ∧ b ∉ us ∧ us.Nodup := by
        simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
      have apart : ∀ c ∈ us, c ≠ e ∧ c ≠ b := by
        intro c hc
        exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
      have old : RegionShape C N ((erasing R layout .stem).oldAux e b 0) t us := by
        simpa [Rule.oldAux, erasing, R.arity_erase] using hu
      have newU := old.reconnect_frame (k := 0) (j := 0) hw hwr hen apart
        (by simp [erasing, R.arity_erase, C.arity_stem]) (by cases layout <;> simp [erasing, wireOf])
      have newE : (fire N (erasing R layout .stem) e b).agents (.made e b 0) = some R.erase :=
        fire_agents_created N (erasing R layout .stem) e b 0
      have loops : (fire N (erasing R layout .stem) e b).loops = N.loops := by
        apply Lazy.no_loops_external hw hwr hen rfl
        intro i hi
        have ei : i = 0 := by
          change i < S.arity R.erase + S.arity C.stem at hi
          rw [R.arity_erase, C.arity_stem] at hi
          omega
        subst i
        obtain ⟨c, hc, hm⟩ := old.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c hm⟩
      have hc := (Lazy.fire_local_change hw hwr hen loops).keep (kept := us) (by
        intro c hm
        obtain ⟨k, hk, _⟩ := newU.kinds c hm
        rw [hk]; rfl)
      have reg : Region C (fire N (erasing R layout .stem) e b) (.principal (.made e b 0)) t us :=
        ⟨newU, nd.2.2.2, by
          intro c hm heq
          exact hu.fresh_not_mem hw hpa 0 ((Option.some.inj heq) ▸ hm)⟩
      obtain ⟨G, hs, hg⟩ := ih (fire N (erasing R layout .stem) e b) (.made e b 0) us
        (fire_wf hw hwr he hb hop) newE reg
        (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa 0, nd.2.2.2⟩)
      have hc' : LocalChange N (fire N (erasing R layout .stem) e b) (e :: b :: us) (.made e b 0 :: us) := hc
      exact ⟨G, by simpa [volume, TC.treeSize] using Ars.Run.step (hen.step (hT.erase_mem _)) hs,
        hc'.trans hg hw⟩
  | fork t u iht ihu =>
    cases hr.shape with
    | @fork q b t u us vs hop hb hu hv =>
      have hen : Enabled N (erasing R layout .fork) e b := ⟨he, hb, hop, .inl R.erase_fork⟩
      have hwr := hW _ (hT.erase_mem .fork)
      have hpa := hen.active.left
      have nd : e ≠ b ∧ e ∉ us ++ vs ∧ b ∉ us ++ vs ∧ (us ++ vs).Nodup := by
        simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
      have apart : ∀ c ∈ us ++ vs, c ≠ e ∧ c ≠ b := by
        intro c hc
        exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
      have ndu := (List.nodup_append.mp nd.2.2.2).1
      have ndv := (List.nodup_append.mp nd.2.2.2).2.1
      have dis := (List.nodup_append.mp nd.2.2.2).2.2
      have oldU : RegionShape C N ((erasing R layout .fork).oldAux e b 0) t us := by
        simpa [Rule.oldAux, erasing, R.arity_erase] using hu
      have oldV : RegionShape C N ((erasing R layout .fork).oldAux e b 1) u vs := by
        simpa [Rule.oldAux, erasing, R.arity_erase] using hv
      have newU := oldU.reconnect_frame (k := 0) (j := 0) hw hwr hen
        (fun c hm => apart c (List.mem_append_left _ hm)) (by simp [erasing, R.arity_erase, C.arity_fork]) (by cases layout <;> simp [erasing, wireOf])
      have newV := oldV.reconnect_frame (k := 1) (j := 0) hw hwr hen
        (fun c hm => apart c (List.mem_append_right _ hm)) (by simp [erasing, R.arity_erase, C.arity_fork]) (by cases layout <;> simp [erasing, wireOf])
      have newE₀ : (fire N (erasing R layout .fork) e b).agents (.made e b 0) = some R.erase :=
        fire_agents_created N (erasing R layout .fork) e b 0
      have newE₁ : (fire N (erasing R layout .fork) e b).agents (.made e b 1) = some R.erase :=
        fire_agents_created N (erasing R layout .fork) e b 1
      have loops : (fire N (erasing R layout .fork) e b).loops = N.loops := by
        apply Lazy.no_loops_external hw hwr hen rfl
        intro i hi
        have ei : i = 0 ∨ i = 1 := by
          change i < S.arity R.erase + S.arity C.fork at hi
          rw [R.arity_erase, C.arity_fork] at hi
          omega
        rcases ei with rfl | rfl
        · obtain ⟨c, hc, hm⟩ := oldU.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
        · obtain ⟨c, hc, hm⟩ := oldV.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
      have wfM := fire_wf hw hwr he hb hop
      have regU : Region C (fire N (erasing R layout .fork) e b) (.principal (.made e b 0)) t us :=
        ⟨newU, ndu, by
          intro c hm heq
          exact hu.fresh_not_mem hw hpa 0 ((Option.some.inj heq) ▸ hm)⟩
      have regV : Region C (fire N (erasing R layout .fork) e b) (.principal (.made e b 1)) u vs :=
        ⟨newV, ndv, by
          intro c hm heq
          exact hv.fresh_not_mem hw hpa 1 ((Option.some.inj heq) ▸ hm)⟩
      obtain ⟨C, hsU, hcU⟩ := iht (fire N (erasing R layout .fork) e b) (.made e b 0) us wfM newE₀ regU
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
        (hsU.wf hW wfM) eC ⟨frameV, regV.distinct, regV.external⟩
        (List.nodup_cons.mpr ⟨hv.fresh_not_mem hw hpa 1, ndv⟩)
      have hc₀ := (Lazy.fire_local_change hw hwr hen loops).keep (kept := us ++ vs) (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newU.kinds c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newV.kinds c hm
          rw [hk]; rfl)
      have hc₁ := hcU.keep (kept := .made e b 1 :: vs) (by
        intro c hm
        rcases List.mem_cons.mp hm with heq | hm
        · subst c; rw [eC]; rfl
        · obtain ⟨k, hk, _⟩ := frameV.kinds c hm
          rw [hk]; rfl)
      have hc₁' : LocalChange (fire N (erasing R layout .fork) e b) C
          ([.made e b 0, .made e b 1] ++ (us ++ vs)) (.made e b 1 :: vs) := by
        apply hc₁.congr
        · intro c
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
          simp only [or_assoc, or_left_comm, or_comm]
        · intro c; rfl
      have hc₀' : LocalChange N (fire N (erasing R layout .fork) e b) (e :: b :: (us ++ vs))
          ([.made e b 0, .made e b 1] ++ (us ++ vs)) := hc₀
      refine ⟨G, ?_, (hc₀'.trans hc₁' hw).trans hcV hw⟩
      simpa [volume, TC.treeSize] using Ars.Run.step (hen.step (hT.erase_mem _)) (hsU.trans hsV)

end TreeCalculus.Ix.Region
