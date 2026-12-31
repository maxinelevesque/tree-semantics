/-
# Recursive copying at a fork

**`copy_fork_of`** combines context-general copies of the two children into
a copy of their fork. The children reduce sequentially, while the other
child and the two result constructors are framed. All temporary duplicators
cancel from the final support certificate.

Not proved here. Application simulation is separate. This module provides
the fork induction step; the full copy theorem is assembled in `IxTreeCopyAll`.
-/
import TreeCalculus.IxTreeCopyStem

namespace TreeCalculus.Ix.TC

/-- A retained distinct support remains disjoint from a replacement's output. -/
theorem LocalChange.nodup_kept {N G : Net treeSig} {bs as ks : List Name}
    (h : LocalChange N G bs as) (ha : as.Nodup) (hk : ks.Nodup)
    (hp : ∀ c ∈ ks, (N.agents c).isSome)
    (hn : ∀ c ∈ ks, c ∉ bs) : (ks ++ as).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hk, ha, ?_⟩
  intro c hc d hd he
  subst d
  exact h.disjoint_after (hp c hc) (hn c hc) hd

/-- Fork copying dispatches once, then copies both children in sequence. -/
theorem copy_fork_of {t u : Tree} (iht : CopyAt t) (ihu : CopyAt u) :
    CopyAt (.fork t u) := by
  intro N d ns q₀ q₁ hw hd hr hn _ hq₀ hq₁ hout
  cases hr.shape with
  | @fork q b t u us vs hop hb hu hv =>
    have hen : Enabled N ruleDF d b := ⟨hd, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleDF (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr hd hb hop
    have nd : d ≠ b ∧ d ∉ us ++ vs ∧ b ∉ us ++ vs ∧ (us ++ vs).Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
    have apart : ∀ c ∈ us ++ vs, c ≠ d ∧ c ≠ b := by
      intro c hc
      exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
    have ndu := (List.nodup_append.mp nd.2.2.2).1
    have ndv := (List.nodup_append.mp nd.2.2.2).2.1
    have dis := (List.nodup_append.mp nd.2.2.2).2.2
    have fresh (i : Nat) : .made d b i ∉ us ++ vs := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hu.fresh_not_mem hw hpa i hm
      · exact hv.fresh_not_mem hw hpa i hm
    have rootK (i : Nat) (hi : i < 2) :
        (fire N ruleDF d b).agents (.made d b i) = some .F := by
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl <;> exact fire_agents_created N ruleDF d b _
    have rootAway (i : Nat) (hi : i < 2) :
        .made d b i ∉ [.made d b 2, .made d b 3] ++ (us ++ vs) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by intro he; have := Name.made.inj he; omega,
        by intro he; have := Name.made.inj he; omega⟩, by simpa only [List.mem_append, not_or] using fresh i⟩
    have oldU : RegionShape N (ruleDF.oldAux d b 2) t us := by
      simpa [Rule.oldAux, ruleDF, treeSig] using hu
    have oldV : RegionShape N (ruleDF.oldAux d b 3) u vs := by
      simpa [Rule.oldAux, ruleDF, treeSig] using hv
    have newU := oldU.reconnect_frame (k := 2) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ hm)) (by decide) (by decide)
    have newV := oldV.reconnect_frame (k := 3) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
    have dup₂ : (fire N ruleDF d b).agents (.made d b 2) = some .D :=
      fire_agents_created N ruleDF d b 2
    have dup₃ : (fire N ruleDF d b).agents (.made d b 3) = some .D :=
      fire_agents_created N ruleDF d b 3
    have links (i j : Nat) (hi : i < 2) (hj : j < 2) :
        (fire N ruleDF d b).wire (.auxiliary (.made d b i) j) =
          some (.auxiliary (.made d b (j + 2)) i) := by
      have ei : i = 0 ∨ i = 1 := by omega
      have ej : j = 0 ∨ j = 1 := by omega
      rcases ei with rfl | rfl <;> rcases ej with rfl | rfl
      all_goals exact fire_cell_to_cell hw hwr hpa (j := _ + 1) (i := _ + 1) (by decide)
    have regU : Region (fire N ruleDF d b) (.principal (.made d b 2)) t us :=
      ⟨newU, ndu, by
        intro c hm heq
        exact hu.fresh_not_mem hw hpa 2 ((Option.some.inj heq) ▸ hm)⟩
    obtain ⟨C, us₀, us₁, hsU, regU₀, regU₁, ndU, hcU⟩ := iht
      (fire N ruleDF d b) (.made d b 2) us
      (.auxiliary (.made d b 0) 0) (.auxiliary (.made d b 1) 0) wfM dup₂ regU
      (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa 2, ndu⟩)
      (by simp) (links 0 0 (by decide) (by decide)) (links 1 0 (by decide) (by decide)) (by
        intro c hm
        constructor <;> intro heq
        · exact rootAway 0 (by decide) (by
            simp only [List.mem_cons] at hm
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rcases hm with he | hm
            · exact Or.inl (.inl ((Option.some.inj heq).trans he))
            · exact Or.inr (.inl ((Option.some.inj heq) ▸ hm)))
        · exact rootAway 1 (by decide) (by
            simp only [List.mem_cons] at hm
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            rcases hm with he | hm
            · exact Or.inl (.inl ((Option.some.inj heq).trans he))
            · exact Or.inr (.inl ((Option.some.inj heq) ▸ hm))))
    have vAway : ∀ c ∈ .made d b 3 :: vs, c ∉ .made d b 2 :: us := by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c
        simp only [List.mem_cons, not_or]
        exact ⟨by simp, hu.fresh_not_mem hw hpa 3⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun he => hv.fresh_not_mem hw hpa 2 (he ▸ hm),
          fun hmu => dis c hmu c hm rfl⟩
    have vPresent : ∀ c ∈ .made d b 3 :: vs, ((fire N ruleDF d b).agents c).isSome := by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c; rw [dup₃]; rfl
      · obtain ⟨k, hk, _⟩ := newV.producers c hm
        rw [hk]; rfl
    have rootAwayU (i : Nat) (hi : i < 2) : .made d b i ∉ .made d b 2 :: us := by
      intro hm
      apply rootAway i hi
      simp only [List.mem_cons] at hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with hm | hm
      · exact Or.inl (.inl hm)
      · exact Or.inr (.inl hm)
    have rootAwayV (i : Nat) (hi : i < 2) : .made d b i ∉ .made d b 3 :: vs := by
      intro hm
      apply rootAway i hi
      simp only [List.mem_cons] at hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with hm | hm
      · exact Or.inl (.inr hm)
      · exact Or.inr (.inr hm)
    have rootC (i : Nat) (hi : i < 2) := hcU.preserve_agent (rootK i hi) (rootAwayU i hi)
    have frameV := newV.frame_change hcU
      (fun c hm => vAway c (by simp [hm])) (by
        intro c hm heq
        exact vAway (.made d b 3) (by simp) ((Option.some.inj heq) ▸ hm))
    have dupC := hcU.preserve_agent dup₃ (vAway _ (by simp))
    have wfC := hsU.wf eagerTable_wellFormed wfM
    have linksC (i : Nat) (hi : i < 2) :
        C.wire (.auxiliary (.made d b i) 1) = some (.auxiliary (.made d b 3) i) :=
      hcU.wires _ _ (links i 1 hi (by decide))
        (by intro c hm heq; exact rootAwayU i hi ((Option.some.inj heq) ▸ hm))
        (by intro c hm heq; exact vAway _ (by simp) ((Option.some.inj heq) ▸ hm))
    obtain ⟨G, vs₀, vs₁, hsV, regV₀, regV₁, ndV, hcV⟩ := ihu C (.made d b 3) vs
      (.auxiliary (.made d b 0) 1) (.auxiliary (.made d b 1) 1) wfC dupC
      ⟨frameV, ndv, by
        intro c hm heq
        exact hv.fresh_not_mem hw hpa 3 ((Option.some.inj heq) ▸ hm)⟩
      (List.nodup_cons.mpr ⟨hv.fresh_not_mem hw hpa 3, ndv⟩) (by simp)
      (linksC 0 (by decide)) (linksC 1 (by decide)) (by
        intro c hm
        constructor <;> intro heq
        · exact rootAwayV 0 (by decide) ((Option.some.inj heq) ▸ hm)
        · exact rootAwayV 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have uAway : ∀ c ∈ us₀ ++ us₁, c ∉ .made d b 3 :: vs := by
      intro c hm hv'
      exact hcU.disjoint_after (vPresent c hv') (vAway c hv') hm
    have rootG (i : Nat) (hi : i < 2) := hcV.preserve_agent (rootC i hi) (rootAwayV i hi)
    have frameU₀ := regU₀.shape.frame_change hcV
      (fun c hm => uAway c (List.mem_append_left _ hm)) (by
        intro c hm heq; exact rootAwayV 0 (by decide) ((Option.some.inj heq) ▸ hm))
    have frameU₁ := regU₁.shape.frame_change hcV
      (fun c hm => uAway c (List.mem_append_right _ hm)) (by
        intro c hm heq; exact rootAwayV 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have ndChildren : ((us₀ ++ us₁) ++ (vs₀ ++ vs₁)).Nodup :=
      hcV.nodup_kept ndV ndU (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := regU₀.shape.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := regU₁.shape.producers c hm
          rw [hk]; rfl) uAway
    have hcUkeep := hcU.keep (kept := .made d b 3 :: vs) (by
      intro c hm
      rw [hcU.agents c (vAway c hm)
        (hcU.disjoint_after (vPresent c hm) (vAway c hm))]
      exact vPresent c hm)
    have hcVkeep := hcV.keep (kept := us₀ ++ us₁) (by
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, hk, _⟩ := frameU₀.producers c hm
        rw [hk]; rfl
      · obtain ⟨k, hk, _⟩ := frameU₁.producers c hm
        rw [hk]; rfl)
    have hcU' : LocalChange (fire N ruleDF d b) C
        ([.made d b 2, .made d b 3] ++ (us ++ vs))
        ((.made d b 3 :: vs) ++ (us₀ ++ us₁)) := by
      apply hcUkeep.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have hcChildren := hcU'.trans hcVkeep wfM
    have hcRoots := hcChildren.keep (kept := [.made d b 0, .made d b 1]) (by
      intro c hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [rootG 0 (by decide)]; rfl
      · rw [rootG 1 (by decide)]; rfl)
    have rootNot (i : Nat) (hi : i < 2) : .made d b i ∉ (vs₀ ++ vs₁) ++ (us₀ ++ us₁) :=
      hcChildren.disjoint_after (by rw [rootK i hi]; rfl) (rootAway i hi)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (ruleDF.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, ruleDF, treeSig] using hw.wiring.reverse hq₀
    have old₁ : N.wire (ruleDF.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, ruleDF, treeSig] using hw.wiring.reverse hq₁
    have loops : (fire N ruleDF d b).loops = N.loops := by
      apply fire_no_loops hw hwr hen rfl
      · intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
        rcases ei with rfl | rfl | rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
        · obtain ⟨c, hc, hm⟩ := oldU.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
        · obtain ⟨c, hc, hm⟩ := oldV.root_exists
          exact ⟨.principal c, hc, by
            simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
      · intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
        rcases ei with rfl | rfl | rfl | rfl
        · exact ⟨0, 0, by decide⟩
        · exact ⟨1, 0, by decide⟩
        · exact ⟨2, 0, by decide⟩
        · exact ⟨3, 0, by decide⟩
    have hcHead : LocalChange N (fire N ruleDF d b) (d :: b :: (us ++ vs))
        ([.made d b 0, .made d b 1, .made d b 2, .made d b 3] ++ (us ++ vs)) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newU.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newV.producers c hm
          rw [hk]; rfl)
    have hcRoots' : LocalChange (fire N ruleDF d b) G
        ([.made d b 0, .made d b 1, .made d b 2, .made d b 3] ++ (us ++ vs))
        ((.made d b 0 :: (us₀ ++ vs₀)) ++ (.made d b 1 :: (us₁ ++ vs₁))) := by
      apply hcRoots.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have total := hcHead.trans hcRoots' hw
    have childWire (q' : Port) (hq : (N.wire q').isSome)
        (ho : ∀ c ∈ d :: b :: (us ++ vs), q'.owner ≠ some c) :
        ∀ c ∈ [.made d b 2, .made d b 3] ++ (us ++ vs), q'.owner ≠ some c := by
      intro c hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (he | he) | hm
      · subst c; exact owner_not_created hw hpa hq 2
      · subst c; exact owner_not_created hw hpa hq 3
      · exact ho c (by simp [hm])
    have wire₀ := hcChildren.wires _ _
      (fire_boundary_to_cell hw hwr hen (i := 0) (k := 0) (j := 0)
        (by decide) old₀ (by decide) out₀)
      (childWire q₀ (by rw [hq₀]; rfl) (fun c hm => (hout c hm).1)) (by
        intro c hm heq; exact rootAway 0 (by decide) ((Option.some.inj heq) ▸ hm))
    have wire₁ := hcChildren.wires _ _
      (fire_boundary_to_cell hw hwr hen (i := 1) (k := 1) (j := 0)
        (by decide) old₁ (by decide) out₁)
      (childWire q₁ (by rw [hq₁]; rfl) (fun c hm => (hout c hm).2)) (by
        intro c hm heq; exact rootAway 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have perm : ((.made d b 0 :: (us₀ ++ vs₀)) ++ (.made d b 1 :: (us₁ ++ vs₁))).Perm
        (.made d b 0 :: .made d b 1 :: ((us₀ ++ us₁) ++ (vs₀ ++ vs₁))) := by
      apply (List.perm_middle.cons _).trans
      apply List.Perm.cons
      apply List.Perm.cons
      simpa only [List.append_assoc] using
        (List.Perm.append_left us₀ (List.Perm.append_right vs₁
          (List.perm_append_comm (l₁ := vs₀) (l₂ := us₁))))
    have ndFinal := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, not_or]
      exact ⟨by simp, by simpa [List.mem_append, not_or, and_assoc, and_left_comm, and_comm] using rootNot 0 (by decide)⟩,
      List.nodup_cons.mpr ⟨by simpa [List.mem_append, not_or, and_assoc, and_left_comm, and_comm] using rootNot 1 (by decide),
        ndChildren⟩⟩)
    refine ⟨G, .made d b 0 :: (us₀ ++ vs₀), .made d b 1 :: (us₁ ++ vs₁),
      by simpa [treeSize] using Ars.Run.step (hen.step (by decide)) (hsU.trans hsV),
      ⟨.fork wire₀ (rootG 0 (by decide)) frameU₀ regV₀.shape,
        (List.nodup_append.mp ndFinal).1, ?_⟩,
      ⟨.fork wire₁ (rootG 1 (by decide)) frameU₁ regV₁.shape,
        (List.nodup_append.mp ndFinal).2.1, ?_⟩, ndFinal, total⟩
    · intro c hm
      exact total.external_owner hw (by rw [hq₀]; rfl)
        (fun c hc => (hout c hc).1) c (List.mem_append_left _ hm)
    · intro c hm
      exact total.external_owner hw (by rw [hq₁]; rfl)
        (fun c hc => (hout c hc).2) c (List.mem_append_right _ hm)

end TreeCalculus.Ix.TC
