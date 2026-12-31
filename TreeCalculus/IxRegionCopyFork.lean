/-
# Recursive generic copying at a binary constructor

**`copy_fork_of`** copies both child regions in sequence, framing the
other child and both output constructors. Intermediate duplicators cancel
from exact support replacement. Both standard cell enumerations retain
their literal event-generated names and scalar counts.

Not proved here. This is the binary induction step, not a simulation of
application or arbitrary strict LTC evaluation.
-/
import TreeCalculus.IxRegionCopyStem

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} {R : Resources C}

/-- A retained distinct support remains disjoint from a replacement's output. -/
theorem LocalChange.nodup_kept {N G : Net S} {bs as ks : List Name}
    (h : LocalChange N G bs as) (ha : as.Nodup) (hk : ks.Nodup)
    (hp : ∀ c ∈ ks, (N.agents c).isSome)
    (hn : ∀ c ∈ ks, c ∉ bs) : (ks ++ as).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hk, ha, ?_⟩
  intro c hc d hd he
  subst d
  exact h.disjoint_after (hp c hc) (hn c hc) hd

/-- Fork copying dispatches once, then copies both children in sequence. -/
theorem copy_fork_of {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T)
    {t u : Tree} (iht : CopyAt R T t) (ihu : CopyAt R T u) : CopyAt R T (.fork t u) := by
  intro N d ns q₀ q₁ hw hd hr hn _ hq₀ hq₁ hout
  cases hr.shape with
  | @fork q b t u us vs hop hb hu hv =>
    have hen : Enabled N (copying R layout .fork) d b := ⟨hd, hb, hop, .inl R.dup_fork⟩
    have hwr := hW _ (hT.copy_mem .fork)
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
        (fire N (copying R layout .fork) d b).agents (.made d b (rootIndex layout .fork i)) = some C.fork := by
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl <;> cases layout <;> exact fire_agents_created N (copying R _ .fork) d b _
    have rootAway (i : Nat) (hi : i < 2) :
        .made d b (rootIndex layout .fork i) ∉ [.made d b (childIndex layout 0), .made d b (childIndex layout 1)] ++ (us ++ vs) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨⟨by intro he; have he' := (Name.made.inj he).2.2; cases layout <;> simp_all [rootIndex, childIndex] <;> omega,
        by intro he; have he' := (Name.made.inj he).2.2; cases layout <;> simp_all [rootIndex, childIndex] <;> omega⟩, by simpa only [List.mem_append, not_or] using fresh (rootIndex layout .fork i)⟩
    have oldU : RegionShape C N ((copying R layout .fork).oldAux d b 2) t us := by
      simpa [Rule.oldAux, copying, R.arity_dup] using hu
    have oldV : RegionShape C N ((copying R layout .fork).oldAux d b 3) u vs := by
      simpa [Rule.oldAux, copying, R.arity_dup] using hv
    have newU := oldU.reconnect_frame (k := childIndex layout 0) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ hm)) (by simp [copying, R.arity_dup, C.arity_fork]) (by cases layout <;> simp [copying, copyRule, childIndex, wireOf])
    have newV := oldV.reconnect_frame (k := childIndex layout 1) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_right _ hm)) (by simp [copying, R.arity_dup, C.arity_fork]) (by cases layout <;> simp [copying, copyRule, childIndex, wireOf])
    have dup₂ : (fire N (copying R layout .fork) d b).agents (.made d b (childIndex layout 0)) = some R.dup :=
      by cases layout <;> exact fire_agents_created N (copying R _ .fork) d b _
    have dup₃ : (fire N (copying R layout .fork) d b).agents (.made d b (childIndex layout 1)) = some R.dup :=
      by cases layout <;> exact fire_agents_created N (copying R _ .fork) d b _
    have links (i j : Nat) (hi : i < 2) (hj : j < 2) :
        (fire N (copying R layout .fork) d b).wire (.auxiliary (.made d b (rootIndex layout .fork i)) j) =
          some (.auxiliary (.made d b (childIndex layout j)) i) := by
      have ei : i = 0 ∨ i = 1 := by omega
      have ej : j = 0 ∨ j = 1 := by omega
      rcases ei with rfl | rfl <;> rcases ej with rfl | rfl
      all_goals
        apply Lazy.cell_to_cell hw hwr hpa (j := _ + 1) (i := _ + 1)
        cases layout <;> simp [copying, copyRule, rootIndex, childIndex, wireOf]
    have regU : Region C (fire N (copying R layout .fork) d b) (.principal (.made d b (childIndex layout 0))) t us :=
      ⟨newU, ndu, by
        intro c hm heq
        exact hu.fresh_not_mem hw hpa (childIndex layout 0) ((Option.some.inj heq) ▸ hm)⟩
    obtain ⟨M, us₀, us₁, hsU, regU₀, regU₁, ndU, hcU⟩ := iht
      (fire N (copying R layout .fork) d b) (.made d b (childIndex layout 0)) us
      (.auxiliary (.made d b (rootIndex layout .fork 0)) 0) (.auxiliary (.made d b (rootIndex layout .fork 1)) 0) wfM dup₂ regU
      (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa (childIndex layout 0), ndu⟩)
      (by cases layout <;> simp [rootIndex]) (links 0 0 (by decide) (by decide)) (links 1 0 (by decide) (by decide)) (by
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
    have vAway : ∀ c ∈ .made d b (childIndex layout 1) :: vs, c ∉ .made d b (childIndex layout 0) :: us := by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c
        simp only [List.mem_cons, not_or]
        exact ⟨by cases layout <;> simp [childIndex], hu.fresh_not_mem hw hpa (childIndex layout 1)⟩
      · simp only [List.mem_cons, not_or]
        exact ⟨fun he => hv.fresh_not_mem hw hpa (childIndex layout 0) (he ▸ hm),
          fun hmu => dis c hmu c hm rfl⟩
    have vPresent : ∀ c ∈ .made d b (childIndex layout 1) :: vs, ((fire N (copying R layout .fork) d b).agents c).isSome := by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c; rw [dup₃]; rfl
      · obtain ⟨k, hk, _⟩ := newV.kinds c hm
        rw [hk]; rfl
    have rootAwayU (i : Nat) (hi : i < 2) : .made d b (rootIndex layout .fork i) ∉ .made d b (childIndex layout 0) :: us := by
      intro hm
      apply rootAway i hi
      simp only [List.mem_cons] at hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hm with hm | hm
      · exact Or.inl (.inl hm)
      · exact Or.inr (.inl hm)
    have rootAwayV (i : Nat) (hi : i < 2) : .made d b (rootIndex layout .fork i) ∉ .made d b (childIndex layout 1) :: vs := by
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
        exact vAway (.made d b (childIndex layout 1)) (by simp) ((Option.some.inj heq) ▸ hm))
    have dupC := hcU.preserve_agent dup₃ (vAway _ (by simp))
    have wfC := hsU.wf hW wfM
    have linksC (i : Nat) (hi : i < 2) :
        M.wire (.auxiliary (.made d b (rootIndex layout .fork i)) 1) = some (.auxiliary (.made d b (childIndex layout 1)) i) :=
      hcU.wires _ _ (links i 1 hi (by decide))
        (by intro c hm heq; exact rootAwayU i hi ((Option.some.inj heq) ▸ hm))
        (by intro c hm heq; exact vAway _ (by simp) ((Option.some.inj heq) ▸ hm))
    obtain ⟨G, vs₀, vs₁, hsV, regV₀, regV₁, ndV, hcV⟩ := ihu M (.made d b (childIndex layout 1)) vs
      (.auxiliary (.made d b (rootIndex layout .fork 0)) 1) (.auxiliary (.made d b (rootIndex layout .fork 1)) 1) wfC dupC
      ⟨frameV, ndv, by
        intro c hm heq
        exact hv.fresh_not_mem hw hpa (childIndex layout 1) ((Option.some.inj heq) ▸ hm)⟩
      (List.nodup_cons.mpr ⟨hv.fresh_not_mem hw hpa (childIndex layout 1), ndv⟩) (by cases layout <;> simp [rootIndex])
      (linksC 0 (by decide)) (linksC 1 (by decide)) (by
        intro c hm
        constructor <;> intro heq
        · exact rootAwayV 0 (by decide) ((Option.some.inj heq) ▸ hm)
        · exact rootAwayV 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have uAway : ∀ c ∈ us₀ ++ us₁, c ∉ .made d b (childIndex layout 1) :: vs := by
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
        · obtain ⟨k, hk, _⟩ := regU₀.shape.kinds c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := regU₁.shape.kinds c hm
          rw [hk]; rfl) uAway
    have hcUkeep := hcU.keep (kept := .made d b (childIndex layout 1) :: vs) (by
      intro c hm
      rw [hcU.agents c (vAway c hm)
        (hcU.disjoint_after (vPresent c hm) (vAway c hm))]
      exact vPresent c hm)
    have hcVkeep := hcV.keep (kept := us₀ ++ us₁) (by
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨k, hk, _⟩ := frameU₀.kinds c hm
        rw [hk]; rfl
      · obtain ⟨k, hk, _⟩ := frameU₁.kinds c hm
        rw [hk]; rfl)
    have hcU' : LocalChange (fire N (copying R layout .fork) d b) M
        ([.made d b (childIndex layout 0), .made d b (childIndex layout 1)] ++ (us ++ vs))
        ((.made d b (childIndex layout 1) :: vs) ++ (us₀ ++ us₁)) := by
      apply hcUkeep.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have hcChildren := hcU'.trans hcVkeep wfM
    have hcRoots := hcChildren.keep (kept := [.made d b (rootIndex layout .fork 0), .made d b (rootIndex layout .fork 1)]) (by
      intro c hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [rootG 0 (by decide)]; rfl
      · rw [rootG 1 (by decide)]; rfl)
    have rootNot (i : Nat) (hi : i < 2) : .made d b (rootIndex layout .fork i) ∉ (vs₀ ++ vs₁) ++ (us₀ ++ us₁) :=
      hcChildren.disjoint_after (by rw [rootK i hi]; rfl) (rootAway i hi)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire ((copying R layout .fork).oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, copying, R.arity_dup] using hw.wiring.reverse hq₀
    have old₁ : N.wire ((copying R layout .fork).oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, copying, R.arity_dup] using hw.wiring.reverse hq₁
    have loops : (fire N (copying R layout .fork) d b).loops = N.loops := by
      apply Lazy.no_loops_external hw hwr hen (by cases layout <;> rfl)
      intro i hi
      have hi' : i < 4 := by simpa [copying, R.arity_dup, C.arity_fork] using hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases ei with rfl | rfl | rfl | rfl
      · exact ⟨q₀, old₀, out₀⟩
      · exact ⟨q₁, old₁, out₁⟩
      · obtain ⟨c, hc, hm⟩ := oldU.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hm)⟩
      · obtain ⟨c, hc, hm⟩ := oldV.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
    have hcHead : LocalChange N (fire N (copying R layout .fork) d b) (d :: b :: (us ++ vs))
        ([.made d b (rootIndex layout .fork 0), .made d b (rootIndex layout .fork 1), .made d b (childIndex layout 0), .made d b (childIndex layout 1)] ++ (us ++ vs)) := by
      have hc := (Lazy.fire_local_change hw hwr hen loops).keep (kept := us ++ vs) (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · exact newU.present hm
        · exact newV.present hm)
      apply hc.congr <;> intro c <;> cases layout <;>
        simp [Lazy.allocated, copying, copyRule, List.range_succ, rootIndex, childIndex,
          or_assoc, or_left_comm, or_comm]
    have hcRoots' : LocalChange (fire N (copying R layout .fork) d b) G
        ([.made d b (rootIndex layout .fork 0), .made d b (rootIndex layout .fork 1), .made d b (childIndex layout 0), .made d b (childIndex layout 1)] ++ (us ++ vs))
        ((.made d b (rootIndex layout .fork 0) :: (us₀ ++ vs₀)) ++ (.made d b (rootIndex layout .fork 1) :: (us₁ ++ vs₁))) := by
      apply hcRoots.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have total := hcHead.trans hcRoots' hw
    have childWire (q' : Port) (hq : (N.wire q').isSome)
        (ho : ∀ c ∈ d :: b :: (us ++ vs), q'.owner ≠ some c) :
        ∀ c ∈ [.made d b (childIndex layout 0), .made d b (childIndex layout 1)] ++ (us ++ vs), q'.owner ≠ some c := by
      intro c hm
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (he | he) | hm
      · subst c; exact Lazy.owner_not_allocated hw hpa hq (childIndex layout 0)
      · subst c; exact Lazy.owner_not_allocated hw hpa hq (childIndex layout 1)
      · exact ho c (by simp [hm])
    have wire₀ := hcChildren.wires _ _
      (Lazy.boundary_to_cell hw hwr hen (i := 0) (k := rootIndex layout .fork 0) (j := 0)
        (by simp [copying, R.arity_dup, C.arity_fork]) old₀ (by cases layout <;> simp [copying, copyRule, rootIndex, wireOf]) out₀)
      (childWire q₀ (by rw [hq₀]; rfl) (fun c hm => (hout c hm).1)) (by
        intro c hm heq; exact rootAway 0 (by decide) ((Option.some.inj heq) ▸ hm))
    have wire₁ := hcChildren.wires _ _
      (Lazy.boundary_to_cell hw hwr hen (i := 1) (k := rootIndex layout .fork 1) (j := 0)
        (by simp [copying, R.arity_dup, C.arity_fork]) old₁ (by cases layout <;> simp [copying, copyRule, rootIndex, wireOf]) out₁)
      (childWire q₁ (by rw [hq₁]; rfl) (fun c hm => (hout c hm).2)) (by
        intro c hm heq; exact rootAway 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have perm : ((.made d b (rootIndex layout .fork 0) :: (us₀ ++ vs₀)) ++ (.made d b (rootIndex layout .fork 1) :: (us₁ ++ vs₁))).Perm
        (.made d b (rootIndex layout .fork 0) :: .made d b (rootIndex layout .fork 1) :: ((us₀ ++ us₁) ++ (vs₀ ++ vs₁))) := by
      apply (List.perm_middle.cons _).trans
      apply List.Perm.cons
      apply List.Perm.cons
      simpa only [List.append_assoc] using
        (List.Perm.append_left us₀ (List.Perm.append_right vs₁
          (List.perm_append_comm (l₁ := vs₀) (l₂ := us₁))))
    have ndFinal := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, not_or]
      exact ⟨by cases layout <;> simp [rootIndex], by simpa [List.mem_append, not_or, and_assoc, and_left_comm, and_comm] using rootNot 0 (by decide)⟩,
      List.nodup_cons.mpr ⟨by simpa [List.mem_append, not_or, and_assoc, and_left_comm, and_comm] using rootNot 1 (by decide),
        ndChildren⟩⟩)
    refine ⟨G, .made d b (rootIndex layout .fork 0) :: (us₀ ++ vs₀), .made d b (rootIndex layout .fork 1) :: (us₁ ++ vs₁),
      by simpa [volume, TC.treeSize] using Ars.Run.step (hen.step (hT.copy_mem .fork)) (hsU.trans hsV),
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

end TreeCalculus.Ix.Region
