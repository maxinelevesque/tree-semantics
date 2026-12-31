/-
# Recursive generic copying at a unary constructor

**`copy_stem_of`** lifts contextual copying of a child to copying its
stem. It handles both standard cell enumerations, retains exact canonical
names, frames the output constructors, and composes exact replacements.
The interaction count is one plus the child's constructor volume.

Not proved here. The fork case and complete copying theorem are assembled
separately. No application or strict evaluation is simulated here.
-/
import TreeCalculus.IxRegionCopyLeaf

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} {R : Resources C}

/-- Copying a stem is one dispatch followed by copying its child. -/
theorem copy_stem_of {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T)
    {t : Tree} (ih : CopyAt R T t) : CopyAt R T (.stem t) := by
  intro N d ns q₀ q₁ hw hd hr hn _ hq₀ hq₁ hout
  cases hr.shape with
  | @stem q b t us hop hb hu =>
    have hen : Enabled N (copying R layout .stem) d b := ⟨hd, hb, hop, .inl (by cases layout <;> exact R.dup_stem)⟩
    have hwr := hW _ (hT.copy_mem .stem)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr hd hb hop
    have nd : d ≠ b ∧ d ∉ us ∧ b ∉ us ∧ us.Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
    have apart : ∀ c ∈ us, c ≠ d ∧ c ≠ b := by
      intro c hc
      exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
    have oldU : RegionShape C N ((copying R layout .stem).oldAux d b 2) t us := by
      cases layout <;> simpa [Rule.oldAux, copying, copyRule, R.arity_dup] using hu
    have newU := oldU.reconnect_frame (k := childIndex layout 0) (j := 0) hw hwr hen apart
      (by simp [copying, R.arity_dup, C.arity_stem]) (by cases layout <;> simp [copying, copyRule, childIndex, wireOf])
    have newD : (fire N (copying R layout .stem) d b).agents (.made d b (childIndex layout 0)) = some R.dup :=
      by cases layout <;> exact fire_agents_created N (copying R _ .stem) d b _
    have rootK (i : Nat) (hi : i < 2) :
        (fire N (copying R layout .stem) d b).agents (.made d b (rootIndex layout .stem i)) = some C.stem := by
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl <;> cases layout <;> exact fire_agents_created N (copying R _ .stem) d b _
    have rootAway (i : Nat) (hi : i < 2) : .made d b (rootIndex layout .stem i) ∉ .made d b (childIndex layout 0) :: us := by
      simp only [List.mem_cons, not_or]
      exact ⟨by intro heq; have he := (Name.made.inj heq).2.2; cases layout <;> simp_all [rootIndex, childIndex] <;> omega,
        hu.fresh_not_mem hw hpa (rootIndex layout .stem i)⟩
    have qAway (q' : Port) (hq : N.wire q' = some (.auxiliary d 0) ∨
        N.wire q' = some (.auxiliary d 1))
        (ho : ∀ c ∈ d :: b :: us, q'.owner ≠ some c) :
        ∀ c ∈ .made d b (childIndex layout 0) :: us, q'.owner ≠ some c := by
      intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        apply Lazy.owner_not_allocated hw hpa _ (childIndex layout 0)
        rcases hq with hq | hq <;> rw [hq] <;> rfl
      · exact ho c (by simp [hc])
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire ((copying R layout .stem).oldAux d b 0) = some q₀ := by
      cases layout <;> simpa [Rule.oldAux, copying, copyRule, R.arity_dup] using hw.wiring.reverse hq₀
    have old₁ : N.wire ((copying R layout .stem).oldAux d b 1) = some q₁ := by
      cases layout <;> simpa [Rule.oldAux, copying, copyRule, R.arity_dup] using hw.wiring.reverse hq₁
    have wire₀ := Lazy.boundary_to_cell hw hwr hen (i := 0) (k := rootIndex layout .stem 0) (j := 0)
      (by cases layout <;> simp [copying, copyRule, R.arity_dup, C.arity_stem]) old₀ (by cases layout <;> simp [copying, copyRule, rootIndex, wireOf]) out₀
    have wire₁ := Lazy.boundary_to_cell hw hwr hen (i := 1) (k := rootIndex layout .stem 1) (j := 0)
      (by cases layout <;> simp [copying, copyRule, R.arity_dup, C.arity_stem]) old₁ (by cases layout <;> simp [copying, copyRule, rootIndex, wireOf]) out₁
    have link₀ : (fire N (copying R layout .stem) d b).wire (.auxiliary (.made d b (rootIndex layout .stem 0)) 0) =
        some (.auxiliary (.made d b (childIndex layout 0)) 0) :=
      Lazy.cell_to_cell hw hwr hpa (j := 1) (i := 1) (by cases layout <;> simp [copying, copyRule, rootIndex, childIndex, wireOf])
    have link₁ : (fire N (copying R layout .stem) d b).wire (.auxiliary (.made d b (rootIndex layout .stem 1)) 0) =
        some (.auxiliary (.made d b (childIndex layout 0)) 1) :=
      Lazy.cell_to_cell hw hwr hpa (j := 1) (i := 2) (by cases layout <;> simp [copying, copyRule, rootIndex, childIndex, wireOf])
    obtain ⟨G, us₀, us₁, hs, reg₀, reg₁, ndOut, hc⟩ := ih
      (fire N (copying R layout .stem) d b) (.made d b (childIndex layout 0)) us
      (.auxiliary (.made d b (rootIndex layout .stem 0)) 0) (.auxiliary (.made d b (rootIndex layout .stem 1)) 0) wfM newD
      ⟨newU, nd.2.2.2, by
        intro c hm heq
        exact hu.fresh_not_mem hw hpa (childIndex layout 0) ((Option.some.inj heq) ▸ hm)⟩
      (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa (childIndex layout 0), nd.2.2.2⟩)
      (by cases layout <;> simp [rootIndex]) link₀ link₁ (by
        intro c hm
        constructor <;> intro heq
        · exact rootAway 0 (by decide) ((Option.some.inj heq) ▸ hm)
        · exact rootAway 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have rootNew (i : Nat) (hi : i < 2) := hc.preserve_agent (rootK i hi) (rootAway i hi)
    have rootNot (i : Nat) (hi : i < 2) : .made d b (rootIndex layout .stem i) ∉ us₀ ++ us₁ :=
      hc.disjoint_after (by rw [rootK i hi]; rfl) (rootAway i hi)
    have loops : (fire N (copying R layout .stem) d b).loops = N.loops := by
      apply Lazy.no_loops_external hw hwr hen (by cases layout <;> rfl)
      intro i hi
      have hi' : i < 3 := by
        cases layout <;> simpa [copying, copyRule, R.arity_dup, C.arity_stem] using hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases ei with rfl | rfl | rfl
      · exact ⟨q₀, old₀, out₀⟩
      · exact ⟨q₁, old₁, out₁⟩
      · obtain ⟨c, hc, hm⟩ := oldU.root_exists
        exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c hm⟩
    have hc₀ : LocalChange N (fire N (copying R layout .stem) d b) (d :: b :: us)
        ([.made d b (rootIndex layout .stem 0), .made d b (rootIndex layout .stem 1), .made d b (childIndex layout 0)] ++ us) :=
      by
        have hc := (Lazy.fire_local_change hw hwr hen loops).keep (kept := us)
          (fun c hm => newU.present hm)
        apply hc.congr <;> intro c <;> cases layout <;>
          simp [Lazy.allocated, copying, copyRule, List.range_succ, rootIndex, childIndex,
            or_assoc, or_left_comm, or_comm]
    have hc₁ := hc.keep (kept := [.made d b (rootIndex layout .stem 0), .made d b (rootIndex layout .stem 1)]) (by
      intro c hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [rootNew 0 (by decide)]; rfl
      · rw [rootNew 1 (by decide)]; rfl)
    have hc₁' : LocalChange (fire N (copying R layout .stem) d b) G
        ([.made d b (rootIndex layout .stem 0), .made d b (rootIndex layout .stem 1), .made d b (childIndex layout 0)] ++ us)
        ((.made d b (rootIndex layout .stem 0) :: us₀) ++ (.made d b (rootIndex layout .stem 1) :: us₁)) := by
      apply hc₁.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have total := hc₀.trans hc₁' hw
    have finalWire₀ := hc.wires _ _ wire₀
      (qAway q₀ (.inl hq₀) (fun c hm => (hout c hm).1)) (by
        intro c hm heq
        exact rootAway 0 (by decide) ((Option.some.inj heq) ▸ hm))
    have finalWire₁ := hc.wires _ _ wire₁
      (qAway q₁ (.inr hq₁) (fun c hm => (hout c hm).2)) (by
        intro c hm heq
        exact rootAway 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have perm : ((.made d b (rootIndex layout .stem 0) :: us₀) ++ (.made d b (rootIndex layout .stem 1) :: us₁)).Perm
        (.made d b (rootIndex layout .stem 0) :: .made d b (rootIndex layout .stem 1) :: (us₀ ++ us₁)) :=
      List.perm_middle.cons _
    have ndFinal := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, not_or]
      exact ⟨by cases layout <;> simp [rootIndex], rootNot 0 (by decide)⟩,
      List.nodup_cons.mpr ⟨rootNot 1 (by decide), ndOut⟩⟩)
    refine ⟨G, .made d b (rootIndex layout .stem 0) :: us₀, .made d b (rootIndex layout .stem 1) :: us₁,
      by simpa [volume, TC.treeSize] using Ars.Run.step (hen.step (hT.copy_mem .stem)) hs,
      ⟨.stem finalWire₀ (rootNew 0 (by decide)) reg₀.shape,
        (List.nodup_append.mp ndFinal).1, ?_⟩,
      ⟨.stem finalWire₁ (rootNew 1 (by decide)) reg₁.shape,
        (List.nodup_append.mp ndFinal).2.1, ?_⟩, ndFinal, total⟩
    · intro c hm
      exact total.external_owner hw (by rw [hq₀]; rfl)
        (fun c hc => (hout c hc).1) c (List.mem_append_left _ hm)
    · intro c hm
      exact total.external_owner hw (by rw [hq₁]; rfl)
        (fun c hc => (hout c hc).2) c (List.mem_append_right _ hm)

end TreeCalculus.Ix.Region
