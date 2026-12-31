/-
# Recursive copying at a stem

`CopyAt` is the context-general copy statement for one fixed tree.
**`copy_stem_of`** lifts a proof of `CopyAt t` to `CopyAt (stem t)`,
including disjoint outputs, exact support replacement, and unchanged loops.

Not proved here. The leaf and fork cases and their structural induction are
assembled separately. This module does not simulate application.
-/
import TreeCalculus.IxTreeSurgery

namespace TreeCalculus.Ix.TC

/-- The exact local copy contract at a fixed tree. -/
def CopyAt (t : Tree) : Prop :=
  ∀ (N : Net treeSig) (d : Name) (ns : List Name) (q₀ q₁ : Port),
    WF N → N.agents d = some .D → Region N (.principal d) t ns →
    (d :: ns).Nodup → q₀ ≠ q₁ →
    N.wire q₀ = some (.auxiliary d 0) → N.wire q₁ = some (.auxiliary d 1) →
    (∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) →
    ∃ G ns₀ ns₁, Steps eagerTable N (treeSize t) G ∧
      Region G q₀ t ns₀ ∧ Region G q₁ t ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁)

/-- Copying a stem is one dispatch followed by copying its child. -/
theorem copy_stem_of {t : Tree} (ih : CopyAt t) : CopyAt (.stem t) := by
  intro N d ns q₀ q₁ hw hd hr hn _ hq₀ hq₁ hout
  cases hr.shape with
  | @stem q b t us hop hb hu =>
    have hen : Enabled N ruleDS d b := ⟨hd, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleDS (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr hd hb hop
    have nd : d ≠ b ∧ d ∉ us ∧ b ∉ us ∧ us.Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
    have apart : ∀ c ∈ us, c ≠ d ∧ c ≠ b := by
      intro c hc
      exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
    have oldU : RegionShape N (ruleDS.oldAux d b 2) t us := by
      simpa [Rule.oldAux, ruleDS, treeSig] using hu
    have newU := oldU.reconnect_frame (k := 2) (j := 0) hw hwr hen apart
      (by decide) (by decide)
    have newD : (fire N ruleDS d b).agents (.made d b 2) = some .D :=
      fire_agents_created N ruleDS d b 2
    have rootK (i : Nat) (hi : i < 2) :
        (fire N ruleDS d b).agents (.made d b i) = some .S := by
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl <;> exact fire_agents_created N ruleDS d b _
    have rootAway (i : Nat) (hi : i < 2) : .made d b i ∉ .made d b 2 :: us := by
      simp only [List.mem_cons, not_or]
      exact ⟨by intro heq; have := Name.made.inj heq; omega,
        hu.fresh_not_mem hw hpa i⟩
    have qAway (q' : Port) (hq : N.wire q' = some (.auxiliary d 0) ∨
        N.wire q' = some (.auxiliary d 1))
        (ho : ∀ c ∈ d :: b :: us, q'.owner ≠ some c) :
        ∀ c ∈ .made d b 2 :: us, q'.owner ≠ some c := by
      intro c hc
      rcases List.mem_cons.mp hc with heq | hc
      · subst c
        apply owner_not_created hw hpa _ 2
        rcases hq with hq | hq <;> rw [hq] <;> rfl
      · exact ho c (by simp [hc])
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (ruleDS.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, ruleDS, treeSig] using hw.wiring.reverse hq₀
    have old₁ : N.wire (ruleDS.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, ruleDS, treeSig] using hw.wiring.reverse hq₁
    have wire₀ := fire_boundary_to_cell hw hwr hen (i := 0) (k := 0) (j := 0)
      (by decide) old₀ (by decide) out₀
    have wire₁ := fire_boundary_to_cell hw hwr hen (i := 1) (k := 1) (j := 0)
      (by decide) old₁ (by decide) out₁
    have link₀ : (fire N ruleDS d b).wire (.auxiliary (.made d b 0) 0) =
        some (.auxiliary (.made d b 2) 0) :=
      fire_cell_to_cell hw hwr hpa (j := 1) (i := 1) (by decide)
    have link₁ : (fire N ruleDS d b).wire (.auxiliary (.made d b 1) 0) =
        some (.auxiliary (.made d b 2) 1) :=
      fire_cell_to_cell hw hwr hpa (j := 1) (i := 2) (by decide)
    obtain ⟨G, us₀, us₁, hs, reg₀, reg₁, ndOut, hc⟩ := ih
      (fire N ruleDS d b) (.made d b 2) us
      (.auxiliary (.made d b 0) 0) (.auxiliary (.made d b 1) 0) wfM newD
      ⟨newU, nd.2.2.2, by
        intro c hm heq
        exact hu.fresh_not_mem hw hpa 2 ((Option.some.inj heq) ▸ hm)⟩
      (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw hpa 2, nd.2.2.2⟩)
      (by simp) link₀ link₁ (by
        intro c hm
        constructor <;> intro heq
        · exact rootAway 0 (by decide) ((Option.some.inj heq) ▸ hm)
        · exact rootAway 1 (by decide) ((Option.some.inj heq) ▸ hm))
    have rootNew (i : Nat) (hi : i < 2) := hc.preserve_agent (rootK i hi) (rootAway i hi)
    have rootNot (i : Nat) (hi : i < 2) : .made d b i ∉ us₀ ++ us₁ :=
      hc.disjoint_after (by rw [rootK i hi]; rfl) (rootAway i hi)
    have loops : (fire N ruleDS d b).loops = N.loops := by
      apply fire_no_loops hw hwr hen rfl
      · intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases ei with rfl | rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
        · obtain ⟨c, hc, hm⟩ := oldU.root_exists
          exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c hm⟩
      · intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases ei with rfl | rfl | rfl
        · exact ⟨0, 0, by decide⟩
        · exact ⟨1, 0, by decide⟩
        · exact ⟨2, 0, by decide⟩
    have hc₀ : LocalChange N (fire N ruleDS d b) (d :: b :: us)
        ([.made d b 0, .made d b 1, .made d b 2] ++ us) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        obtain ⟨k, hk, _⟩ := newU.producers c hm
        rw [hk]; rfl)
    have hc₁ := hc.keep (kept := [.made d b 0, .made d b 1]) (by
      intro c hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [rootNew 0 (by decide)]; rfl
      · rw [rootNew 1 (by decide)]; rfl)
    have hc₁' : LocalChange (fire N ruleDS d b) G
        ([.made d b 0, .made d b 1, .made d b 2] ++ us)
        ((.made d b 0 :: us₀) ++ (.made d b 1 :: us₁)) := by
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
    have perm : ((.made d b 0 :: us₀) ++ (.made d b 1 :: us₁)).Perm
        (.made d b 0 :: .made d b 1 :: (us₀ ++ us₁)) :=
      List.perm_middle.cons _
    have ndFinal := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨by
      simp only [List.mem_cons, not_or]
      exact ⟨by simp, rootNot 0 (by decide)⟩,
      List.nodup_cons.mpr ⟨rootNot 1 (by decide), ndOut⟩⟩)
    refine ⟨G, .made d b 0 :: us₀, .made d b 1 :: us₁,
      by simpa [treeSize] using Ars.Run.step (hen.step (by decide)) hs,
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

end TreeCalculus.Ix.TC
