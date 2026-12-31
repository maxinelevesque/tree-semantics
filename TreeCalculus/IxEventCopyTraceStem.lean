/-
# Executable leaf and stem copy traces

**`trace_leaf_local`** exposes the single leaf label. **`trace_stem_of`**
records a stem dispatch followed by the recursively labelled child copy,
using either sibling enumeration. These refine F2's local surgery proofs
while retaining disjoint result regions and exact support replacement.

Not proved here. The branching case and the causal interpretation of these
labels require the following modules. No arbitrary-context normalization is
claimed, since the surrounding net may still reduce.
-/
import TreeCalculus.IxEventCopyTrace

namespace TreeCalculus.Ix.Event.Copy

open TreeCalculus.Ix.TC

/-- The context-general leaf case of copying, with both result regions and
all support, framing, freshness, and scalar obligations discharged. -/
theorem trace_leaf_local (N : Net treeSig) (d : Name) (ns : List Name) (q₀ q₁ : Port)
    (hwf : WF N) (hd : N.agents d = some .D)
    (hr : Region N (.principal d) .leaf ns)
    (hq₀ : N.wire q₀ = some (.auxiliary d 0))
    (hq₁ : N.wire q₁ = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) :
    ∃ G ns₀ ns₁, Run eagerTable N [(d, ns.headD (.base 0))] G ∧
      Region G q₀ .leaf ns₀ ∧ Region G q₁ .leaf ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁) := by
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have hpa : (N.agents d).isSome := by rw [hd]; rfl
    have hen : Enabled N ruleDL d b := ⟨hd, hkind, hwire, .inl (by decide)⟩
    have hwr : ruleDL.WellFormed := eagerTable_wellFormed ruleDL (by decide)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (ruleDL.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, ruleDL, treeSig] using hwf.wiring.reverse hq₀
    have old₁ : N.wire (ruleDL.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, ruleDL, treeSig] using hwf.wiring.reverse hq₁
    have new₀ := fire_boundary_to_cell hwf hwr hen (i := 0) (k := 0) (j := 0)
      (by decide) old₀ (by decide) out₀
    have new₁ := fire_boundary_to_cell hwf hwr hen (i := 1) (k := 1) (j := 0)
      (by decide) old₁ (by decide) out₁
    have loopEq : (fire N ruleDL d b).loops = N.loops := by
      apply fire_no_loops hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨0, 0, by decide⟩
        · exact ⟨1, 0, by decide⟩
    refine ⟨fire N ruleDL d b, [.made d b 0], [.made d b 1],
      .cons (.fire (by decide) hen) (.nil _), ?_, ?_, ?_, ?_⟩
    · refine ⟨.leaf new₀ ?_, by simp, ?_⟩
      · exact fire_agents_created N ruleDL d b 0
      · intro c hc
        have he : c = .made d b 0 := by simpa using hc
        subst c
        exact owner_not_created hwf hpa (by rw [hq₀]; rfl) 0
    · refine ⟨.leaf new₁ ?_, by simp, ?_⟩
      · exact fire_agents_created N ruleDL d b 1
      · intro c hc
        have he : c = .made d b 1 := by simpa using hc
        subst c
        exact owner_not_created hwf hpa (by rw [hq₁]; rfl) 1
    · simp
    · have hl := fire_localChange hwf hwr hen loopEq
      have heNames : createdNames ruleDL d b = [.made d b 0, .made d b 1] := rfl
      rw [heNames] at hl
      exact hl


/-- Copying a stem is one dispatch followed by copying its child. -/
theorem trace_stem_of {t : Tree} {rev : Bool} (ih : TraceAt t rev) : TraceAt (.stem t) rev := by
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
      by simpa only [traceTree_stem, LabelTree.labels] using
        Run.cons (LStep.fire (by decide) hen) hs,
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


end TreeCalculus.Ix.Event.Copy
