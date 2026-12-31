/-
# Exact evaluation and duplication of nested leaf applications

`Spine` is an infinite fragment with leaf, stem, and suspended application
of leaf to another spine. Applications may be nested arbitrarily deeply.
`SpineCopyAt` states the local evaluation-and-copying contract.
**`spine_copy_leaf`** and **`spine_copy_stem`** prove its constructor cases.
**`SpineRun`** records actual forcing, application, and constructor-copy events;
`IxLazySpineOpen` assembles the full `copy_spine` theorem. Contexts and agent
names are unrestricted, and all support replacements are exact.

Not proved here. Fork application, triage, and recursive S simulation are
outside this fragment. This is sharing of syntax occurrences, not memoization
by application key. The full compiler soundness problem remains separate.
-/
import TreeCalculus.IxLazySurgery
import TreeCalculus.IxLazyNeed

namespace TreeCalculus.Ix.Lazy

/-- A constructor/application fragment with arbitrary nesting of suspensions. -/
inductive Spine where
  | leaf : Spine
  | stem : Spine → Spine
  | app : Spine → Spine
  deriving DecidableEq, Repr

/-- The syntax stored in the net; each app stores leaf applied to its child. -/
def Spine.syntax : Spine → Syntax
  | .leaf => .leaf
  | .stem s => .stem s.syntax
  | .app s => .susp .leaf s.syntax

/-- Strict value of the fragment. -/
def Spine.value : Spine → Tree
  | .leaf => .leaf
  | .stem s | .app s => .stem s.value

/-- Number of suspended applications in the original stored syntax. -/
def Spine.apps : Spine → Nat
  | .leaf => 0
  | .stem s => s.apps
  | .app s => s.apps + 1

/-- Closed source term for comparison with the existing strict semantics. -/
def Spine.term : Spine → TC.Tm
  | .leaf => .value .leaf
  | .stem s => .app (.value .leaf) s.term
  | .app s => .app (.value .leaf) s.term

/-- Each source spine has the stated strict value. Constructor stems are
represented by an equivalent leaf application in the closed term language. -/
theorem Spine.eval (s : Spine) : TC.EvalTm s.term s.value := by
  induction s with
  | leaf => exact .value _
  | stem s ih => exact .app (.value _) ih (.leaf _)
  | app s ih => exact .app (.value _) ih (.leaf _)

abbrev spineDL : Rule lazySig := eagerEmbedding.toMorphism.rule TC.ruleDL
abbrev spineDS : Rule lazySig := eagerEmbedding.toMorphism.rule TC.ruleDS
abbrev spineAL : Rule lazySig := eagerEmbedding.toMorphism.rule TC.ruleAL
abbrev spineForce : Rule lazySig := forceRule (.old .D)

/-- The fragment uses only these four real rules. In particular it never
uses the frozen eager S rule. -/
def spineTable : Table lazySig := [spineDL, spineDS, spineAL, spineForce]

theorem spineTable_sub {r : Rule lazySig} (hr : r ∈ spineTable) : r ∈ lazyTable := by
  simp only [spineTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Rule-tagged actual runs, separating body work from value-copy work. -/
inductive SpineRun : Net lazySig → Nat → Nat → Nat → Net lazySig → Prop where
  | refl (N) : SpineRun N 0 0 0 N
  | force {N d p} : Enabled N spineForce d p → SpineRun N 1 0 0 (fire N spineForce d p)
  | apply {N a l} : Enabled N spineAL a l → SpineRun N 0 1 0 (fire N spineAL a l)
  | copy {N r d p} : r ∈ [spineDL, spineDS] → Enabled N r d p →
      SpineRun N 0 0 1 (fire N r d p)
  | seq {N M G f a c f' a' c'} : SpineRun N f a c M → SpineRun M f' a' c' G →
      SpineRun N (f + f') (a + a') (c + c') G

/-- Forgetting the tags gives an actual interaction count, not an assigned cost. -/
theorem SpineRun.steps {N G : Net lazySig} {f a c : Nat} (h : SpineRun N f a c G) :
    Steps spineTable N (f + a + c) G := by
  induction h with
  | refl => exact .refl _
  | force he => exact .step (he.step (by simp [spineTable])) (.refl _)
  | apply he => exact .step (he.step (by simp [spineTable])) (.refl _)
  | copy hr he =>
    exact .step (he.step (by simpa [spineTable] using (List.mem_append_left
      [spineAL, spineForce] hr))) (.refl _)
  | seq _ _ ih₁ ih₂ =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih₁.trans ih₂

/-- Transport to the new-dispatcher table; all four rules are retained there. -/
theorem spineTable_need {r : Rule lazySig} (hr : r ∈ spineTable) :
    Need.dispatchTranslation.rule r ∈ Need.needTable := by
  simp only [spineTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- Local sharing contract, with separately checked body and copy work. -/
def SpineCopyAt (t : Spine) : Prop :=
  ∀ (N : Net lazySig) (d : Name) (ns : List Name) (q₀ q₁ : Port),
    WF N → N.agents d = some (.old .D) → Region N (.principal d) t.syntax ns →
    (d :: ns).Nodup → q₀ ≠ q₁ →
    N.wire q₀ = some (.auxiliary d 0) → N.wire q₁ = some (.auxiliary d 1) →
    (∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) →
    ∃ G ns₀ ns₁, SpineRun N t.apps t.apps t.value.size G ∧
      Region G q₀ (Syntax.ofTree t.value) ns₀ ∧
      Region G q₁ (Syntax.ofTree t.value) ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁)

/-- The context-general leaf case of copying, with both result regions and
all support, framing, freshness, and scalar obligations discharged. -/
theorem spine_copy_leaf : SpineCopyAt .leaf := by
  intro N d ns q₀ q₁ hwf hd hr _ _ hq₀ hq₁ hout
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have hpa : (N.agents d).isSome := by rw [hd]; rfl
    have hen : Enabled N spineDL d b := ⟨hd, hkind, hwire, .inl (by decide)⟩
    have hwr : spineDL.WellFormed := lazyTable_wellFormed spineDL (by decide)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (spineDL.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, spineDL, eagerEmbedding, Polar.Morphism.rule, spineTable, lazySig, TC.ruleDL, TC.treeSig] using hwf.wiring.reverse hq₀
    have old₁ : N.wire (spineDL.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, spineDL, eagerEmbedding, Polar.Morphism.rule, spineTable, lazySig, TC.ruleDL, TC.treeSig] using hwf.wiring.reverse hq₁
    have new₀ := boundary_to_cell hwf hwr hen (i := 0) (k := 0) (j := 0)
      (by decide) old₀ (by decide) out₀
    have new₁ := boundary_to_cell hwf hwr hen (i := 1) (k := 1) (j := 0)
      (by decide) old₁ (by decide) out₁
    have loopEq : (fire N spineDL d b).loops = N.loops := by
      apply no_loops_external hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
    refine ⟨fire N spineDL d b, [.made d b 0], [.made d b 1],
      .copy (by simp) hen, ?_, ?_, ?_, ?_⟩
    · refine ⟨.leaf new₀ ?_, by simp, ?_⟩
      · exact fire_agents_created N spineDL d b 0
      · intro c hc
        have he : c = .made d b 0 := by simpa using hc
        subst c
        exact owner_not_allocated hwf hpa (by rw [hq₀]; rfl) 0
    · refine ⟨.leaf new₁ ?_, by simp, ?_⟩
      · exact fire_agents_created N spineDL d b 1
      · intro c hc
        have he : c = .made d b 1 := by simpa using hc
        subst c
        exact owner_not_allocated hwf hpa (by rw [hq₁]; rfl) 1
    · simp
    · have hl := fire_local_change hwf hwr hen loopEq
      have heNames : allocated spineDL d b = [.made d b 0, .made d b 1] := rfl
      rw [heNames] at hl
      exact hl


/-- Copying a stem is one dispatch followed by copying its child. -/
theorem spine_copy_stem {t : Spine} (ih : SpineCopyAt t) : SpineCopyAt (.stem t) := by
  intro N d ns q₀ q₁ hw hd hr hn _ hq₀ hq₁ hout
  cases hr.shape with
  | @stem q b _ us hop hb hu =>
    have hen : Enabled N spineDS d b := ⟨hd, hb, hop, .inl (by decide)⟩
    have hwr := lazyTable_wellFormed spineDS (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr hd hb hop
    have nd : d ≠ b ∧ d ∉ us ∧ b ∉ us ∧ us.Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hn
    have apart : ∀ c ∈ us, c ≠ d ∧ c ≠ b := by
      intro c hc
      exact ⟨fun heq => nd.2.1 (heq ▸ hc), fun heq => nd.2.2.1 (heq ▸ hc)⟩
    have oldU : RegionShape N (spineDS.oldAux d b 2) t.syntax us := by
      simpa [Rule.oldAux, spineDS, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleDS, TC.treeSig] using hu
    have newU := oldU.reconnect_frame (k := 2) (j := 0) hw hwr hen apart
      (by decide) (by decide)
    have newD : (fire N spineDS d b).agents (.made d b 2) = some (.old .D) :=
      fire_agents_created N spineDS d b 2
    have rootK (i : Nat) (hi : i < 2) :
        (fire N spineDS d b).agents (.made d b i) = some (.old .S) := by
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl <;> exact fire_agents_created N spineDS d b _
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
        apply owner_not_allocated hw hpa _ 2
        rcases hq with hq | hq <;> rw [hq] <;> rfl
      · exact ho c (by simp [hc])
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) :=
      not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (spineDS.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, spineDS, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleDS, TC.treeSig] using hw.wiring.reverse hq₀
    have old₁ : N.wire (spineDS.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, spineDS, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleDS, TC.treeSig] using hw.wiring.reverse hq₁
    have wire₀ := boundary_to_cell hw hwr hen (i := 0) (k := 0) (j := 0)
      (by decide) old₀ (by decide) out₀
    have wire₁ := boundary_to_cell hw hwr hen (i := 1) (k := 1) (j := 0)
      (by decide) old₁ (by decide) out₁
    have link₀ : (fire N spineDS d b).wire (.auxiliary (.made d b 0) 0) =
        some (.auxiliary (.made d b 2) 0) :=
      cell_to_cell hw hwr hpa (j := 1) (i := 1) (by decide)
    have link₁ : (fire N spineDS d b).wire (.auxiliary (.made d b 1) 0) =
        some (.auxiliary (.made d b 2) 1) :=
      cell_to_cell hw hwr hpa (j := 1) (i := 2) (by decide)
    obtain ⟨G, us₀, us₁, hs, reg₀, reg₁, ndOut, hc⟩ := ih
      (fire N spineDS d b) (.made d b 2) us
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
    have loops : (fire N spineDS d b).loops = N.loops := by
      apply no_loops_external hw hwr hen rfl
      · intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases ei with rfl | rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
        · obtain ⟨c, hc, hm⟩ := oldU.root_exists
          exact ⟨.principal c, hc, by simpa [Port.owner, not_or] using apart c hm⟩
    have hc₀ : LocalChange N (fire N spineDS d b) (d :: b :: us)
        ([.made d b 0, .made d b 1, .made d b 2] ++ us) :=
      (fire_local_change hw hwr hen loops).keep (by
        intro c hm
        obtain ⟨k, hk, _⟩ := newU.producers c hm
        rw [hk]; rfl)
    have hc₁ := hc.keep (kept := [.made d b 0, .made d b 1]) (by
      intro c hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · rw [rootNew 0 (by decide)]; rfl
      · rw [rootNew 1 (by decide)]; rfl)
    have hc₁' : LocalChange (fire N spineDS d b) G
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
      by simpa [Spine.apps, Spine.value, Tree.size, Nat.add_comm] using
        SpineRun.seq (SpineRun.copy (by simp) hen) hs,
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


end TreeCalculus.Ix.Lazy
