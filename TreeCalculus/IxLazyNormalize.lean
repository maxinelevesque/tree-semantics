/-
# Single-output normalization of the nested-suspension fragment

**`normalize_spine`** evaluates arbitrarily nested leaf applications at an
N consumer in an arbitrary well-formed context. It returns one complete value,
with exact support replacement, unchanged external wiring, and no new loops.
Its cost is 2*apps + size(value), counting the recursive N visits explicitly.
The four-rule fragment maps to the new call-by-need dispatcher plane.

Not proved here. General suspended functions, fork application, and recursive
S/triage soundness remain open. Normalization of an arbitrary larger context
does not follow from the local normalization certificate.
-/
import TreeCalculus.IxLazyName

namespace TreeCalculus.Ix.Lazy

abbrev normForce : Rule lazySig := forceRule .N

/-- Only these actual lazy rules are used by the normalizing fragment. -/
def normTable : Table lazySig := [normForce, ruleNL, ruleNS, spineAL]

theorem normTable_sub {r : Rule lazySig} (hr : r ∈ normTable) : r ∈ lazyTable := by
  simp only [normTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

theorem normTable_need {r : Rule lazySig} (hr : r ∈ normTable) :
    Need.dispatchTranslation.rule r ∈ Need.needTable := by
  simp only [normTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

/-- A SpineRun with no forcing or copying consists solely of A/L steps. -/
theorem SpineRun.only_apply {N G : Net lazySig} {f a c : Nat} (h : SpineRun N f a c G)
    (hf : f = 0) (hc : c = 0) : Steps normTable N a G := by
  induction h with
  | refl => exact .refl _
  | force => cases hf
  | apply he => exact .step (he.step (by simp [normTable])) (.refl _)
  | copy => cases hc
  | seq _ _ ih₁ ih₂ =>
    exact (ih₁ (by omega) (by omega)).trans (ih₂ (by omega) (by omega))

def SpineNormalizeAt (s : Spine) : Prop :=
  ∀ (N : Net lazySig) (n : Name) (ns : List Name) (q : Port),
    WF N → N.agents n = some .N → Region N (.principal n) s.syntax ns →
    (n :: ns).Nodup → N.wire q = some (.auxiliary n 0) →
    (∀ a ∈ n :: ns, q.owner ≠ some a) →
    ∃ G vs, Steps normTable N (2 * s.apps + s.value.size) G ∧
      Region G q (Syntax.ofTree s.value) vs ∧ LocalChange N G (n :: ns) vs

theorem normalize_leaf : SpineNormalizeAt .leaf := by
  intro N n ns q hw hn hr _ hq hout
  cases hr.shape with
  | @leaf _ l hop hl =>
    have he : Enabled N ruleNL n l := ⟨hn, hl, hop, .inl (by decide)⟩
    have wr := lazyTable_wellFormed ruleNL (by decide)
    have old : N.wire (ruleNL.oldAux n l 0) = some q := hw.wiring.reverse hq
    have away : ¬ (q.owner = some n ∨ q.owner = some l) :=
      not_or.mpr ⟨hout n (by simp), hout l (by simp)⟩
    have wire := boundary_to_cell hw wr he (i := 0) (k := 0) (j := 0)
      (by decide) old (by decide) away
    have loops : (fire N ruleNL n l).loops = N.loops := by
      apply no_loops_external hw wr he rfl
      intro i hi
      have ei : i = 0 := by change i < 1 at hi; omega
      subst i
      exact ⟨q, old, away⟩
    refine ⟨fire N ruleNL n l, [.made n l 0],
      .step (he.step (by simp [normTable])) (.refl _),
      ⟨.leaf wire (fire_agents_created N ruleNL n l 0), by simp, ?_⟩,
      fire_local_change hw wr he loops⟩
    intro a ha
    have ea : a = .made n l 0 := by simpa using ha
    subst a
    exact owner_not_allocated hw he.active.left (by rw [hq]; rfl) 0

theorem normalize_stem {s : Spine} (ih : SpineNormalizeAt s) : SpineNormalizeAt (.stem s) := by
  intro N n ns q hw hn hr hnd hq hout
  cases hr.shape with
  | @stem _ p _ us hop hp hu =>
    have he : Enabled N ruleNS n p := ⟨hn, hp, hop, .inl (by decide)⟩
    have wr := lazyTable_wellFormed ruleNS (by decide)
    have nd : n ≠ p ∧ n ∉ us ∧ p ∉ us ∧ us.Nodup := by
      simpa only [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have away : ∀ a ∈ us, a ≠ n ∧ a ≠ p := by
      intro a ha
      exact ⟨fun h => nd.2.1 (h ▸ ha), fun h => nd.2.2.1 (h ▸ ha)⟩
    have oldU : RegionShape N (ruleNS.oldAux n p 1) s.syntax us := hu
    have child := oldU.reconnect_frame (k := 0) (j := 0) hw wr he away
      (by decide) (by decide)
    have nM : (fire N ruleNS n p).agents (.made n p 0) = some .N :=
      fire_agents_created N ruleNS n p 0
    have sM : (fire N ruleNS n p).agents (.made n p 1) = some (.old .S) :=
      fire_agents_created N ruleNS n p 1
    have rootAway : .made n p 1 ∉ .made n p 0 :: us := by
      simp only [List.mem_cons, not_or]
      exact ⟨by simp, hu.fresh_not_mem hw he.active.left 1⟩
    have old : N.wire (ruleNS.oldAux n p 0) = some q := hw.wiring.reverse hq
    have qAway : ¬ (q.owner = some n ∨ q.owner = some p) :=
      not_or.mpr ⟨hout n (by simp), hout p (by simp)⟩
    have output := boundary_to_cell hw wr he (i := 0) (k := 1) (j := 0)
      (by decide) old (by decide) qAway
    have link : (fire N ruleNS n p).wire (.auxiliary (.made n p 1) 0) =
        some (.auxiliary (.made n p 0) 0) :=
      cell_to_cell hw wr he.active.left (k := 1) (j := 1) (l := 0) (i := 1) (by decide)
    have loops : (fire N ruleNS n p).loops = N.loops := by
      apply no_loops_external hw wr he rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases ei with rfl | rfl
      · exact ⟨q, old, qAway⟩
      · obtain ⟨a, ha, hm⟩ := hu.root_exists
        exact ⟨.principal a, ha, by
          simpa only [Port.owner, Option.some.injEq, not_or] using away a hm⟩
    have wfM := fire_wf hw wr he.left he.right he.joined
    obtain ⟨G, vs, hs, reg, change⟩ := ih (fire N ruleNS n p) (.made n p 0) us
      (.auxiliary (.made n p 1) 0) wfM nM
      (child.at_sink nd.2.2.2 nM rfl rfl)
      (List.nodup_cons.mpr ⟨hu.fresh_not_mem hw he.active.left 0, nd.2.2.2⟩)
      link (by intro a ha eq; exact rootAway ((Option.some.inj eq) ▸ ha))
    have sG := change.preserve_agent sM rootAway
    have newRootAway := change.disjoint_after (by rw [sM]; rfl) rootAway
    have first : LocalChange N (fire N ruleNS n p) (n :: p :: us)
        (.made n p 0 :: .made n p 1 :: us) :=
      (fire_local_change hw wr he loops).keep (by
        intro a ha
        obtain ⟨k, hk, _⟩ := child.producers a ha
        rw [hk]; rfl)
    have kept := change.keep (kept := [.made n p 1]) (by
      intro a ha
      have ea : a = .made n p 1 := by simpa using ha
      subst a; rw [sG]; rfl)
    have middle : LocalChange (fire N ruleNS n p) G
        (.made n p 0 :: .made n p 1 :: us) (.made n p 1 :: vs) := by
      apply kept.congr <;> intro a <;> simp [List.mem_append, or_comm, or_left_comm]
    have total := first.trans middle hw
    have finalWire := change.wires _ _ output (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact owner_not_allocated hw he.active.left (by rw [hq]; rfl) 0
      · exact hout a (by simp [ha])) (by
        intro a ha eq; exact rootAway ((Option.some.inj eq) ▸ ha))
    refine ⟨G, .made n p 1 :: vs, ?_, ⟨.stem finalWire sG reg.shape,
      List.nodup_cons.mpr ⟨newRootAway, reg.distinct⟩, ?_⟩, total⟩
    · simpa [Spine.apps, Spine.value, Tree.size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using Ars.Run.step (he.step (by simp [normTable])) hs
    · intro a ha
      exact total.external_owner hw (by rw [hq]; rfl) hout a ha

/-- A suspension is opened once; its leaf application is performed once;
the resulting stem is then copied using the child's sharing proof. -/
theorem normalize_app {t : Spine} (ih : SpineNormalizeAt t) : SpineNormalizeAt (.app t) := by
  intro N d ns q₀ hw hd hr hn hq₀ hout
  cases hr.shape with
  | @binary q p tag f x fs xs hop hp hf hx =>
    cases hf with
    | @leaf _ l hfl hl =>
      have hen : Enabled N normForce d p := ⟨hd, hp, hop, .inl (by decide)⟩
      have hwr := lazyTable_wellFormed normForce (by decide)
      have wfM := fire_wf hw hwr hd hp hop
      have hpa := hen.active.left
      have nd : d ≠ p ∧ d ∉ l :: xs ∧ p ∉ l :: xs ∧ (l :: xs).Nodup := by
        simpa only [List.singleton_append, List.nodup_cons, List.mem_cons,
          not_or, and_assoc] using hn
      have away : ∀ c ∈ l :: xs, c ≠ d ∧ c ≠ p := by
        intro c hc
        exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
      have oldF : RegionShape N (normForce.oldAux d p 1) .leaf [l] := by
        exact .leaf hfl hl
      have oldX : RegionShape N (normForce.oldAux d p 2) t.syntax xs := hx
      have newF := oldF.reconnect_frame (k := 0) (j := 0) hw hwr hen
        (fun c hc => away c (by
          have ec : c = l := by simpa using hc
          simp [ec])) (by decide) (by decide)
      have newX := oldX.reconnect_frame (k := 0) (j := 1) hw hwr hen
        (fun c hc => away c (List.mem_cons_of_mem _ hc)) (by decide) (by decide)
      let a : Name := .made d p 0
      let d' : Name := .made d p 1
      let M := fire N normForce d p
      have aM : M.agents a = some (.old .A) := fire_agents_created N normForce d p 0
      have dM : M.agents d' = some .N := fire_agents_created N normForce d p 1
      have da : d' ≠ a := by simp [d', a]
      have original := hr.shape
      have aFresh : a ∉ l :: xs := by
        intro hm
        exact original.fresh_not_mem hw hpa 0 (List.mem_cons_of_mem p (by simpa using hm))
      have dFresh : d' ∉ l :: xs := by
        intro hm
        exact original.fresh_not_mem hw hpa 1 (List.mem_cons_of_mem p (by simpa using hm))
      have result : M.wire (.principal d') = some (.auxiliary a 1) :=
        cell_to_cell hw hwr hpa (k := 1) (j := 0) (l := 0) (i := 2) (by decide)
      have qAway (q' : Port) (h : ∀ c ∈ d :: p :: l :: xs, q'.owner ≠ some c) :
          ¬ (q'.owner = some d ∨ q'.owner = some p) :=
        not_or.mpr ⟨h d (by simp), h p (by simp)⟩
      have old₀ : N.wire (normForce.oldAux d p 0) = some q₀ := hw.wiring.reverse hq₀
      have out₀ := qAway q₀ (fun c hc => hout c hc)
      have wire₀ : M.wire q₀ = some (.auxiliary d' 0) :=
        boundary_to_cell hw hwr hen (i := 0) (k := 1) (j := 1)
          (by decide) old₀ (by decide) out₀
      have loops : M.loops = N.loops := by
        apply no_loops_external hw hwr hen rfl
        intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases ei with rfl | rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨.principal l, hfl, by
            simpa only [Port.owner, Option.some.injEq, not_or] using away l (by simp)⟩
        · obtain ⟨c, hc, hm⟩ := hx.root_exists
          exact ⟨.principal c, hc, by
            simpa only [Port.owner, Option.some.injEq, not_or] using
              away c (List.mem_cons_of_mem _ hm)⟩
      have openChange : LocalChange N M (d :: p :: l :: xs) (a :: d' :: l :: xs) := by
        have hc := (fire_local_change hw hwr hen loops).keep (kept := l :: xs) (by
          intro c hm
          rcases List.mem_cons.mp hm with rfl | hm
          · obtain ⟨k, hk, _⟩ := newF.producers c (by simp)
            rw [hk]; rfl
          · obtain ⟨k, hk, _⟩ := newX.producers c hm
            rw [hk]; rfl)
        exact hc
      have ndApp : (a :: [l] ++ xs).Nodup :=
        List.nodup_cons.mpr ⟨aFresh, nd.2.2.2⟩
      obtain ⟨C, us, hApply, reg, change⟩ := spine_apply_leaf M a t.syntax [l] xs
        (.principal d') wfM aM (newF.at_sink (by simp) aM rfl rfl)
        (newX.at_sink (List.nodup_cons.mp nd.2.2.2).2 aM rfl rfl) ndApp result (by
          intro c hc he
          have ec : d' = c := Option.some.inj he
          subst c
          rcases List.mem_cons.mp hc with he | hc
          · exact da he
          · exact dFresh (by simpa using hc))
      have dn : d' ∉ a :: ([l] ++ xs) := by
        simp only [List.mem_cons, List.singleton_append, not_or]
        exact ⟨da, by simpa only [List.mem_cons, not_or] using dFresh⟩
      have dC := change.preserve_agent dM dn
      have outputAway : ∀ c ∈ a :: l :: xs, q₀.owner ≠ some c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact owner_not_allocated hw hpa (by rw [hq₀]; rfl) 0
        · exact hout c (by simp [hc])
      have dPort (j : Nat) : ∀ c ∈ a :: ([l] ++ xs),
          (Port.auxiliary d' j).owner ≠ some c := by
        intro c hc he
        exact dn ((Option.some.inj he) ▸ hc)
      have w₀ := change.wires _ _ wire₀
        outputAway (dPort 0)
      have kept := change.keep (kept := [d']) (by
        intro c hc
        have ec : c = d' := by simpa using hc
        subst c; rw [dC]; rfl)
      have midChange : LocalChange M C (a :: d' :: l :: xs) (d' :: us) := by
        apply kept.congr <;> intro c <;>
          simp [List.mem_append, or_comm, or_left_comm, or_assoc]
      have first := openChange.trans midChange hw
      have applySteps := hApply.only_apply rfl rfl
      have wfC := applySteps.wf (fun r hr => lazyTable_wellFormed r (normTable_sub hr)) wfM
      have totalOut : ∀ c ∈ d' :: us, q₀.owner ≠ some c :=
        first.external_owner hw (by rw [hq₀]; rfl) hout
      obtain ⟨G, vs, hNorm, regFinal, hc⟩ := normalize_stem ih C d' us q₀
        wfC dC reg (List.nodup_cons.mpr ⟨reg.shape.consumer_not_mem dC rfl, reg.distinct⟩)
        w₀ totalOut
      refine ⟨G, vs, ?_, regFinal, first.trans hc hw⟩
      have run := Ars.Run.step (hen.step (by simp [normTable])) (applySteps.trans hNorm)
      change Steps normTable N (1 + (2 * (Spine.stem t).apps +
        (Spine.stem t).value.size) + 1) G at run
      have eq : 1 + (2 * (Spine.stem t).apps + (Spine.stem t).value.size) + 1 =
          2 * (Spine.app t).apps + (Spine.app t).value.size := by
        simp only [Spine.apps, Spine.value, Tree.size]
        omega
      rw [eq] at run
      exact run

/-- Single-output local soundness at every nesting depth. -/
theorem normalize_spine (s : Spine) : SpineNormalizeAt s := by
  induction s with
  | leaf => exact normalize_leaf
  | stem s ih => exact normalize_stem ih
  | app s ih => exact normalize_app ih

end TreeCalculus.Ix.Lazy
