/-
# Opening and evaluating suspended leaf applications locally

**`spine_apply_leaf`** builds a stem over arbitrary suspended syntax.
**`spine_copy_app`** opens a stored leaf application with the actual D/P
rule, performs its one A/L step, and then shares the value of its child.
Combined with the constructor cases, **`copy_spine`** proves the local
soundness and exact work decomposition for every nested `Spine`.

Not proved here. General application of a suspended function or recursive
S/triage simulations are not provided. Context-local results do not assert
termination of an unrelated surrounding computation.
-/
import TreeCalculus.IxLazySpine

namespace TreeCalculus.Ix.Lazy

/-- Local leaf application, in the same form as the leaf clause of
`LocalApplicationSoundness`. It works with arbitrary context and names. -/
theorem spine_apply_leaf (N : Net lazySig) (a : Name) (x : Syntax)
    (fs xs : List Name) (q : Port) (hwf : WF N) (ha : N.agents a = some (.old .A))
    (hf : Region N (.principal a) .leaf fs)
    (hx : Region N (.auxiliary a 0) x xs)
    (hnd : (a :: (fs ++ xs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) :
    ∃ G vs, SpineRun N 0 1 0 G ∧ Region G q (.stem x) vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs := by
  cases hf.shape with
  | @leaf p b hop hb =>
    have hpa : (N.agents a).isSome := by rw [ha]; rfl
    have hen : Enabled N spineAL a b := ⟨ha, hb, hop, .inl (by decide)⟩
    have hwr : spineAL.WellFormed := lazyTable_wellFormed spineAL (by decide)
    have hfw := fire_wf hwf hwr ha hb hop
    have hnd' : a ≠ b ∧ a ∉ xs ∧ b ∉ xs ∧ xs.Nodup := by
      simpa only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have apart : ∀ c ∈ xs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => hnd'.2.1 (he ▸ hc), fun he => hnd'.2.2.1 (he ▸ hc)⟩
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have old₁ : N.wire (spineAL.oldAux a b 1) = some q := by
      simpa [Rule.oldAux, spineAL, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleAL, TC.treeSig] using hwf.wiring.reverse hq
    have outWire := boundary_to_cell hwf hwr hen (i := 1) (k := 0) (j := 0)
      (by decide) old₁ (by decide) qAway
    have newX : RegionShape (fire N spineAL a b) (.auxiliary (.made a b 0) 0) x xs := by
      apply hx.shape.frame_retarget hwf hwr hpa apart
      intro c hc
      have hca := apart c (hx.shape.root_mem hc)
      have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
        simpa [Port.owner, not_or] using hca
      have old₀ : N.wire (spineAL.oldAux a b 0) = some (.principal c) := by
        simpa [Rule.oldAux, spineAL, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleAL, TC.treeSig] using hc
      exact hfw.wiring.reverse (boundary_to_cell hwf hwr hen
        (i := 0) (k := 0) (j := 1) (by decide) old₀ (by decide) cAway)
    have loopEq : (fire N spineAL a b).loops = N.loops := by
      apply no_loops_external hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · obtain ⟨c, hc, hcm⟩ := hx.shape.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Rule.oldAux, spineAL, eagerEmbedding, Polar.Morphism.rule, lazySig, TC.ruleAL, TC.treeSig] using hc
          · simpa [Port.owner, not_or] using apart c hcm
        · exact ⟨q, old₁, qAway⟩
    refine ⟨fire N spineAL a b, .made a b 0 :: xs,
      .apply hen, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact .stem outWire (fire_agents_created N spineAL a b 0) newX
    · exact List.nodup_cons.mpr ⟨hx.shape.fresh_not_mem hwf hpa 0, hx.distinct⟩
    · intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact owner_not_allocated hwf hpa (by rw [hq]; rfl) 0
      · exact hout c (by simp [ht])
    · have hl := (fire_local_change hwf hwr hen loopEq).keep (kept := xs) (by
        intro c hc
        obtain ⟨k, hk, _⟩ := newX.producers c hc
        rw [hk]
        rfl)
      have heNames : allocated spineAL a b = [.made a b 0] := rfl
      rw [heNames] at hl
      exact hl


/-- A suspension is opened once; its leaf application is performed once;
the resulting stem is then copied using the child's sharing proof. -/
theorem spine_copy_app {t : Spine} (ih : SpineCopyAt t) : SpineCopyAt (.app t) := by
  intro N d ns q₀ q₁ hw hd hr hn hqq hq₀ hq₁ hout
  cases hr.shape with
  | @binary q p tag f x fs xs hop hp hf hx =>
    cases hf with
    | @leaf _ l hfl hl =>
      have hen : Enabled N spineForce d p := ⟨hd, hp, hop, .inl (by decide)⟩
      have hwr := lazyTable_wellFormed spineForce (by decide)
      have wfM := fire_wf hw hwr hd hp hop
      have hpa := hen.active.left
      have nd : d ≠ p ∧ d ∉ l :: xs ∧ p ∉ l :: xs ∧ (l :: xs).Nodup := by
        simpa only [List.singleton_append, List.nodup_cons, List.mem_cons,
          not_or, and_assoc] using hn
      have away : ∀ c ∈ l :: xs, c ≠ d ∧ c ≠ p := by
        intro c hc
        exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
      have oldF : RegionShape N (spineForce.oldAux d p 2) .leaf [l] := by
        exact .leaf hfl hl
      have oldX : RegionShape N (spineForce.oldAux d p 3) t.syntax xs := hx
      have newF := oldF.reconnect_frame (k := 0) (j := 0) hw hwr hen
        (fun c hc => away c (by
          have ec : c = l := by simpa using hc
          simp [ec])) (by decide) (by decide)
      have newX := oldX.reconnect_frame (k := 0) (j := 1) hw hwr hen
        (fun c hc => away c (List.mem_cons_of_mem _ hc)) (by decide) (by decide)
      let a : Name := .made d p 0
      let d' : Name := .made d p 1
      let M := fire N spineForce d p
      have aM : M.agents a = some (.old .A) := fire_agents_created N spineForce d p 0
      have dM : M.agents d' = some (.old .D) := fire_agents_created N spineForce d p 1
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
      have old₀ : N.wire (spineForce.oldAux d p 0) = some q₀ := hw.wiring.reverse hq₀
      have old₁ : N.wire (spineForce.oldAux d p 1) = some q₁ := hw.wiring.reverse hq₁
      have out₀ := qAway q₀ (fun c hc => (hout c hc).1)
      have out₁ := qAway q₁ (fun c hc => (hout c hc).2)
      have wire₀ : M.wire q₀ = some (.auxiliary d' 0) :=
        boundary_to_cell hw hwr hen (i := 0) (k := 1) (j := 1)
          (by decide) old₀ (by decide) out₀
      have wire₁ : M.wire q₁ = some (.auxiliary d' 1) :=
        boundary_to_cell hw hwr hen (i := 1) (k := 1) (j := 2)
          (by decide) old₁ (by decide) out₁
      have loops : M.loops = N.loops := by
        apply no_loops_external hw hwr hen rfl
        intro i hi
        have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
        rcases ei with rfl | rfl | rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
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
      have outputAway (q' : Port) (hq : N.wire q' = some (.auxiliary d 0) ∨
          N.wire q' = some (.auxiliary d 1))
          (ho : ∀ c ∈ d :: p :: l :: xs, q'.owner ≠ some c) :
          ∀ c ∈ a :: l :: xs, q'.owner ≠ some c := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · apply owner_not_allocated hw hpa _ 0
          rcases hq with hq | hq <;> rw [hq] <;> rfl
        · exact ho c (by simp [hc])
      have dPort (j : Nat) : ∀ c ∈ a :: ([l] ++ xs),
          (Port.auxiliary d' j).owner ≠ some c := by
        intro c hc he
        exact dn ((Option.some.inj he) ▸ hc)
      have w₀ := change.wires _ _ wire₀
        (outputAway q₀ (.inl hq₀) (fun c hc => (hout c hc).1)) (dPort 0)
      have w₁ := change.wires _ _ wire₁
        (outputAway q₁ (.inr hq₁) (fun c hc => (hout c hc).2)) (dPort 1)
      have kept := change.keep (kept := [d']) (by
        intro c hc
        have ec : c = d' := by simpa using hc
        subst c; rw [dC]; rfl)
      have midChange : LocalChange M C (a :: d' :: l :: xs) (d' :: us) := by
        apply kept.congr <;> intro c <;>
          simp [List.mem_append, or_comm, or_left_comm, or_assoc]
      have first := openChange.trans midChange hw
      have wfC := hApply.steps.wf (fun r hr => lazyTable_wellFormed r (spineTable_sub hr)) wfM
      have totalOut : ∀ c ∈ d' :: us, q₀.owner ≠ some c ∧ q₁.owner ≠ some c := by
        intro c hc
        exact ⟨first.external_owner hw (by rw [hq₀]; rfl)
          (fun c hc => (hout c hc).1) c hc,
          first.external_owner hw (by rw [hq₁]; rfl)
          (fun c hc => (hout c hc).2) c hc⟩
      obtain ⟨G, vs, ws, hCopy, rv, rw', hnd, hc⟩ := spine_copy_stem ih C d' us q₀ q₁
        wfC dC reg (List.nodup_cons.mpr ⟨reg.shape.consumer_not_mem dC rfl, reg.distinct⟩)
        hqq w₀ w₁ totalOut
      refine ⟨G, vs, ws, ?_, rv, rw', hnd, first.trans hc hw⟩
      simpa [Spine.apps, Spine.value, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        SpineRun.seq (SpineRun.force hen) (SpineRun.seq hApply hCopy)

/-- Every nested spine is evaluated once and then copied, in any context.
There are exactly apps forcings, apps applications, and size(value) copies. -/
theorem copy_spine (t : Spine) : SpineCopyAt t := by
  induction t with
  | leaf => exact spine_copy_leaf
  | stem t ih => exact spine_copy_stem ih
  | app t ih => exact spine_copy_app ih

end TreeCalculus.Ix.Lazy
