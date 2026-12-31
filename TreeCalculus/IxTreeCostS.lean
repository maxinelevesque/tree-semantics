/-
# Exact local S cost

**`triage_s_of_n`** charges T·S once, copies every constructor of `z`
once, then adds the exact counts of all three strict recursive applications.

Not proved here. No surrounding context activity is charged to these local
runs; their result need not be globally normal.
-/
import TreeCalculus.IxTreeCostLocal
import TreeCalculus.IxTreeS

namespace TreeCalculus.Ix.TC.Cost

/-- S uses one full constructor copy followed by its three recursive calls. -/
theorem triage_s_of_n {x y z xz yz v : Tree} {n₁ n₂ n₃ : Nat}
    (h₁ : ApplyAtN x z xz n₁) (h₂ : ApplyAtN y z yz n₂) (h₃ : ApplyAtN xz yz v n₃) :
    TriageAtN (.stem x) y z v (1 + treeSize z + ((0 + 0 + n₁) + (0 + 0 + n₂) + n₃)) := by
  intro N a us ys zs q h
  cases h.operator.shape with
  | @stem p b x xs hop hb hx =>
    have hw := h.wf
    have hen : Enabled N ruleTS a b := ⟨h.kind, hb, hop, .inl (by decide)⟩
    have hwr := eagerTable_wellFormed ruleTS (by decide)
    have hpa := hen.active.left
    have wfM := fire_wf hw hwr h.kind hb hop
    have nd : a ≠ b ∧ a ∉ (xs ++ ys) ++ zs ∧ b ∉ (xs ++ ys) ++ zs ∧
        ((xs ++ ys) ++ zs).Nodup := by
      simpa only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, and_assoc]
        using h.distinct
    have apart : ∀ c ∈ (xs ++ ys) ++ zs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => nd.2.1 (he ▸ hc), fun he => nd.2.2.1 (he ▸ hc)⟩
    have fresh (i : Nat) : Name.made a b i ∉ (xs ++ ys) ++ zs := by
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact hx.fresh_not_mem hw hpa i hm
        · exact h.middle.shape.fresh_not_mem hw hpa i hm
      · exact h.argument.shape.fresh_not_mem hw hpa i hm
    have oldX : RegionShape N (ruleTS.oldAux a b 3) x xs := by
      simpa [Rule.oldAux, ruleTS, treeSig] using hx
    have oldY : RegionShape N (ruleTS.oldAux a b 0) y ys := by
      simpa [Rule.oldAux, ruleTS, treeSig] using h.middle.shape
    have oldZ : RegionShape N (ruleTS.oldAux a b 1) z zs := by
      simpa [Rule.oldAux, ruleTS, treeSig] using h.argument.shape
    have newX := oldX.reconnect_frame (k := 1) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ (List.mem_append_left _ hm)))
      (by decide) (by decide)
    have newY := oldY.reconnect_frame (k := 2) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_left _ (List.mem_append_right _ hm)))
      (by decide) (by decide)
    have newZ := oldZ.reconnect_frame (k := 0) (j := 0) hw hwr hen
      (fun c hm => apart c (List.mem_append_right _ hm)) (by decide) (by decide)
    have dup : (fire N ruleTS a b).agents (Name.made a b 0) = some .D :=
      fire_agents_created N ruleTS a b 0
    have appK (i : Nat) (hi : 1 ≤ i ∧ i < 4) :
        (fire N ruleTS a b).agents (Name.made a b i) = some .A := by
      have ei : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases ei with rfl | rfl | rfl <;> exact fire_agents_created N ruleTS a b _
    have appAway (i : Nat) (hi : 1 ≤ i ∧ i < 4) : Name.made a b i ∉ Name.made a b 0 :: zs := by
      simp only [List.mem_cons, not_or]
      exact ⟨by intro he; have := Name.made.inj he; omega,
        h.argument.shape.fresh_not_mem hw hpa i⟩
    have xyAway : ∀ c ∈ xs ++ ys, c ∉ Name.made a b 0 :: zs := by
      intro c hm
      simp only [List.mem_cons, not_or]
      refine ⟨?_, fun hz => (List.nodup_append.mp nd.2.2.2).2.2 c hm c hz rfl⟩
      intro he
      exact fresh 0 (List.mem_append_left _ (he ▸ hm))
    have link₀ : (fire N ruleTS a b).wire (.auxiliary (Name.made a b 1) 0) =
        some (.auxiliary (Name.made a b 0) 0) :=
      fire_cell_to_cell hw hwr hpa (j := 1) (i := 1) (by decide)
    have link₁ : (fire N ruleTS a b).wire (.auxiliary (Name.made a b 2) 0) =
        some (.auxiliary (Name.made a b 0) 1) :=
      fire_cell_to_cell hw hwr hpa (j := 1) (i := 2) (by decide)
    obtain ⟨C, zs₀, zs₁, hsCopy, regZ₀, regZ₁, ndZ, hcCopy⟩ := copy_local
      (fire N ruleTS a b) (Name.made a b 0) z zs
      (.auxiliary (Name.made a b 1) 0) (.auxiliary (Name.made a b 2) 0) wfM dup
      (newZ.at_consumer h.argument.distinct dup rfl rfl)
      (List.nodup_cons.mpr ⟨h.argument.shape.fresh_not_mem hw hpa 0, h.argument.distinct⟩)
      (by simp) link₀ link₁ (by
        intro c hm
        constructor <;> intro he
        · exact appAway 1 (by omega) ((Option.some.inj he) ▸ hm)
        · exact appAway 2 (by omega) ((Option.some.inj he) ▸ hm))
    have appC (i : Nat) (hi : 1 ≤ i ∧ i < 4) :=
      hcCopy.preserve_agent (appK i hi) (appAway i hi)
    have frameX := newX.frame_change hcCopy
      (fun c hm => xyAway c (List.mem_append_left _ hm)) (by
        intro c hm he; exact appAway 1 (by omega) ((Option.some.inj he) ▸ hm))
    have frameY := newY.frame_change hcCopy
      (fun c hm => xyAway c (List.mem_append_right _ hm)) (by
        intro c hm he; exact appAway 2 (by omega) ((Option.some.inj he) ▸ hm))
    have linkX : C.wire (.principal (Name.made a b 3)) = some (.auxiliary (Name.made a b 1) 1) :=
      hcCopy.wires _ _ (fire_cell_to_cell hw hwr hpa (j := 0) (i := 2) (by decide))
        (by intro c hm he; exact appAway 3 (by omega) ((Option.some.inj he) ▸ hm))
        (by intro c hm he; exact appAway 1 (by omega) ((Option.some.inj he) ▸ hm))
    have linkY : C.wire (.auxiliary (Name.made a b 3) 0) = some (.auxiliary (Name.made a b 2) 1) :=
      hcCopy.wires _ _ (fire_cell_to_cell hw hwr hpa (j := 1) (i := 2) (by decide))
        (by intro c hm he; exact appAway 3 (by omega) ((Option.some.inj he) ▸ hm))
        (by intro c hm he; exact appAway 2 (by omega) ((Option.some.inj he) ▸ hm))
    have oldQ : N.wire (ruleTS.oldAux a b 2) = some q := by
      simpa [Rule.oldAux, ruleTS, treeSig] using hw.wiring.reverse h.result
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨h.external a (by simp), h.external b (by simp)⟩
    have qAwayCopy : ∀ c ∈ Name.made a b 0 :: zs, q.owner ≠ some c := by
      intro c hm
      rcases List.mem_cons.mp hm with he | hm
      · subst c; exact owner_not_created hw hpa (by rw [h.result]; rfl) 0
      · exact h.external c (by simp [hm])
    have result : C.wire q = some (.auxiliary (Name.made a b 3) 1) :=
      hcCopy.wires _ _ (fire_boundary_to_cell hw hwr hen (i := 2) (k := 3) (j := 2)
        (by decide) oldQ (by decide) qAway) qAwayCopy (by
          intro c hm he; exact appAway 3 (by omega) ((Option.some.inj he) ▸ hm))
    have ndXY : (xs ++ ys).Nodup := (List.nodup_append.mp nd.2.2.2).1
    have appFresh (i : Nat) : Name.made a b i ∉ xs ++ ys :=
      fun hm => fresh i (List.mem_append_left _ hm)
    have ndKept : ([Name.made a b 3, Name.made a b 1, Name.made a b 2] ++ (xs ++ ys)).Nodup := by
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨by simp, by simp, appFresh 3⟩, ⟨⟨by simp, appFresh 1⟩,
        ⟨appFresh 2, ndXY⟩⟩⟩
    have keptAway : ∀ c ∈ [Name.made a b 3, Name.made a b 1, Name.made a b 2] ++ (xs ++ ys),
        c ∉ Name.made a b 0 :: zs := by
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact appAway 3 (by omega)
        · exact appAway 1 (by omega)
        · exact appAway 2 (by omega)
      · exact xyAway c hm
    have keptPresent : ∀ c ∈ [Name.made a b 3, Name.made a b 1, Name.made a b 2] ++ (xs ++ ys),
        ((fire N ruleTS a b).agents c).isSome := by
      intro c hm
      rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · rw [appK 3 (by omega)]; rfl
        · rw [appK 1 (by omega)]; rfl
        · rw [appK 2 (by omega)]; rfl
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨k, hk, _⟩ := newX.producers c hm
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newY.producers c hm
          rw [hk]; rfl
    have ndCopy := hcCopy.nodup_kept ndZ ndKept keptPresent keptAway
    have shape : CircuitShape C q
        (.app (.app (.value x) (.value z)) (.app (.value y) (.value z)))
        (Name.made a b 3 :: ((Name.made a b 1 :: (xs ++ zs₀)) ++ (Name.made a b 2 :: (ys ++ zs₁)))) :=
      .app result (appC 3 (by omega))
        (.app linkX (appC 1 (by omega)) (.value frameX) (.value regZ₀.shape))
        (.app linkY (appC 2 (by omega)) (.value frameY) (.value regZ₁.shape))
    have perm : (Name.made a b 3 :: ((Name.made a b 1 :: (xs ++ zs₀)) ++
        (Name.made a b 2 :: (ys ++ zs₁)))).Perm
        (([Name.made a b 3, Name.made a b 1, Name.made a b 2] ++ (xs ++ ys)) ++ (zs₀ ++ zs₁)) := by
      apply List.perm_iff_count.mpr
      intro c
      simp only [List.count_cons, List.count_append, List.count_nil]
      omega
    have hcCopyKept := hcCopy.keep (kept := [Name.made a b 3, Name.made a b 1, Name.made a b 2] ++ (xs ++ ys))
      (by
        intro c hm
        rw [hcCopy.agents c (keptAway c hm) (hcCopy.disjoint_after (keptPresent c hm) (keptAway c hm))]
        exact keptPresent c hm)
    have hcCopyFull : LocalChange (fire N ruleTS a b) C
        ([Name.made a b 0, Name.made a b 1, Name.made a b 2, Name.made a b 3] ++ ((xs ++ ys) ++ zs))
        (Name.made a b 3 :: ((Name.made a b 1 :: (xs ++ zs₀)) ++ (Name.made a b 2 :: (ys ++ zs₁)))) := by
      apply hcCopyKept.congr <;> intro c <;>
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_assoc, or_left_comm, or_comm, false_or]
    have loops : (fire N ruleTS a b).loops = N.loops := by
      apply fire_no_loops_external hw hwr hen rfl
      intro i hi
      have ei : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by change i < 4 at hi; omega
      rcases ei with rfl | rfl | rfl | rfl
      · obtain ⟨c, hc, hm⟩ := oldY.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ (List.mem_append_right _ hm))⟩
      · obtain ⟨c, hc, hm⟩ := oldZ.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hm)⟩
      · exact ⟨q, oldQ, qAway⟩
      · obtain ⟨c, hc, hm⟩ := oldX.root_exists
        exact ⟨.principal c, hc, by
          simpa [Port.owner, not_or] using apart c (List.mem_append_left _ (List.mem_append_left _ hm))⟩
    have hcHead : LocalChange N (fire N ruleTS a b) (a :: b :: ((xs ++ ys) ++ zs))
        ([Name.made a b 0, Name.made a b 1, Name.made a b 2, Name.made a b 3] ++ ((xs ++ ys) ++ zs)) :=
      (fire_localChange hw hwr hen loops).keep (by
        intro c hm
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · obtain ⟨k, hk, _⟩ := newX.producers c hm
            rw [hk]; rfl
          · obtain ⟨k, hk, _⟩ := newY.producers c hm
            rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newZ.producers c hm
          rw [hk]; rfl)
    have total := hcHead.trans hcCopyFull hw
    have plan : EvalPlanN
        (.app (.app (.value x) (.value z)) (.app (.value y) (.value z))) v
        ((0 + 0 + n₁) + (0 + 0 + n₂) + n₃) :=
      .app (.app (.value x) (.value z) h₁) (.app (.value y) (.value z) h₂) h₃
    obtain ⟨G, vs, hs, regV, hcV⟩ := eval_circuit_local_n plan C q _
      (hsCopy.wf eagerTable_wellFormed wfM)
      ⟨shape, perm.nodup_iff.mpr ndCopy,
        total.external_owner hw (by rw [h.result]; rfl) (by
          intro c hm; exact h.external c (by simpa only [List.cons_append] using hm))⟩
    refine ⟨G, vs,
      ((Ars.Run.single (hen.step (by decide))).trans hsCopy).trans hs, regV, ?_⟩
    simpa only [List.cons_append] using total.trans hcV hw


end TreeCalculus.Ix.TC.Cost
