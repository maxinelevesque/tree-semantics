/-
# Eager soundness for application of a leaf

**`apply_leaf_local`** simulates `Tree.Eval.leaf` in an arbitrary well-formed
context: one interaction builds a stem over the unchanged argument region,
with exact agent replacement, preserved external wires, and no added loops.
**`leaf_sound`** specializes this to `compile leaf x` for every input tree x,
giving a one-step normal result, correct readback, and no garbage.

Not proved here. Stem and fork application use separate local simulations.
Their assembly, including recursive triage and S, is in `IxTreeApplication`;
the unconditional compiled soundness theorem is in `IxTreeEager`.
-/
import TreeCalculus.IxTreeLocal

namespace TreeCalculus.Ix.TC

/-- Local leaf application, in the same form as the leaf clause of
`LocalApplicationSoundness`. It works with arbitrary context and names. -/
theorem apply_leaf_local (N : Net treeSig) (a : Name) (x : Tree)
    (fs xs : List Name) (q : Port) (hwf : WF N) (ha : N.agents a = some .A)
    (hf : Region N (.principal a) .leaf fs)
    (hx : Region N (.auxiliary a 0) x xs)
    (hnd : (a :: (fs ++ xs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) :
    ∃ G vs, Steps eagerTable N 1 G ∧ Region G q (.stem x) vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs := by
  cases hf.shape with
  | @leaf p b hop hb =>
    have hpa : (N.agents a).isSome := by rw [ha]; rfl
    have hen : Enabled N ruleAL a b := ⟨ha, hb, hop, .inl (by decide)⟩
    have hwr : ruleAL.WellFormed := eagerTable_wellFormed ruleAL (by decide)
    have hfw := fire_wf hwf hwr ha hb hop
    have hnd' : a ≠ b ∧ a ∉ xs ∧ b ∉ xs ∧ xs.Nodup := by
      simpa only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have apart : ∀ c ∈ xs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => hnd'.2.1 (he ▸ hc), fun he => hnd'.2.2.1 (he ▸ hc)⟩
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have old₁ : N.wire (ruleAL.oldAux a b 1) = some q := by
      simpa [Rule.oldAux, ruleAL, treeSig] using hwf.wiring.reverse hq
    have outWire := fire_boundary_to_cell hwf hwr hen (i := 1) (k := 0) (j := 0)
      (by decide) old₁ (by decide) qAway
    have newX : RegionShape (fire N ruleAL a b) (.auxiliary (.made a b 0) 0) x xs := by
      apply hx.shape.frame_retarget hwf hwr hpa apart
      intro c hc
      have hca := apart c (hx.shape.root_mem hc)
      have cAway : ¬ ((Port.principal c).owner = some a ∨ (Port.principal c).owner = some b) := by
        simpa [Port.owner, not_or] using hca
      have old₀ : N.wire (ruleAL.oldAux a b 0) = some (.principal c) := by
        simpa [Rule.oldAux, ruleAL, treeSig] using hc
      exact hfw.wiring.reverse (fire_boundary_to_cell hwf hwr hen
        (i := 0) (k := 0) (j := 1) (by decide) old₀ (by decide) cAway)
    have loopEq : (fire N ruleAL a b).loops = N.loops := by
      apply fire_no_loops hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · obtain ⟨c, hc, hcm⟩ := hx.shape.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Rule.oldAux, ruleAL, treeSig] using hc
          · simpa [Port.owner, not_or] using apart c hcm
        · exact ⟨q, old₁, qAway⟩
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨0, 1, by decide⟩
        · exact ⟨0, 0, by decide⟩
    refine ⟨fire N ruleAL a b, .made a b 0 :: xs,
      .step (hen.step (by decide)) (.refl _), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact .stem outWire (fire_agents_created N ruleAL a b 0) newX
    · exact List.nodup_cons.mpr ⟨hx.shape.fresh_not_mem hwf hpa 0, hx.distinct⟩
    · intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact owner_not_created hwf hpa (by rw [hq]; rfl) 0
      · exact hout c (by simp [ht])
    · have hl := (fire_localChange hwf hwr hen loopEq).keep (kept := xs) (by
        intro c hc
        obtain ⟨k, hk, _⟩ := newX.producers c hc
        rw [hk]
        rfl)
      have heNames : createdNames ruleAL a b = [.made a b 0] := rfl
      rw [heNames] at hl
      exact hl

/-- Every compiled application of a leaf finishes in one interaction, for an
arbitrary tree argument, with the correct value and no scalar or agent garbage. -/
theorem leaf_sound (x : Tree) :
    ∃ G, Steps eagerTable (compile .leaf x) 1 G ∧ Normal eagerTable G ∧
      Output G (.stem x) ∧ readback G (treeDepth x + 2) (.free 0) = some (.stem x) := by
  obtain ⟨hf, hx, hn⟩ := compile_regions .leaf x
  obtain ⟨G, vs, hr, hv, hc⟩ := apply_leaf_local (compile .leaf x) (.base 0) x
    (ofTreeNames .leaf 1) (ofTreeNames x (1 + (ofTree .leaf).kinds.length)) (.free 0)
    (compile_wf .leaf x) (compile_application .leaf x) hf hx hn (compile_result_wire .leaf x)
    (by intro c _; simp [Port.owner])
  have ho := output_of_exact_replacement (compile_agents .leaf x) hv hc rfl
  exact ⟨G, hr, output_normal ho, ho, output_readback ho _ (by simp [treeDepth])⟩

end TreeCalculus.Ix.TC
