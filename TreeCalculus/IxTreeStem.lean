/-
# Eager soundness for application of a stem

**`apply_stem_local`** simulates `Tree.Eval.stem` in an arbitrary well-formed
context: one interaction builds a fork over the two retained constructor
regions, with exact support replacement and unchanged loops.
**`stem_sound`** gives a one-step finishing run for `compile (stem u) x`, for
all trees u and x, with correct readback and no garbage.

Not proved here. Fork application, recursive triage, and S are assembled
from separate local simulations in `IxTreeApplication`. Unconditional compiled
soundness and its every-run consequences are in `IxTreeEager`.
-/
import TreeCalculus.IxTreeLocal

namespace TreeCalculus.Ix.TC

/-- Context-general simulation of the stem constructor application clause. -/
theorem apply_stem_local (N : Net treeSig) (a : Name) (u x : Tree)
    (fs xs : List Name) (q : Port) (hwf : WF N) (ha : N.agents a = some .A)
    (hf : Region N (.principal a) (.stem u) fs)
    (hx : Region N (.auxiliary a 0) x xs)
    (hnd : (a :: (fs ++ xs)).Nodup) (hq : N.wire q = some (.auxiliary a 1))
    (hout : ∀ c ∈ a :: (fs ++ xs), q.owner ≠ some c) :
    ∃ G vs, Steps eagerTable N 1 G ∧ Region G q (.fork u x) vs ∧
      LocalChange N G (a :: (fs ++ xs)) vs := by
  cases hf.shape with
  | @stem p b t us hop hb hu =>
    have hpa : (N.agents a).isSome := by rw [ha]; rfl
    have hen : Enabled N ruleAS a b := ⟨ha, hb, hop, .inl (by decide)⟩
    have hwr : ruleAS.WellFormed := eagerTable_wellFormed ruleAS (by decide)
    have hnd' : a ≠ b ∧ a ∉ us ++ xs ∧ b ∉ us ++ xs ∧ (us ++ xs).Nodup := by
      simpa only [List.cons_append, List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnd
    have apart : ∀ c ∈ us ++ xs, c ≠ a ∧ c ≠ b := by
      intro c hc
      exact ⟨fun he => hnd'.2.1 (he ▸ hc), fun he => hnd'.2.2.1 (he ▸ hc)⟩
    have qAway : ¬ (q.owner = some a ∨ q.owner = some b) :=
      not_or.mpr ⟨hout a (by simp), hout b (by simp)⟩
    have old₁ : N.wire (ruleAS.oldAux a b 1) = some q := by
      simpa [Rule.oldAux, ruleAS, treeSig] using hwf.wiring.reverse hq
    have outWire := fire_boundary_to_cell hwf hwr hen (i := 1) (k := 0) (j := 0)
      (by decide) old₁ (by decide) qAway
    have newU : RegionShape (fire N ruleAS a b) (.auxiliary (.made a b 0) 0) u us := by
      have oldU : RegionShape N (ruleAS.oldAux a b 2) u us := by
        simpa [Rule.oldAux, ruleAS, treeSig] using hu
      exact oldU.reconnect_frame (k := 0) (j := 1) hwf hwr hen
        (fun c hc => apart c (List.mem_append_left _ hc)) (by decide) (by decide)
    have newX : RegionShape (fire N ruleAS a b) (.auxiliary (.made a b 0) 1) x xs := by
      have oldX : RegionShape N (ruleAS.oldAux a b 0) x xs := by
        simpa [Rule.oldAux, ruleAS, treeSig] using hx.shape
      exact oldX.reconnect_frame (k := 0) (j := 2) hwf hwr hen
        (fun c hc => apart c (List.mem_append_right _ hc)) (by decide) (by decide)
    have loopEq : (fire N ruleAS a b).loops = N.loops := by
      apply fire_no_loops hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases hi' with rfl | rfl | rfl
        · obtain ⟨c, hc, hcm⟩ := hx.shape.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Rule.oldAux, ruleAS, treeSig] using hc
          · simpa [Port.owner, not_or] using apart c (List.mem_append_right _ hcm)
        · exact ⟨q, old₁, qAway⟩
        · obtain ⟨c, hc, hcm⟩ := hu.root_exists
          refine ⟨.principal c, ?_, ?_⟩
          · simpa [Rule.oldAux, ruleAS, treeSig] using hc
          · simpa [Port.owner, not_or] using apart c (List.mem_append_left _ hcm)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by change i < 3 at hi; omega
        rcases hi' with rfl | rfl | rfl
        · exact ⟨0, 2, by decide⟩
        · exact ⟨0, 0, by decide⟩
        · exact ⟨0, 1, by decide⟩
    refine ⟨fire N ruleAS a b, .made a b 0 :: (us ++ xs),
      .step (hen.step (by decide)) (.refl _), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact .fork outWire (fire_agents_created N ruleAS a b 0) newU newX
    · refine List.nodup_cons.mpr ⟨?_, hnd'.2.2.2⟩
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hu.fresh_not_mem hwf hpa 0 hm
      · exact hx.shape.fresh_not_mem hwf hpa 0 hm
    · intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · subst c
        exact owner_not_created hwf hpa (by rw [hq]; rfl) 0
      · exact hout c (by simpa only [List.cons_append, List.mem_cons] using Or.inr (Or.inr ht))
    · have hl := (fire_localChange hwf hwr hen loopEq).keep (kept := us ++ xs) (by
        intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · obtain ⟨k, hk, _⟩ := newU.producers c hc
          rw [hk]; rfl
        · obtain ⟨k, hk, _⟩ := newX.producers c hc
          rw [hk]; rfl)
      have heNames : createdNames ruleAS a b = [.made a b 0] := rfl
      rw [heNames] at hl
      exact hl

/-- Compiled stem application finishes in one interaction for arbitrary trees. -/
theorem stem_sound (u x : Tree) :
    ∃ G, Steps eagerTable (compile (.stem u) x) 1 G ∧ Normal eagerTable G ∧
      Output G (.fork u x) ∧
      readback G (treeDepth (.fork u x) + 1) (.free 0) = some (.fork u x) := by
  obtain ⟨hf, hx, hn⟩ := compile_regions (.stem u) x
  obtain ⟨G, vs, hr, hv, hc⟩ := apply_stem_local (compile (.stem u) x) (.base 0) u x
    (ofTreeNames (.stem u) 1) (ofTreeNames x (1 + (ofTree (.stem u)).kinds.length)) (.free 0)
    (compile_wf (.stem u) x) (compile_application (.stem u) x) hf hx hn
    (compile_result_wire (.stem u) x) (by intro c _; simp [Port.owner])
  have ho := output_of_exact_replacement (compile_agents (.stem u) x) hv hc rfl
  exact ⟨G, hr, output_normal ho, ho, output_readback ho _ (by omega)⟩

end TreeCalculus.Ix.TC
