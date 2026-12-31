/-
# Composing all strict LTC contractions into exact circuit plans

**`StrictCharges.plan`** proceeds by induction on the charged strict
derivation, using all nine contextual dispatches and compressing the normal
variables in the contracted RHS. **`StrictCharges.plan_exact`** gives the
explicit interaction count `size t - 1 + surcharge + copied + dropped`.
The source semantics is LTC V5 [disp], `disp-ic.md` §3.1.

Not proved here. This module builds plans; execution and every-order
termination are packaged separately. It makes no adequacy or unrestricted
normalization claim.
-/
import TreeCalculus.LtcNetSoundRules

namespace TreeCalculus.Ltc.Interaction

/-- A strict derivation yields an exact generic circuit plan [disp]. -/
theorem StrictCharges.plan {t v : Tm} {s c d q : Nat} (h : StrictCharges t v s c d q) :
    ∃ n, Ix.Region.Plan application table (rawSyntax t) (treeOf v) n ∧
      n + 1 = size t + q + c + d := by
  induction h with
  | node => exact ⟨0, .value .leaf, rfl⟩
  | @stem f x vx sf cf df qf sx cx dx qx hf hx ihf ihx =>
    obtain ⟨nf, pf, ef⟩ := ihf
    obtain ⟨nx, px, ex⟩ := ihx
    refine ⟨_, .app pf px (apply_leaf (treeOf vx)), ?_⟩
    simp only [size]
    omega
  | @fork f x a vx sf cf df qf sx cx dx qx hf hx ihf ihx =>
    obtain ⟨nf, pf, ef⟩ := ihf
    obtain ⟨nx, px, ex⟩ := ihx
    refine ⟨_, .app pf px (apply_stem (treeOf a) (treeOf vx)), ?_⟩
    simp only [size]
    omega
  | @contract f x a b vx rhs v r cr dr sf cf df qf sx cx dx qx sv cv dv qv
      hf hx hr hv ihf ihx ihv =>
    obtain ⟨nf, pf, ef⟩ := ihf
    obtain ⟨nx, px, ex⟩ := ihx
    obtain ⟨nv, pv, ev⟩ := ihv
    obtain ⟨σ, heF, heX, heR, heC, heD⟩ :=
      root_value_instance hr hf.strict.nf hx.strict.nf
    have expanded : Ix.Region.Plan application table
        (rawSyntax (r.rhs.inst (fun i => valueTerm (σ i)))) (treeOf v) nv := heR ▸ pv
    obtain ⟨nr, pr, er⟩ := compress_plan r.rhs σ expanded
    have happ := (rule_dispatch r σ).eval pr
    rw [← heF, ← heX] at happ
    refine ⟨_, .app pf px happ, ?_⟩
    have hs := Pattern.savings_size σ r.rhs
    rw [← heR] at hs
    have resource : resourceCost r σ = cr + dr := by
      unfold resourceCost
      rw [← heC, ← heD]
    simp only [size]
    rw [resource]
    omega

/-- Whole compilation cost is an explicit function of the strict charges [disp]. -/
theorem StrictCharges.plan_exact {t v : Tm} {s c d q : Nat}
    (h : StrictCharges t v s c d q) :
    Ix.Region.Plan application table (rawSyntax t) (treeOf v) (size t - 1 + q + c + d) := by
  obtain ⟨n, hp, he⟩ := h.plan
  have ht := size_pos t
  have hn : n = size t - 1 + q + c + d := by omega
  exact hn ▸ hp

end TreeCalculus.Ltc.Interaction
