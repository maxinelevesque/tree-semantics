/-
# Evaluator fuel bounded by completed interaction work

**`TreeBound`** combines a successful tree-fuel threshold with a completed
local simulation whose length is at least that threshold. **`eval_tree_bound`**
constructs it for every strict evaluation. The proof uses only lower bounds:
one dispatch for each recursive layer and additive circuit work.

Not proved here. The bounds deliberately overcount evaluator depth and are
not a formula for the exact interaction cost.
-/
import TreeCalculus.IxTreeAdequateMin

namespace TreeCalculus.Ix.TC.Adequate

/-- A fuel threshold that is both sufficient and paid for by local interactions. -/
def TreeBound (f x v : Tree) : Prop :=
  ∃ w, 1 ≤ w ∧ (∀ k, w ≤ k → Tree.ap k f x = some v) ∧ ApplyAtLeast w f x v

/-- Every evaluation has a positive fuel threshold paid for by its net run. -/
theorem eval_tree_bound {f x v : Tree} (he : Tree.Eval f x v) : TreeBound f x v := by
  induction he with
  | leaf z =>
    refine ⟨1, Nat.le_refl 1, ?_, applyAt_least_one (eval_apply_local (.leaf z))⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | stem u z =>
    refine ⟨1, Nat.le_refl 1, ?_, applyAt_least_one (eval_apply_local (.stem u z))⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | k y z =>
    refine ⟨1, Nat.le_refl 1, ?_, applyAt_least_one (eval_apply_local (.k y z))⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | @s x y z xz yz v _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨w₁, _, fuel₁, app₁⟩ := ih₁
    obtain ⟨w₂, _, fuel₂, app₂⟩ := ih₂
    obtain ⟨w₃, _, fuel₃, app₃⟩ := ih₃
    refine ⟨2 + (w₁ + w₂ + w₃), by omega, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        have h₁ := fuel₁ k (by omega)
        have h₂ := fuel₂ k (by omega)
        have h₃ := fuel₃ k (by omega)
        simpa only [Tree.ap, h₁, h₂] using h₃
    · intro N a fs zs q hw ha hf hz hn hq hout
      obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
        apply_fork_dispatch N a (.stem x) y z fs zs q hw ha hf hz hn hq hout
      obtain ⟨j, D, ds, hj, ht, hd, hcd⟩ := s_continuation x y z C c us ys zs q hi
      have plan : MinPlan
          (.app (.app (.value x) (.value z)) (.app (.value y) (.value z))) v
          (w₁ + w₂ + w₃) := by
        simpa only [Nat.zero_add] using
          (MinPlan.app (MinPlan.app (.value x) (.value z) app₁)
            (MinPlan.app (.value y) (.value z) app₂) app₃)
      obtain ⟨n, G, vs, hb, hsV, hv, hcV⟩ := eval_circuit_min plan D q ds
        (ht.wf eagerTable_wellFormed hi.wf) hd
      exact ⟨1 + j + n, G, vs, by omega, (hs.trans ht).trans hsV, hv,
        (hc.trans hcd hw).trans hcV hw⟩
  | tleaf w x y =>
    refine ⟨1, Nat.le_refl 1, ?_, applyAt_least_one (eval_apply_local (.tleaf w x y))⟩
    intro k hk
    cases k with
    | zero => omega
    | succ k => rfl
  | @tstem w x y u v _ ih =>
    obtain ⟨d, _, fuel, app⟩ := ih
    refine ⟨3 + d, by omega, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ k => exact fuel k (by omega)
    · intro N a fs zs q hw ha hf hz hn hq hout
      obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
        apply_fork_dispatch N a (.fork w x) y (.stem u) fs zs q hw ha hf hz hn hq hout
      obtain ⟨D, e, ws, xs, ht, hd, hcd⟩ :=
        triage_fork_dispatch C c w x y (.stem u) us ys zs q hi
      obtain ⟨j, E, es, hj, hu, hE, hcE⟩ := select_stem_continuation w x y u D e ws xs ys zs q hd
      have plan : MinPlan (.app (.value x) (.value u)) v d := by
        simpa only [Nat.zero_add] using MinPlan.app (.value x) (.value u) app
      obtain ⟨n, G, vs, hb, hsV, hv, hcV⟩ := eval_circuit_min plan E q es
        (hu.wf eagerTable_wellFormed hd.wf) hE
      exact ⟨1 + 1 + j + n, G, vs, by omega, ((hs.trans ht).trans hu).trans hsV, hv,
        ((hc.trans hcd hw).trans hcE hw).trans hcV hw⟩
  | @tfork w x y u v yu r _ _ ih₁ ih₂ =>
    obtain ⟨d₁, _, fuel₁, app₁⟩ := ih₁
    obtain ⟨d₂, _, fuel₂, app₂⟩ := ih₂
    refine ⟨3 + (d₁ + d₂), by omega, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => omega
      | succ k =>
        have h₁ := fuel₁ k (by omega)
        have h₂ := fuel₂ k (by omega)
        simpa only [Tree.ap, h₁] using h₂
    · intro N a fs zs q hw ha hf hz hn hq hout
      obtain ⟨C, c, us, ys, hs, hi, hc⟩ :=
        apply_fork_dispatch N a (.fork w x) y (.fork u v) fs zs q hw ha hf hz hn hq hout
      obtain ⟨D, e, ws, xs, ht, hd, hcd⟩ :=
        triage_fork_dispatch C c w x y (.fork u v) us ys zs q hi
      obtain ⟨j, E, es, hj, hu, hE, hcE⟩ := select_fork_continuation w x y u v D e ws xs ys zs q hd
      have plan : MinPlan (.app (.app (.value y) (.value u)) (.value v)) r (d₁ + d₂) := by
        simpa only [Nat.zero_add, Nat.add_zero] using
          MinPlan.app (MinPlan.app (.value y) (.value u) app₁) (.value v) app₂
      obtain ⟨n, G, vs, hb, hsV, hv, hcV⟩ := eval_circuit_min plan E q es
        (hu.wf eagerTable_wellFormed hd.wf) hE
      exact ⟨1 + 1 + j + n, G, vs, by omega, ((hs.trans ht).trans hu).trans hsV, hv,
        ((hc.trans hcd hw).trans hcE hw).trans hcV hw⟩

end TreeCalculus.Ix.TC.Adequate
