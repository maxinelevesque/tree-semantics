/-
# Full-ground source-machine cost inversions

**`irs14AstEq_invC`** recovers both forced code arguments and their actual
AST projections at smaller tree cost. **`irs14NatThunk_invC`** recovers the
forced argument of a Nat operation. **`irs14FullModal_depth`** handles literal
modal jumps by descending the finite captured-code environment.

Not proved here. These inversions support reverse adequacy; they do not
assume it or imply full source-equation soundness.
-/
import TreeCalculus.IntRecSourceFullMachineTyping
import TreeCalculus.IntRecSourceMachineInverse

namespace TreeCalculus

open Tree
open Expr

theorem irs14FullClosForce_invC {a : irs14FullClos} {r : Tree} {n : Nat}
    (h : EvalC irs14Force (irs14FullClosTree a) r n) :
    ∃ k, (match a with
      | .mk M δ γ => EvalC (irs14FullC (irs14FullModalTree δ) M) (irs14FullOrdTree γ) r k) ∧
      k < n := by
  cases a with
  | mk M δ γ => exact irs14CbnForce_invC h

/-- Actual primitive execution contains both code forcings and AST projections. -/
theorem irs14AstEq_invC {a b r : Tree} {n : Nat}
    (h : EvalC (lam (ext ρ0 a) irs14AstEqBody) b r n) :
    ∃ c d ast ast' k l, EvalC irs14Force a c k ∧ EvalC irs14Force b d l ∧
      Eval fstT c ast ∧ Eval fstT d ast' ∧ k < n ∧ l < n ∧
      r = (if ast = ast' then tt else ff) := by
  classical
  obtain ⟨j, hj, hjn⟩ := irs14Lam_invC h
  change EvC _ (.app (.app (.const eqT)
    (.app (.const fstT) (.app (.const irs14Force) (.var (some none)))))
    (.app (.const fstT) (.app (.const irs14Force) (.var none)))) r j at hj
  cases hj with
  | app hf hb heq =>
    cases hf with
    | app hEq ha hp =>
      cases hEq
      cases ha with
      | app hFst hArg hAst =>
        cases hFst
        cases hArg with
        | app hForce hVar hA =>
          cases hForce; cases hVar
          cases hb with
          | app hFst hArg hAst' =>
            cases hFst
            cases hArg with
            | app hForce hVar hB =>
              cases hForce; cases hVar
              obtain ⟨p, hP, hspec⟩ := eqT_spec _
              cases hp.eval.det hP
              refine ⟨_, _, _, _, _, _, hA, hB, hAst.eval, hAst'.eval, by omega, by omega, ?_⟩
              split
              · next he => exact heq.eval.det ((hspec _).1 he)
              · next he => exact heq.eval.det ((hspec _).2 he)

/-- Nat primitives force their source argument at strictly smaller actual cost. -/
theorem irs14NatThunk_invC {op a r : Tree} {n : Nat}
    (h : EvalC (irs14NatThunk op) a r n) :
    ∃ v k, EvalC irs14Force a v k ∧ k < n ∧ Eval op v r := by
  obtain ⟨j, hj, hjn⟩ := irs14Lam_invC h
  change EvC _ (.app (.const op) (.app (.const irs14Force) (.var none))) r j at hj
  cases hj with
  | app hOp hArg hRes =>
    cases hOp
    cases hArg with
    | app hForce hVar hA =>
      cases hForce; cases hVar
      exact ⟨_, _, hA, by omega, hRes.eval⟩

mutual
def irs14FullCodeDepth : irs14FullCode → Nat
  | .mk _ δ => irs14FullModDepth δ
def irs14FullModDepth : irs14FullModEnv → Nat
  | .nil => 0
  | .cons c δ => max (irs14FullCodeDepth c + 1) (irs14FullModDepth δ)
end

/-- Modal lookup descends the finite code-environment structure. -/
theorem irs14FullModal_depth : ∀ {δ : irs14FullModEnv} {i : Nat} {M : irs14Tm} {δ' : irs14FullModEnv},
    irs14FullCodeAt δ i = some (.mk M δ') → irs14FullModDepth δ' < irs14FullModDepth δ
  | .nil, _, _, _, h => by cases h
  | .cons c δ, 0, M, δ', h => by
    cases h
    have := Nat.le_max_left (irs14FullCodeDepth (.mk M δ') + 1) (irs14FullModDepth δ)
    change irs14FullModDepth δ' < max (irs14FullModDepth δ' + 1) (irs14FullModDepth δ)
    change irs14FullModDepth δ' + 1 ≤ _ at this
    omega
  | .cons c δ, i + 1, M, δ', h => by
    have hlt := irs14FullModal_depth (δ := δ) h
    exact Nat.lt_of_lt_of_le hlt (Nat.le_max_right _ _)

end TreeCalculus
