/-
# An explicit evaluator-then-search wrapper for computed own sentences

**`gbe14OwnComputed_eval`** proves that the wrapper first evaluates `f x`
and then supplies the resulting sentence to the literal search code `S`.
Its code is a composition of closed tree programs; it is not a quotation
abbreviation, and does not assume that `f x` terminates.

Not proved here. No adequacy or soundness of the parameter `S`, or modal
object rule, is assumed or concluded by this executable wrapper alone.
-/
import TreeCalculus.GatBoundConExec

namespace TreeCalculus
namespace Gat

def gbe14OwnApplyBody : Tree.Expr (Option Empty) :=
  .app (gfbFstE (.var none)) (gfbSndE (.var none))

def gbe14OwnApplyT : Tree := Tree.Expr.lam gfbE0 gbe14OwnApplyBody

/-- Directly evaluate the two trees supplied as the function and argument. -/
theorem gbe14OwnApply_eval (f x r : Tree) :
    Tree.Eval gbe14OwnApplyT (.fork f x) r ↔ Tree.Eval f x r := by
  have hf : Tree.Expr.Ev (Tree.Expr.ext gfbE0 (.fork f x)) (gfbFstE (.var none)) f :=
    (gfbFstE_ev (Tree.Expr.EvC.var none)).ev
  have hx : Tree.Expr.Ev (Tree.Expr.ext gfbE0 (.fork f x)) (gfbSndE (.var none)) x :=
    (gfbSndE_ev (Tree.Expr.EvC.var none)).ev
  constructor
  · intro h
    have he := Tree.Expr.lam_spec_conv h
    cases he with
    | app hf' hx' hr =>
      have ef := Tree.Expr.Ev.det hf' hf
      have ex := Tree.Expr.Ev.det hx' hx
      subst ef
      subst ex
      exact hr
  · intro h
    exact Tree.Expr.lam_spec (Tree.Expr.Ev.app hf hx h)

/-- Composition gives literal wrapper code linear in its search and grade data. -/
def gbe14OwnComputedT (S kN : Tree) : Tree :=
  gfbComp S (gfbComp (.stem kN) gbe14OwnApplyT)

def gbe14OwnComputedQ (S kN f x : Tree) : Tree :=
  gpwEv (gbe14OwnComputedT S kN) (.fork f x) Tree.tt

/-- **Evaluate the sentence, then search it**, exactly in both directions. -/
theorem gbe14OwnComputed_eval (S kN f x r : Tree) :
    Tree.Eval (gbe14OwnComputedT S kN) (.fork f x) r ↔
      ∃ φ, Tree.Eval f x φ ∧ Tree.Eval S (.fork kN φ) r := by
  constructor
  · intro h
    obtain ⟨q,hq,hS⟩ := gfbComp_inv h
    obtain ⟨φ,hφ,hk⟩ := gfbComp_inv hq
    have he := Tree.Eval.det hk (Tree.Eval.stem kN φ)
    subst he
    exact ⟨φ,(gbe14OwnApply_eval _ _ _).1 hφ,hS⟩
  · rintro ⟨φ,hφ,hS⟩
    exact gfbComp_eval
      (gfbComp_eval ((gbe14OwnApply_eval _ _ _).2 hφ) (Tree.Eval.stem kN φ)) hS

end Gat
end TreeCalculus
