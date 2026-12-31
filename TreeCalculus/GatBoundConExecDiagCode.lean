/-
# Literal diagonals for evaluation-shaped own boxes

**`gbe14OwnDiag_run`** proves a direct code fixed point: the diagonal
program applied to itself returns its literal diagonal sentence, in exactly
43 tree steps. The own search code is supplied as data and is not changed.

Not proved here. These code and size facts do not themselves assert the
object diagonal implications or a Löb theorem for the new checker.
-/
import TreeCalculus.GatBoundConExecCong

namespace TreeCalculus
namespace Gat

def gbe14OwnDiagBody (S : Tree) (a : Nat) (ψ : Tree) : Tree.Expr (Option Empty) :=
  gfbImpE (gfbEvE (.const (gbe14OwnComputedT S (gpwN a)))
    (gpvMkF (.var none) (.var none)) (.const Tree.tt)) (.const ψ)

def gbe14OwnDiagA (S : Tree) (a : Nat) (ψ : Tree) : Tree :=
  Tree.Expr.lam gfbE0 (gbe14OwnDiagBody S a ψ)

def gbe14OwnFix (S : Tree) (a : Nat) (ψ : Tree) : Tree :=
  gpwImp (gbe14OwnComputedQ S (gpwN a) (gbe14OwnDiagA S a ψ) (gbe14OwnDiagA S a ψ)) ψ

theorem gbe14OwnDiag_body (S : Tree) (a : Nat) (ψ v : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext gfbE0 v) (gbe14OwnDiagBody S a ψ)
      (gpwImp (gbe14OwnComputedQ S (gpwN a) v v) ψ) 12 := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext gfbE0 v) (.var none) v 0 := Tree.Expr.EvC.var none
  exact gpvEvC_cast (gfbImpE_ev
    (gfbEvE_ev (Tree.Expr.EvC.const _) (gpvMkF_ev hx hx) (Tree.Expr.EvC.const _))
    (Tree.Expr.EvC.const _)) (by omega)

/-- **The explicit literal diagonal computes its own sentence in 43 steps.** -/
theorem gbe14OwnDiag_run (S : Tree) (a : Nat) (ψ : Tree) :
    Tree.EvalC (gbe14OwnDiagA S a ψ) (gbe14OwnDiagA S a ψ) (gbe14OwnFix S a ψ) 43 :=
  Tree.EvalC.cast (Tree.Expr.lam_cost (gbe14OwnDiag_body S a ψ (gbe14OwnDiagA S a ψ)))
    (by simp [gbe14OwnDiagBody,gfbImpE,gfbEvE,gpvMkF,Tree.Expr.overhead])

theorem gbe14OwnComputed_size (S kN : Tree) :
    (gbe14OwnComputedT S kN).size = S.size + kN.size + gbe14OwnApplyT.size + 9 := by
  simp only [gbe14OwnComputedT,gfbComp,Tree.size]
  omega

theorem gbe14OwnDiagA_size (S : Tree) (a : Nat) (ψ : Tree) :
    (gbe14OwnDiagA S a ψ).size ≤ (gbe14OwnComputedT S (gpwN a)).size + ψ.size + 100 := by
  simp only [gbe14OwnDiagA,gbe14OwnDiagBody,gfbImpE,gfbEvE,gpvMkF,Tree.Expr.lam,Tree.size,Tree.tt]
  omega

theorem gbe14OwnFix_size (S : Tree) (a : Nat) (ψ : Tree) :
    (gbe14OwnFix S a ψ).size = (gbe14OwnComputedT S (gpwN a)).size
      + 2 * (gbe14OwnDiagA S a ψ).size + ψ.size + 11 := by
  simp only [gbe14OwnFix,gbe14OwnComputedQ,gpwEv,gpwImp,Tree.size,Tree.tt]
  omega

end Gat
end TreeCalculus
