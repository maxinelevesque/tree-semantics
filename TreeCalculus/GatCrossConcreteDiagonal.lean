/-
# An actual mutually diagonal pair naming two indexed search programs

**`gh14Mut_run`** computes the pair of literal diagonal sentences by actual
self-application. **`gh14Mut_left_run`** and **`gh14Mut_right_run`** compute
its projections. **`gh14Mut_directions`** constructs both checked object
directions `H₀ ↔ Box₀(k,H₁)` and `H₁ ↔ Box₁(l,H₀)` in their respective
schemes, including every code, numeral and run-certificate charge.

Not proved here. This is the mutually diagonal alternative, not a single
conjunction Henkin sentence or greatest-fixed-point common knowledge.
-/
import TreeCalculus.GatCrossConcreteModal

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gh14MutBody (S : Tree) (k l : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF
    (gfbEvE (.const (gbe14OwnComputedT (gh14SearchOf S false) (gpwN k)))
      (gpvMkF (gpvMkF (.const (.stem (.fork .leaf Tree.sndT))) (.var none)) (.var none)) (.const Tree.tt))
    (gfbEvE (.const (gbe14OwnComputedT (gh14SearchOf S true) (gpwN l)))
      (gpvMkF (gpvMkF (.const (.stem (.fork .leaf Tree.fstT))) (.var none)) (.var none)) (.const Tree.tt))

def gh14MutD (S : Tree) (k l : Nat) : Tree := Tree.Expr.lam gfbE0 (gh14MutBody S k l)

def gh14Mut0 (S : Tree) (k l : Nat) : Tree :=
  gbe14OwnComputedQ (gh14SearchOf S false) (gpwN k)
    (gfbComp Tree.sndT (gh14MutD S k l)) (gh14MutD S k l)

def gh14Mut1 (S : Tree) (k l : Nat) : Tree :=
  gbe14OwnComputedQ (gh14SearchOf S true) (gpwN l)
    (gfbComp Tree.fstT (gh14MutD S k l)) (gh14MutD S k l)

theorem gh14Mut_body (S : Tree) (k l : Nat) (v : Tree) :
    Tree.Expr.EvC (Tree.Expr.ext gfbE0 v) (gh14MutBody S k l)
      (.fork
        (gbe14OwnComputedQ (gh14SearchOf S false) (gpwN k) (gfbComp Tree.sndT v) v)
        (gbe14OwnComputedQ (gh14SearchOf S true) (gpwN l) (gfbComp Tree.fstT v) v)) 22 := by
  have hx := Tree.Expr.EvC.var (ρ := Tree.Expr.ext gfbE0 v) none
  exact gpvEvC_cast (gpvMkF_ev
    (gfbEvE_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev (gpvMkF_ev (Tree.Expr.EvC.const _) hx) hx) (Tree.Expr.EvC.const _))
    (gfbEvE_ev (Tree.Expr.EvC.const _)
      (gpvMkF_ev (gpvMkF_ev (Tree.Expr.EvC.const _) hx) hx) (Tree.Expr.EvC.const _))) (by omega)

/-- A finite, literal heterogeneous diagonal; no self-containing formula syntax. -/
theorem gh14Mut_run (S : Tree) (k l : Nat) :
    Tree.EvalC (gh14MutD S k l) (gh14MutD S k l)
      (.fork (gh14Mut0 S k l) (gh14Mut1 S k l)) 79 := by
  exact (Tree.Expr.lam_cost (gh14Mut_body S k l (gh14MutD S k l))).cast
    (by simp only [gh14MutBody,gfbEvE,gpvMkF,Tree.Expr.overhead])

theorem gh14Mut_left_run (S : Tree) (k l : Nat) :
    Tree.EvalC (gfbComp Tree.fstT (gh14MutD S k l)) (gh14MutD S k l) (gh14Mut0 S k l) 84 := by
  exact (Tree.EvalC.s (Tree.EvalC.k Tree.fstT (gh14MutD S k l)) (gh14Mut_run S k l)
    (gfbFst_run (.fork (gh14Mut0 S k l) (gh14Mut1 S k l)))).cast (by simp [gfbFstC])

theorem gh14Mut_right_run (S : Tree) (k l : Nat) :
    Tree.EvalC (gfbComp Tree.sndT (gh14MutD S k l)) (gh14MutD S k l) (gh14Mut1 S k l) 87 := by
  exact (Tree.EvalC.s (Tree.EvalC.k Tree.sndT (gh14MutD S k l)) (gh14Mut_run S k l)
    (gfbSnd_run (.fork (gh14Mut0 S k l) (gh14Mut1 S k l)))).cast (by simp [gfbSndC])

/-- Full, explicit prices of both object directions in both native schemes. -/
theorem gh14Mut_directions (S : Tree) (k l : Nat) :
    gh14Prv S false
      (87+(gpwN k).size+(gfbComp Tree.sndT (gh14MutD S k l)).size+(gh14MutD S k l).size+14)
      (gpwImp (gh14Box S false k (gh14Mut1 S k l)) (gh14Mut0 S k l)) ∧
    gh14Prv S false
      (87+(gpwN k).size+(gfbComp Tree.sndT (gh14MutD S k l)).size+(gh14MutD S k l).size+15)
      (gpwImp (gh14Mut0 S k l) (gh14Box S false k (gh14Mut1 S k l))) ∧
    gh14Prv S true
      (84+(gpwN l).size+(gfbComp Tree.fstT (gh14MutD S k l)).size+(gh14MutD S k l).size+14)
      (gpwImp (gh14Box S true l (gh14Mut0 S k l)) (gh14Mut1 S k l)) ∧
    gh14Prv S true
      (84+(gpwN l).size+(gfbComp Tree.fstT (gh14MutD S k l)).size+(gh14MutD S k l).size+15)
      (gpwImp (gh14Mut1 S k l) (gh14Box S true l (gh14Mut0 S k l))) :=
  ⟨gh14Core (gbe14OwnBc_fwd (gh14SearchOf S false) (gpwN k) (gh14Mut_right_run S k l)),
    gh14Core (gbe14OwnBc_bwd (gh14SearchOf S false) (gpwN k) (gh14Mut_right_run S k l)),
    gh14Core (gbe14OwnBc_fwd (gh14SearchOf S true) (gpwN l) (gh14Mut_left_run S k l)),
    gh14Core (gbe14OwnBc_bwd (gh14SearchOf S true) (gpwN l) (gh14Mut_left_run S k l))⟩

/-- A code-size bound before substituting any closed search program. -/
theorem gh14MutD_size (S : Tree) (k l : Nat) :
    (gh14MutD S k l).size≤1000*((gbe14OwnComputedT (gh14SearchOf S false) (gpwN k)).size
      +(gbe14OwnComputedT (gh14SearchOf S true) (gpwN l)).size+Tree.fstT.size+Tree.sndT.size+1) := by
  simp only [gh14MutD,gh14MutBody,gfbEvE,gpvMkF,Tree.Expr.lam,Tree.size,Tree.tt]
  omega

/-- The complete projected sentences include both occurrences of the diagonal code. -/
theorem gh14Mut_sizes (S : Tree) (k l : Nat) :
    (gh14Mut0 S k l).size=(gbe14OwnComputedT (gh14SearchOf S false) (gpwN k)).size
      +2*(gh14MutD S k l).size+Tree.sndT.size+12 ∧
    (gh14Mut1 S k l).size=(gbe14OwnComputedT (gh14SearchOf S true) (gpwN l)).size
      +2*(gh14MutD S k l).size+Tree.fstT.size+12 := by
  simp only [gh14Mut0,gh14Mut1,gbe14OwnComputedQ,gpwEv,gfbComp,Tree.size,Tree.tt]
  constructor <;> omega

end Gat
end TreeCalculus
