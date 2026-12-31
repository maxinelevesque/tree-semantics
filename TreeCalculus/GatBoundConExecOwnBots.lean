/-
# Closed FairBot over the separately identified own checker

**`gbe14OwnF_coop_iff`** identifies actual cooperation with the new own
checker's bounded provability. **`gbe14OwnF_defC`** gives a cheap checked
object cooperation clause by reading its composition code, using inherited
S-step evaluation rules; it never pays for own reflection or runs a search.

Not proved here. Own-system PrudentBot, object defection clauses, modal
self/mutual Löb and the sixteen-cell table remain further obligations.
-/
import TreeCalculus.GatBoundConExecOwnModal

namespace TreeCalculus
namespace Gat

/-- Adapt the old query-builder shape to the own search's grade/sentence pair. -/
def gbe14OwnBotSearchT : Tree := gfbComp gbe14OwnSearchT Tree.sndT

theorem gbe14OwnBotSearch_eval (k : Nat) (φ r : Tree) :
    Tree.Eval gbe14OwnBotSearchT (gfbQuery .leaf k φ) r ↔
      Tree.Eval gbe14OwnSearchT (.fork (gpwN k) φ) r := by
  have hq := (gfbSnd_run (gfbQuery .leaf k φ)).eval
  constructor
  · intro h
    obtain ⟨q,hq',hr⟩ := gfbComp_inv h
    have he := Tree.Eval.det hq' hq
    subst he
    exact hr
  · exact gfbComp_eval hq

def gbe14OwnF (k : Nat) : Tree := gfbFOf gbe14OwnBotSearchT .leaf k

theorem gbe14OwnF_eval (k : Nat) (Y r : Tree) :
    Tree.Eval (gbe14OwnF k) Y r ↔
      Tree.Eval gbe14OwnSearchT (.fork (gpwN k) (gpwEv Y (gbe14OwnF k) Tree.tt)) r := by
  have hq := (gfbQ_run gbe14OwnBotSearchT .leaf k Y).eval
  constructor
  · intro h
    obtain ⟨q,hq',hr⟩ := gfbComp_inv h
    have he := Tree.Eval.det hq' hq
    subst he
    exact (gbe14OwnBotSearch_eval _ _ _).1 hr
  · intro h
    exact gfbComp_eval hq ((gbe14OwnBotSearch_eval _ _ _).2 h)

theorem gbe14OwnF_coop_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14OwnF k) Y Tree.tt ↔
      gbe14OwnPrv gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt) := by
  rw [gbe14OwnF_eval,gbe14OwnSearch_tt,gpwVal_N]

theorem gbe14OwnF_defect_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14OwnF k) Y Tree.ff ↔
      ¬ gbe14OwnPrv gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt) := by
  rw [gbe14OwnF_eval,gbe14OwnSearch_ff,gpwVal_N]

theorem gbe14OwnF_total (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14OwnF k) Y Tree.tt ∨ Tree.Eval (gbe14OwnF k) Y Tree.ff := by
  have h := gbe14OwnSearch_total (.fork (gpwN k) (gpwEv Y (gbe14OwnF k) Tree.tt))
  exact h.imp (gbe14OwnF_eval _ _ _ |>.2) (gbe14OwnF_eval _ _ _ |>.2)

theorem gbe14OwnF_unexploitable (k : Nat) (Y : Tree)
    (h : Tree.Eval (gbe14OwnF k) Y Tree.tt) : Tree.Eval Y (gbe14OwnF k) Tree.tt :=
  Tree.eval_iff_ap.2 (gbe14OwnSound ((gbe14OwnF_coop_iff _ _).1 h))

theorem gbe14OwnF_DB (k : Nat) : Tree.Eval (gbe14OwnF k) gfbDB Tree.ff := by
  apply (gbe14OwnF_defect_iff _ _).2
  intro h
  have he := Tree.Eval.det (Tree.eval_iff_ap.2 (gbe14OwnSound h)) (Tree.Eval.k Tree.ff (gbe14OwnF k))
  cases he

/-- The adapter's own R1 is just code composition under its literal evaluation hypothesis. -/
theorem gbe14OwnBot_R1 (k : Nat) (φ : Tree) :
    gpwPrv gpbAx (500 * (gbe14OwnSearchT.size + (gpwN k).size + φ.size) + 100000)
      (gpwImp (gbe14OwnBox gbe14OwnSearchT k φ)
        (gpwEv gbe14OwnBotSearchT (gfbQuery .leaf k φ) Tree.tt)) := by
  let H := gbe14OwnBox gbe14OwnSearchT k φ
  let q := gfbQuery .leaf k φ
  have h1 := gpbRunH H (Tree.EvalC.k gbe14OwnSearchT q)
  have h2 := gpbRunH H (gfbSnd_run q)
  have h3 := gpbId gpbAx H
  have h := gpbSH h1 h2 h3
  refine gpwPrv_mono ?_ h
  simp only [H,q,gbe14OwnBox,gbe14OwnQ,gfbQuery,gfbSndC,gfbSnd,gpwEv,Tree.size,Tree.tt]
  have hcP : Tree.sndT.size ≤ 100 := by decide +kernel
  omega

/-- **A cheap actual object cooperation clause**, proved without own reflection. -/
theorem gbe14OwnF_defC (k : Nat) (Y : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (10000 * (gbe14OwnF k).size + 10000 * Y.size + 1000000)
      (gpwImp (gbe14OwnBox gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt))
        (gpwEv (gbe14OwnF k) Y Tree.tt)) := by
  let H := gbe14OwnBox gbe14OwnSearchT k (gpwEv Y (gbe14OwnF k) Tree.tt)
  have h1 := gpbRunH H (Tree.EvalC.k gbe14OwnBotSearchT Y)
  have h2 := gpbRunH H (gfbQ_run gbe14OwnBotSearchT .leaf k Y)
  have h3 := gbe14OwnBot_R1 k (gpwEv Y (gbe14OwnF k) Tree.tt)
  have h := gbe14OwnInclude (S := gbe14OwnSearchT) (gbsInclude (gpbSH h1 h2 h3))
  have hF := gfbFOf_size gbe14OwnBotSearchT .leaf k
  have hQ := gfbQ_size_ge gbe14OwnBotSearchT .leaf k
  have hN := gfbNQ_le gbe14OwnBotSearchT .leaf k
  refine gbe14OwnPrv_mono ?_ h
  simp only [H,gbe14OwnBox,gbe14OwnQ,gpwEv,gfbQuery,Tree.size,Tree.tt]
  have hS : gbe14OwnSearchT.size ≤ gbe14OwnBotSearchT.size := by
    simp only [gbe14OwnBotSearchT,gfbComp,Tree.size]
    omega
  change (gbe14OwnF k).size = _ at hF
  have hEq : (gfbFOf gbe14OwnBotSearchT .leaf k).size = (gbe14OwnF k).size := rfl
  omega

end Gat
end TreeCalculus
