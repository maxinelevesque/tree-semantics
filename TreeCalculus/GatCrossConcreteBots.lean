/-
# Closed FairBots that run their own literal indexed search

**`gh14Bot_coop_iff`** and **`gh14Bot_defect_iff`** identify actual closed
bot execution with the chosen scheme's bounded certificate search.
**`gh14Bot_defC`** constructs a cheap object cooperation clause in either
reader from literal composition and quotation code. **`gh14Transfer_linear`**
prices an actual foreign quotation/reflection certificate, including all
stored code and padding, by a linear bound on its input proof grade.

Not proved here. Cooperation and inhabited unequal budgets are the next
client. These proof prices make no assertion about search runtime.
-/
import TreeCalculus.GatCrossConcreteSearch
import TreeCalculus.GatCrossConcreteModal

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gh14BotSearch (S : Tree) (i : Bool) : Tree :=
  gfbComp (gh14SearchOf S i) Tree.sndT

theorem gh14BotSearch_eval (S : Tree) (i : Bool) (k : Nat) (φ r : Tree) :
    Tree.Eval (gh14BotSearch S i) (gfbQuery .leaf k φ) r ↔
      Tree.Eval (gh14SearchOf S i) (.fork (gpwN k) φ) r := by
  have hq := (gfbSnd_run (gfbQuery .leaf k φ)).eval
  constructor
  · intro h
    obtain ⟨q,hq',hr⟩ := gfbComp_inv h
    have he := Tree.Eval.det hq' hq
    subst he
    exact hr
  · exact gfbComp_eval hq

def gh14Bot (S : Tree) (i : Bool) (k : Nat) : Tree := gfbFOf (gh14BotSearch S i) .leaf k

theorem gh14Bot_eval (S : Tree) (i : Bool) (k : Nat) (Y r : Tree) :
    Tree.Eval (gh14Bot S i k) Y r ↔
      Tree.Eval (gh14SearchOf S i) (.fork (gpwN k) (gpwEv Y (gh14Bot S i k) Tree.tt)) r := by
  have hq := (gfbQ_run (gh14BotSearch S i) .leaf k Y).eval
  constructor
  · intro h
    obtain ⟨q,hq',hr⟩ := gfbComp_inv h
    have he := Tree.Eval.det hq' hq
    subst he
    exact (gh14BotSearch_eval _ _ _ _ _).1 hr
  · intro h
    exact gfbComp_eval hq ((gh14BotSearch_eval _ _ _ _ _).2 h)

theorem gh14Bot_coop_iff (i : Bool) (k : Nat) (Y : Tree) :
    Tree.Eval (gh14Bot gh14SearchT i k) Y Tree.tt ↔
      gh14Prv gh14SearchT i k (gpwEv Y (gh14Bot gh14SearchT i k) Tree.tt) := by
  rw [gh14Bot_eval,gh14Search_tt,gpwVal_N]

theorem gh14Bot_defect_iff (i : Bool) (k : Nat) (Y : Tree) :
    Tree.Eval (gh14Bot gh14SearchT i k) Y Tree.ff ↔
      ¬ gh14Prv gh14SearchT i k (gpwEv Y (gh14Bot gh14SearchT i k) Tree.tt) := by
  rw [gh14Bot_eval,gh14Search_ff,gpwVal_N]

theorem gh14Bot_total (i : Bool) (k : Nat) (Y : Tree) :
    Tree.Eval (gh14Bot gh14SearchT i k) Y Tree.tt ∨
      Tree.Eval (gh14Bot gh14SearchT i k) Y Tree.ff := by
  have h := gh14Search_total i (.fork (gpwN k) (gpwEv Y (gh14Bot gh14SearchT i k) Tree.tt))
  exact h.imp (gh14Bot_eval _ _ _ _ _ |>.2) (gh14Bot_eval _ _ _ _ _ |>.2)

theorem gh14Bot_unexploitable (i : Bool) (k : Nat) (Y : Tree)
    (h : Tree.Eval (gh14Bot gh14SearchT i k) Y Tree.tt) :
    Tree.Eval Y (gh14Bot gh14SearchT i k) Tree.tt :=
  Tree.eval_iff_ap.2 (gh14Sound ((gh14Bot_coop_iff _ _ _).1 h))

/-- Composition under a literal evaluation hypothesis, with no search run. -/
theorem gh14Bot_R1 (S : Tree) (i : Bool) (k : Nat) (φ : Tree) :
    gpwPrv gpbAx (500*((gh14SearchOf S i).size+(gpwN k).size+φ.size)+100000)
      (gpwImp (gh14Box S i k φ)
        (gpwEv (gh14BotSearch S i) (gfbQuery .leaf k φ) Tree.tt)) := by
  let H := gh14Box S i k φ
  let q := gfbQuery .leaf k φ
  have h1 := gpbRunH H (Tree.EvalC.k (gh14SearchOf S i) q)
  have h2 := gpbRunH H (gfbSnd_run q)
  have h3 := gpbId gpbAx H
  have h := gpbSH h1 h2 h3
  refine gpwPrv_mono ?_ h
  simp only [H,q,gh14Box,gh14Q,gbe14OwnQ,gfbQuery,gfbSndC,gfbSnd,gpwEv,Tree.size,Tree.tt]
  have hcP : Tree.sndT.size≤100 := by decide +kernel
  omega

/-- Either reader checks the other bot's cheap literal definition. -/
theorem gh14Bot_defC (S : Tree) (reader i : Bool) (k : Nat) (Y : Tree) :
    gh14Prv S reader (10000*(gh14Bot S i k).size+10000*Y.size+1000000)
      (gpwImp (gh14Box S i k (gpwEv Y (gh14Bot S i k) Tree.tt))
        (gpwEv (gh14Bot S i k) Y Tree.tt)) := by
  let H := gh14Box S i k (gpwEv Y (gh14Bot S i k) Tree.tt)
  have h1 := gpbRunH H (Tree.EvalC.k (gh14BotSearch S i) Y)
  have h2 := gpbRunH H (gfbQ_run (gh14BotSearch S i) .leaf k Y)
  have h3 := gh14Bot_R1 S i k (gpwEv Y (gh14Bot S i k) Tree.tt)
  have h := gh14Core (i := reader) (gbe14OwnInclude (S := gh14SearchOf S reader)
    (gbsInclude (gpbSH h1 h2 h3)))
  have hF := gfbFOf_size (gh14BotSearch S i) .leaf k
  have hQ := gfbQ_size_ge (gh14BotSearch S i) .leaf k
  have hN := gfbNQ_le (gh14BotSearch S i) .leaf k
  refine gh14Prv_mono ?_ h
  simp only [H,gh14Box,gh14Q,gbe14OwnQ,gpwEv,gfbQuery,Tree.size,Tree.tt]
  have hS : (gh14SearchOf S i).size≤(gh14BotSearch S i).size := by
    simp only [gh14BotSearch,gfbComp,Tree.size]
    omega
  change (gh14Bot S i k).size=_ at hF
  have hEq : (gfbFOf (gh14BotSearch S i) .leaf k).size=(gh14Bot S i k).size := rfl
  omega

theorem gh14Numeral_linear (k : Nat) : (gpwN k).size≤2*k+1 := by
  have hn := gpwN_size k
  have hl := gpwLenf_le k k
  unfold gpwB at hn
  omega

theorem gh14Transfer_linear {S φ : Tree} {i j : Bool} {k : Nat}
    (h : gh14Prv S j k φ) : gh14Prv S i (6*k+φ.size+32) φ := by
  have hn := gh14Numeral_linear k
  exact gh14Prv_mono (by omega) (gh14Transfer h)

theorem gh14Syl {S φ ψ χ : Tree} {i : Bool} {a b : Nat}
    (h1 : gh14Prv S i a (gpwImp φ ψ)) (h2 : gh14Prv S i b (gpwImp ψ χ)) :
    gh14Prv S i (a+b+2*φ.size+2*ψ.size+2*χ.size+26) (gpwImp φ χ) := by
  have h := gpwSyl (gh14Prop S i) h1 h2
  simp only [gh14Prop] at h
  exact gh14Prv_mono (by omega) h

theorem gh14Robust {S A B : Tree} {i : Bool} {k l mA mB : Nat}
    (hA : gh14Prv S i mA (gpwImp (gh14Box S i k B) A))
    (hB : gh14Prv S i mB (gpwImp (gh14Box S i l A) B))
    (hl : 2*mA+2*mB+1760*(A.size+B.size)+1880*(gpwB k+gpwB l)+620*gpwK (gh14Sys S i)≤l)
    (hk : 2*mA+3*mB+1770*(A.size+B.size)+1890*(gpwB k+gpwB l)+640*gpwK (gh14Sys S i)≤k) :
    gh14Prv S i (2*mA+2*mB+1200*(A.size+B.size)+1300*(gpwB k+gpwB l)+420*gpwK (gh14Sys S i)) A :=
  gpwRobust (gh14Sys S i) hA hB hl hk

def gh14BotC (S : Tree) (i : Bool) : Nat := (gh14Bot S i 0).size-2*(gpwN 0).size

theorem gh14Bot_size (S : Tree) (i : Bool) (k : Nat) :
    (gh14Bot S i k).size=gh14BotC S i+2*(gpwN k).size := by
  unfold gh14BotC
  simp only [gh14Bot,gfbFOf,gfbComp,gfbQ,gfbSelf,gfbV,gfbBF,gfbEvE,gfbSelfE,gfbStemE,
    gpvMkF,Tree.Expr.abs,Tree.Expr.lam,Tree.size,Tree.tt]
  omega

end Gat
end TreeCalculus
