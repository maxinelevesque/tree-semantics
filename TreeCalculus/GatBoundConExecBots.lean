/-
# Closed bots running the literal frozen-extension search

**`gbe14F_coop_iff`** and **`gbe14P_coop_iff`** characterize actual closed
FairBot and bare-second-query PrudentBot trees by `gbsPrv`, not by the old
S₁ box. Both are total and unexploitable. **`gbe14F_CB`** supplies an explicit
nonempty cooperation threshold; **`gbe14P_DB`**, **`gbe14P_CB`** hold at every
budget. **`gbe14Second_collapse`** genuinely finds an original S₂ defection
certificate with the `s + 8514*K + 39051` translation budget.

FairBot/PrudentBot are the standard proof-based constructions (Barasz et al.
2014 [Rec, round12-lit §C]); this module makes no novelty claim. The original
`gbsBareP k k` diagonal remains a separate question about original S₁.

Not proved here. These frozen-extension bots do not have a new own-reflection
checker. No new-system self/mutual Löb or sixteen-cell table is asserted.
-/
import TreeCalculus.GatBoundConExec
import TreeCalculus.GatBoundConFullBare
import TreeCalculus.GatPrudentBotGames

namespace TreeCalculus
namespace Gat

/-- FairBot literally searching the compiled extension. -/
def gbe14F (k : Nat) : Tree := gfbFOf gbe14SearchT gbe14Data k

/-- PrudentBot's second query asks for plain defection in the extension. -/
def gbe14P (k k' : Nat) : Tree := gbsBarePBOf gbe14SearchT gbe14Data k k'

theorem gbe14F_eval_iff (k : Nat) (Y r : Tree) :
    Tree.Eval (gbe14F k) Y r ↔
      Tree.Eval gbe14SearchT (gfbQuery gbe14Data k (gpwEv Y (gbe14F k) Tree.tt)) r := by
  have hQ := (gfbQ_run gbe14SearchT gbe14Data k Y).eval
  constructor
  · intro h
    obtain ⟨q,h1,h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · exact gfbComp_eval hQ

theorem gbe14F_coop_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14F k) Y Tree.tt ↔ gbsPrv k (gpwEv Y (gbe14F k) Tree.tt) := by
  rw [gbe14F_eval_iff, gbe14Search_tt]

theorem gbe14F_defect_iff (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14F k) Y Tree.ff ↔ ¬ gbsPrv k (gpwEv Y (gbe14F k) Tree.tt) := by
  rw [gbe14F_eval_iff, gbe14Search_ff]

theorem gbe14F_total (k : Nat) (Y : Tree) :
    Tree.Eval (gbe14F k) Y Tree.tt ∨ Tree.Eval (gbe14F k) Y Tree.ff := by
  classical
  by_cases h : gbsPrv k (gpwEv Y (gbe14F k) Tree.tt)
  · exact Or.inl ((gbe14F_coop_iff k Y).2 h)
  · exact Or.inr ((gbe14F_defect_iff k Y).2 h)

theorem gbe14F_unexploitable (k : Nat) (Y : Tree)
    (h : Tree.Eval (gbe14F k) Y Tree.tt) : Tree.Eval Y (gbe14F k) Tree.tt :=
  Tree.eval_iff_ap.2 (gbsSound ((gbe14F_coop_iff k Y).1 h))

theorem gbe14F_DB (k : Nat) : Tree.Eval (gbe14F k) gfbDB Tree.ff := by
  apply (gbe14F_defect_iff k gfbDB).2
  intro h
  have he := Tree.Eval.det (Tree.eval_iff_ap.2 (gbsSound h)) (gpbDB_any (gbe14F k))
  cases he

theorem gbe14F_CB_of (k : Nat) (hk : (gbe14F k).size + 13 ≤ k) :
    Tree.Eval (gbe14F k) gfbCB Tree.tt := by
  apply (gbe14F_coop_iff k gfbCB).2
  have h := gbsInclude (gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.tt (gbe14F k)))
  exact gbsPrv_mono (by simp only [Tree.size, Tree.tt]; omega) h

def gbe14Fc : Nat := (gbe14F 0).size - 2 * (gpwN 0).size

theorem gbe14F_size (k : Nat) : (gbe14F k).size = gbe14Fc + 2 * (gpwN k).size := by
  unfold gbe14Fc
  simp only [gbe14F, gfbFOf, gfbComp, gfbQ, gfbSelf, gfbV, gfbBF, gfbEvE,
    gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs, Tree.Expr.lam, Tree.size, Tree.tt]
  omega

/-- **A concrete, nonempty threshold for cooperation with CooperateBot.** -/
theorem gbe14F_CB (k : Nat) (hk : 2 * gbe14Fc + 282 ≤ k) :
    Tree.Eval (gbe14F k) gfbCB Tree.tt := by
  apply gbe14F_CB_of
  have h1 := gbe14F_size k
  have h2 := gpwN_size k
  have h3 := gpwLogThr (Q := 2) (gpwB_sq k) (by omega)
  omega

theorem gbe14C1_eval (k k' : Nat) (X r : Tree) :
    Tree.Eval (gbsBareC1 gbe14SearchT gbe14Data k k') X r ↔
      Tree.Eval gbe14SearchT (gfbQuery gbe14Data k (gpwEv X (gbe14P k k') Tree.tt)) r := by
  obtain ⟨_, _, hQ'⟩ := gbsBareQ1_run gbe14SearchT gbe14Data k k' X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbe14C2_eval (k' : Nat) (X r : Tree) :
    Tree.Eval (gbsBareC2 gbe14SearchT gbe14Data k') X r ↔
      Tree.Eval gbe14SearchT (gfbQuery gbe14Data k' (gpwEv X gfbDB Tree.ff)) r := by
  obtain ⟨_, _, hQ'⟩ := gbsBareQ2_run gbe14Data k' X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbe14P_run_tt {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14SearchT (gfbQuery gbe14Data k (gpwEv X (gbe14P k k') Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gbe14SearchT
      (gfbQuery gbe14Data k' (gpwEv X gfbDB Tree.ff)) Tree.tt) :
    Tree.Eval (gbe14P k k') X Tree.tt :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14C1_eval k k' X Tree.tt).2 h1) (gbsBareD_tt gbe14SearchT gbe14Data k').eval)
    (gpbI_run X).eval ((gbe14C2_eval k' X Tree.tt).2 h2)

theorem gbe14P_run_ff1 {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14SearchT (gfbQuery gbe14Data k (gpwEv X (gbe14P k k') Tree.tt)) Tree.ff) :
    Tree.Eval (gbe14P k k') X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14C1_eval k k' X Tree.ff).2 h1) (gbsBareD_ff gbe14SearchT gbe14Data k').eval)
    (gpbI_run X).eval (Tree.Eval.k _ _)

theorem gbe14P_run_ff2 {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14SearchT (gfbQuery gbe14Data k (gpwEv X (gbe14P k k') Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gbe14SearchT
      (gfbQuery gbe14Data k' (gpwEv X gfbDB Tree.ff)) Tree.ff) :
    Tree.Eval (gbe14P k k') X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14C1_eval k k' X Tree.tt).2 h1) (gbsBareD_tt gbe14SearchT gbe14Data k').eval)
    (gpbI_run X).eval ((gbe14C2_eval k' X Tree.ff).2 h2)

/-- **Cooperation holds exactly when both bare frozen-extension queries have proofs.** -/
theorem gbe14P_coop_iff (k k' : Nat) (X : Tree) :
    Tree.Eval (gbe14P k k') X Tree.tt ↔
      gbsPrv k (gpwEv X (gbe14P k k') Tree.tt) ∧ gbsPrv k' (gpwEv X gfbDB Tree.ff) := by
  classical
  constructor
  · intro h
    by_cases p1 : gbsPrv k (gpwEv X (gbe14P k k') Tree.tt)
    · by_cases p2 : gbsPrv k' (gpwEv X gfbDB Tree.ff)
      · exact ⟨p1, p2⟩
      · have hf := gbe14P_run_ff2 ((gbe14Search_tt k _).2 p1) ((gbe14Search_ff k' _).2 p2)
        exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
    · have hf := gbe14P_run_ff1 (k' := k') ((gbe14Search_ff k _).2 p1)
      exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
  · rintro ⟨p1, p2⟩
    exact gbe14P_run_tt ((gbe14Search_tt k _).2 p1) ((gbe14Search_tt k' _).2 p2)

/-- **Defection holds exactly when at least one bare query has no proof.** -/
theorem gbe14P_defect_iff (k k' : Nat) (X : Tree) :
    Tree.Eval (gbe14P k k') X Tree.ff ↔
      ¬ (gbsPrv k (gpwEv X (gbe14P k k') Tree.tt) ∧ gbsPrv k' (gpwEv X gfbDB Tree.ff)) := by
  classical
  constructor
  · intro h hc
    have ht := (gbe14P_coop_iff k k' X).2 hc
    exact gpbTT_ne_FF (Tree.Eval.det ht h)
  · intro h
    by_cases p1 : gbsPrv k (gpwEv X (gbe14P k k') Tree.tt)
    · have p2 : ¬ gbsPrv k' (gpwEv X gfbDB Tree.ff) := fun p2 => h ⟨p1, p2⟩
      exact gbe14P_run_ff2 ((gbe14Search_tt k _).2 p1) ((gbe14Search_ff k' _).2 p2)
    · exact gbe14P_run_ff1 ((gbe14Search_ff k _).2 p1)

/-- **The closed bare-query bot always returns a boolean.** -/
theorem gbe14P_total (k k' : Nat) (X : Tree) :
    Tree.Eval (gbe14P k k') X Tree.tt ∨ Tree.Eval (gbe14P k k') X Tree.ff := by
  classical
  by_cases h : gbsPrv k (gpwEv X (gbe14P k k') Tree.tt) ∧ gbsPrv k' (gpwEv X gfbDB Tree.ff)
  · exact Or.inl ((gbe14P_coop_iff k k' X).2 h)
  · exact Or.inr ((gbe14P_defect_iff k k' X).2 h)

/-- **Soundness of the first query excludes exploitation.** -/
theorem gbe14P_unexploitable (k k' : Nat) (X : Tree) (h : Tree.Eval (gbe14P k k') X Tree.tt) :
    Tree.Eval X (gbe14P k k') Tree.tt := by
  have hp := ((gbe14P_coop_iff k k' X).1 h).1
  have ht : ∃ m, Tree.ap m X (gbe14P k k') = some Tree.tt := gbsSound hp
  exact Tree.eval_iff_ap.2 ht

/-- **The bare bot always defects against DefectBot.** -/
theorem gbe14P_DB (k k' : Nat) : Tree.Eval (gbe14P k k') gfbDB Tree.ff := by
  apply (gbe14P_defect_iff k k' gfbDB).2
  rintro ⟨p1, _⟩
  have ht : ∃ m, Tree.ap m gfbDB (gbe14P k k') = some Tree.tt := gbsSound p1
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **The bare bot always defects against CooperateBot.** -/
theorem gbe14P_CB (k k' : Nat) : Tree.Eval (gbe14P k k') gfbCB Tree.ff := by
  apply (gbe14P_defect_iff k k' gfbCB).2
  rintro ⟨_, p2⟩
  have ht : ∃ m, Tree.ap m gfbCB gfbDB = some Tree.ff := gbsSound p2
  obtain ⟨m, hm⟩ := ht
  have e : Tree.ff = Tree.tt := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **Every original S₂ theorem is actually accepted by the compiled search.** -/
theorem gbe14Search_collapse {K s : Nat} {ψ : Tree} (h : gpbPrv2 K s ψ) :
    Tree.Eval gbe14SearchT (gfbQuery gbe14Data (s + 8514 * K + 39051) ψ) Tree.tt :=
  (gbe14Search_tt _ _).2 (gbsCollapse_linear h)

/-- The compiled second-query component finds the translated old S₂ certificate. -/
theorem gbe14Second_collapse {K s : Nat} {X : Tree}
    (h : gpbPrv2 K s (gpwEv X gfbDB Tree.ff)) :
    Tree.Eval (gbsBareC2 gbe14SearchT gbe14Data (s + 8514 * K + 39051)) X Tree.tt :=
  (gbe14C2_eval _ _ _).2 (gbe14Search_collapse h)

/-- A genuinely inhabited old-S₂ second query, obtained from the old FB defection clause. -/
theorem gbe14Second_oldFB (j : Nat) :
    let K := 6 * (gpbFB j).size + 20147 + j
    let s := 300 * (gpbFB j).size + 300 * gfbDB.size + 200000
      + 40 * (gpbFB j).size + 70 * gpwB K + 31000
    Tree.Eval (gbsBareC2 gbe14SearchT gbe14Data (s + 8514 * K + 39051))
      (gpbFB j) Tree.tt := by
  dsimp only
  apply gbe14Second_collapse
  exact gpbConDB (gpbFB j) (gpbFB_defD j gfbDB) (Nat.le_refl _)

/-- One inhabited end-to-end example, with an explicit positive search budget. -/
theorem gbe14Example :
    Tree.Eval (gbe14F (2 * gbe14Fc + 282)) gfbCB Tree.tt ∧
      Tree.Eval (gbe14P 0 0) gfbDB Tree.ff :=
  ⟨gbe14F_CB _ (Nat.le_refl _), gbe14P_DB 0 0⟩

end Gat
end TreeCalculus
