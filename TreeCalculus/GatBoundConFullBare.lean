/-
# A concrete bare-second-budget PrudentBot over S₁

`gbsBareP k k'` is a closed tree whose first query searches S₁ at budget k
for cooperation with itself, and whose second query searches S₁ at budget
k' for the opponent's defection against DefectBot. The second query is
literally the bare evaluation sentence: it contains no consistency premise.

**`gbsBareP_coop_iff`** characterizes cooperation by those two bounded S₁
proofs; **`gbsBareP_defect_iff`** gives its exact complement.
**`gbsBareP_total`** and **`gbsBareP_unexploitable`** prove total boolean
behavior and that cooperation is never exploited. **`gbsBareP_DB`** and
**`gbsBareP_CB`** prove defection against the two constant bots at all budgets.
**`gbsBareP_defC`** proves its cooperation clause inside S₁, and
**`gbsBareP_self_fixedSecond`** proves eventual self-defection for every fixed
second budget large enough to certify DefectBot's one-step defection.
The construction adapts the round-11 PrudentBot combinators but changes its
actual second query and proves its behavior from the changed code.

Not proved here. The search is the original compiled S₁ search, not the
frozen-box extension's uncompiled `gbsSearch`. Equal-budget self-play,
FairBot interactions and the full sixteen-cell table remain open. The
linear collapse of old S₂ proofs into the extension does not make a proof
fit within the unchanged second budget, and supplies no such self-play
conclusion.
-/
import TreeCalculus.GatBoundConFullSearch
import TreeCalculus.GatPrudentBot

namespace TreeCalculus
namespace Gat

def gbsBareQ2B (A : Tree) (k' : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k'))
    (gfbEvE (.var none) (.const gfbDB) (.const Tree.ff)))

def gbsBareQ2 (A : Tree) (k' : Nat) : Tree := Tree.Expr.lam gfbE0 (gbsBareQ2B A k')

def gbsBareC2 (S A : Tree) (k' : Nat) : Tree := gfbComp S (gbsBareQ2 A k')

def gbsBareD (S A : Tree) (k' : Nat) : Tree :=
  .fork (.fork (.fork .leaf Tree.ff) (.fork .leaf (gbsBareC2 S A k'))) .leaf

def gbsBarePBE (S A : Tree) (k' : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (gfbStemE (gpvMkF (.const (.stem (.fork .leaf (gbsBareD S A k'))))
      (gpvMkF (.const (.stem (.fork .leaf S))) (gfbSelfE (.var none))))) (.const gpbI)

def gbsBareQ1B (S A : Tree) (k k' : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k))
    (gfbEvE (.var (some none)) (gbsBarePBE S A k') (.const Tree.tt)))

def gbsBareV1 (S A : Tree) (k k' : Nat) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gbsBareQ1B S A k k'))

def gbsBareQ1 (S A : Tree) (k k' : Nat) : Tree := gfbSelf (gbsBareV1 S A k k')

def gbsBareC1 (S A : Tree) (k k' : Nat) : Tree := gfbComp S (gbsBareQ1 S A k k')

def gbsBareP1 (S A : Tree) (k k' : Nat) : Tree := gfbComp (gbsBareD S A k') (gbsBareC1 S A k k')

def gbsBarePBOf (S A : Tree) (k k' : Nat) : Tree := .fork (.stem (gbsBareP1 S A k k')) gpbI

def gbsBareP (k k' : Nat) : Tree := gbsBarePBOf gpwSearchT gpbAx k k'

theorem gbsBareQ1_run (S A : Tree) (k k' : Nat) (Y : Tree) : ∃ n, n ≤ 3000 ∧
    Tree.EvalC (gbsBareQ1 S A k k') Y (gfbQuery A k (gpwEv Y (gbsBarePBOf S A k k') Tree.tt)) n := by
  have hy : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gbsBareV1 S A k k'))
      (.var (some none)) Y 0 := Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gbsBareV1 S A k k'))
      (.var none) (gbsBareV1 S A k k') 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k))
    (gfbEvE_ev hy
      (gpvMkF_ev (gfbStemE_ev (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf (gbsBareD S A k'))))
        (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf S))) (gfbSelfE_ev hw))))
        (Tree.Expr.EvC.const gpbI))
      (Tree.Expr.EvC.const Tree.tt)))
  have h1 : Tree.EvalC (gbsBareV1 S A k k') Y (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gbsBareQ1B S A k k'))
      (gfbAbsCost (gbsBareQ1B S A k k') + Tree.Expr.overhead (Tree.Expr.abs (gbsBareQ1B S A k k'))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 Y) (gbsBareQ1B S A k k'))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gbsBareQ1B S A k k')) (gbsBareV1 S A k k')
      (gfbQuery A k (gpwEv Y (gbsBarePBOf S A k k') Tree.tt)) _ :=
    Tree.Expr.lam_cost hb
  have h3 := gfbSelf_run h1 h2
  refine ⟨_, ?_, h3⟩
  simp only [gbsBareQ1B, gbsBarePBE, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost, Tree.Expr.abs,
    Tree.Expr.overhead]
  omega

theorem gbsBareQ2_run (A : Tree) (k' : Nat) (X : Tree) : ∃ n, n ≤ 500 ∧
    Tree.EvalC (gbsBareQ2 A k') X (gfbQuery A k' (gpwEv X gfbDB Tree.ff)) n := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext gfbE0 X) (.var none) X 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k'))
    (gfbEvE_ev hx (Tree.Expr.EvC.const gfbDB) (Tree.Expr.EvC.const Tree.ff)))
  have h : Tree.EvalC (gbsBareQ2 A k') X (gfbQuery A k' (gpwEv X gfbDB Tree.ff)) _ :=
    Tree.Expr.lam_cost hb
  refine ⟨_, ?_, h⟩
  simp only [gbsBareQ2B, gfbEvE, gpvMkF, Tree.Expr.overhead]
  omega

theorem gbsBareD_tt (S A : Tree) (k' : Nat) : Tree.EvalC (gbsBareD S A k') Tree.tt (gbsBareC2 S A k') 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k _ _)

theorem gbsBareD_ff (S A : Tree) (k' : Nat) : Tree.EvalC (gbsBareD S A k') Tree.ff (.fork .leaf Tree.ff) 1 :=
  Tree.EvalC.tleaf _ _ _

theorem gbsBareC1_eval (k k' : Nat) (X r : Tree) :
    Tree.Eval (gbsBareC1 gpwSearchT gpbAx k k') X r ↔
      Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)) r := by
  obtain ⟨_, _, hQ'⟩ := gbsBareQ1_run gpwSearchT gpbAx k k' X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbsBareC2_eval (k' : Nat) (X r : Tree) :
    Tree.Eval (gbsBareC2 gpwSearchT gpbAx k') X r ↔
      Tree.Eval gpwSearchT (gfbQuery gpbAx k' (gpwEv X gfbDB Tree.ff)) r := by
  obtain ⟨_, _, hQ'⟩ := gbsBareQ2_run gpbAx k' X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbsBareP_run_tt {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gpbAx k' (gpwEv X gfbDB Tree.ff)) Tree.tt) :
    Tree.Eval (gbsBareP k k') X Tree.tt :=
  Tree.Eval.s
    (gfbComp_eval ((gbsBareC1_eval k k' X Tree.tt).2 h1) (gbsBareD_tt gpwSearchT gpbAx k').eval)
    (gpbI_run X).eval ((gbsBareC2_eval k' X Tree.tt).2 h2)

theorem gbsBareP_run_ff1 {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)) Tree.ff) :
    Tree.Eval (gbsBareP k k') X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbsBareC1_eval k k' X Tree.ff).2 h1) (gbsBareD_ff gpwSearchT gpbAx k').eval)
    (gpbI_run X).eval (Tree.Eval.k _ _)

theorem gbsBareP_run_ff2 {k k' : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gpbAx k' (gpwEv X gfbDB Tree.ff)) Tree.ff) :
    Tree.Eval (gbsBareP k k') X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbsBareC1_eval k k' X Tree.tt).2 h1) (gbsBareD_tt gpwSearchT gpbAx k').eval)
    (gpbI_run X).eval ((gbsBareC2_eval k' X Tree.ff).2 h2)

/-- **Cooperation holds exactly when both bare S₁ queries have proofs.** -/
theorem gbsBareP_coop_iff (k k' : Nat) (X : Tree) :
    Tree.Eval (gbsBareP k k') X Tree.tt ↔
      gpwPrv gpbAx k (gpwEv X (gbsBareP k k') Tree.tt) ∧ gpwPrv gpbAx k' (gpwEv X gfbDB Tree.ff) := by
  constructor
  · intro h
    by_cases p1 : gpwPrv gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)
    · by_cases p2 : gpwPrv gpbAx k' (gpwEv X gfbDB Tree.ff)
      · exact ⟨p1, p2⟩
      · have hf := gbsBareP_run_ff2 ((gpbSearch1_tt k _).2 p1) ((gpbSearch1_ff k' _).2 p2)
        exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
    · have hf := gbsBareP_run_ff1 (k' := k') ((gpbSearch1_ff k _).2 p1)
      exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
  · rintro ⟨p1, p2⟩
    exact gbsBareP_run_tt ((gpbSearch1_tt k _).2 p1) ((gpbSearch1_tt k' _).2 p2)

/-- **Defection holds exactly when at least one bare query has no proof.** -/
theorem gbsBareP_defect_iff (k k' : Nat) (X : Tree) :
    Tree.Eval (gbsBareP k k') X Tree.ff ↔
      ¬ (gpwPrv gpbAx k (gpwEv X (gbsBareP k k') Tree.tt) ∧ gpwPrv gpbAx k' (gpwEv X gfbDB Tree.ff)) := by
  constructor
  · intro h hc
    have ht := (gbsBareP_coop_iff k k' X).2 hc
    exact gpbTT_ne_FF (Tree.Eval.det ht h)
  · intro h
    by_cases p1 : gpwPrv gpbAx k (gpwEv X (gbsBareP k k') Tree.tt)
    · have p2 : ¬ gpwPrv gpbAx k' (gpwEv X gfbDB Tree.ff) := fun p2 => h ⟨p1, p2⟩
      exact gbsBareP_run_ff2 ((gpbSearch1_tt k _).2 p1) ((gpbSearch1_ff k' _).2 p2)
    · exact gbsBareP_run_ff1 ((gpbSearch1_ff k _).2 p1)

/-- **The closed bare-query bot always returns a boolean.** -/
theorem gbsBareP_total (k k' : Nat) (X : Tree) :
    Tree.Eval (gbsBareP k k') X Tree.tt ∨ Tree.Eval (gbsBareP k k') X Tree.ff := by
  by_cases h : gpwPrv gpbAx k (gpwEv X (gbsBareP k k') Tree.tt) ∧ gpwPrv gpbAx k' (gpwEv X gfbDB Tree.ff)
  · exact Or.inl ((gbsBareP_coop_iff k k' X).2 h)
  · exact Or.inr ((gbsBareP_defect_iff k k' X).2 h)

/-- **Soundness of the first query excludes exploitation.** -/
theorem gbsBareP_unexploitable (k k' : Nat) (X : Tree) (h : Tree.Eval (gbsBareP k k') X Tree.tt) :
    Tree.Eval X (gbsBareP k k') Tree.tt := by
  have hp := ((gbsBareP_coop_iff k k' X).1 h).1
  have ht : ∃ m, Tree.ap m X (gbsBareP k k') = some Tree.tt := gpwSound_prv gpbAx_true hp
  exact Tree.eval_iff_ap.2 ht

/-- **The bare bot always defects against DefectBot.** -/
theorem gbsBareP_DB (k k' : Nat) : Tree.Eval (gbsBareP k k') gfbDB Tree.ff := by
  apply (gbsBareP_defect_iff k k' gfbDB).2
  rintro ⟨p1, _⟩
  have ht : ∃ m, Tree.ap m gfbDB (gbsBareP k k') = some Tree.tt := gpwSound_prv gpbAx_true p1
  obtain ⟨m, hm⟩ := ht
  have e : Tree.tt = Tree.ff := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

/-- **The bare bot always defects against CooperateBot.** -/
theorem gbsBareP_CB (k k' : Nat) : Tree.Eval (gbsBareP k k') gfbCB Tree.ff := by
  apply (gbsBareP_defect_iff k k' gfbCB).2
  rintro ⟨_, p2⟩
  have ht : ∃ m, Tree.ap m gfbCB gfbDB = some Tree.ff := gpwSound_prv gpbAx_true p2
  obtain ⟨m, hm⟩ := ht
  have e : Tree.ff = Tree.tt := gpvAp_K hm
  simp [Tree.tt, Tree.ff] at e

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's cooperation clause, a theorem of `S₁`**:
`□_k (Y P ⇓ tt) ⇒ □_{k'} (Y DB ⇓ ff) ⇒ P Y ⇓ tt`. -/
theorem gbsBareP_defC (k k' : Nat) (Y : Tree) :
    gpwPrv gpbAx (1000 * (gbsBareP k k').size + 500 * Y.size + 300000)
      (gpwImp (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt))
        (gpwImp (gpwBx k' (gpwEv Y gfbDB Tree.ff))
          (gpwEv (gbsBareP k k') Y Tree.tt))) := by
  obtain ⟨n1, hn1, hq1⟩ := gbsBareQ1_run gpwSearchT gpbAx k k' Y
  obtain ⟨n2, hn2, hq2⟩ := gbsBareQ2_run gpbAx k' Y
  have a : gpwPrv gpbAx _ (gpwImp (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gpbAx k (gpwEv Y (gbsBareP k k') Tree.tt)) Tree.tt)) :=
    gpbAx_R1 (gpwN k) (gpwEv Y (gbsBareP k k') Tree.tt)
  have c := gpbSH (gpbRunH (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt)) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt)) hq1) a
  have d := gpbSH
    (gpbRunH (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt)) (Tree.EvalC.k (gbsBareD gpwSearchT gpbAx k') Y))
    c (gpbRunH (gpwBx k (gpwEv Y (gbsBareP k k') Tree.tt)) (gbsBareD_tt gpwSearchT gpbAx k'))
  have b : gpwPrv gpbAx _ (gpwImp (gpwBx k' (gpwEv Y gfbDB Tree.ff))
      (gpwEv gpwSearchT (gfbQuery gpbAx k' (gpwEv Y gfbDB Tree.ff)) Tree.tt)) :=
    gpbAx_R1 (gpwN k') (gpwEv Y gfbDB Tree.ff)
  have e := gpbSH
    (gpbRunH (gpwBx k' (gpwEv Y gfbDB Tree.ff)) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwBx k' (gpwEv Y gfbDB Tree.ff)) hq2) b
  have f := gpbSH2 d (gpwPrv_run (Ax := gpbAx) (gpbI_run Y)) e
  refine gpwPrv_mono ?_ f
  simp only [gbsBareP, gbsBarePBOf, gbsBareP1, gbsBareC1, gbsBareQ1, gbsBareV1, gbsBareQ1B, gbsBarePBE, gbsBareD, gbsBareC2, gbsBareQ2, gbsBareQ2B,
    gpbI, gfbComp, gfbSelf, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

/-- The fixed part of the bare bot, excluding its five numeral copies. -/
def gbsBarePc : Nat := (gbsBareP 0 0).size - 5 * (gpwN 0).size

/-- The first numeral occurs twice and the second three times. -/
theorem gbsBareP_size (k k' : Nat) :
    (gbsBareP k k').size = gbsBarePc + 2 * (gpwN k).size + 3 * (gpwN k').size := by
  unfold gbsBarePc
  simp only [gbsBareP, gbsBarePBOf, gbsBareP1, gbsBareC1, gbsBareQ1, gbsBareV1,
    gbsBareQ1B, gbsBarePBE, gbsBareD, gbsBareC2, gbsBareQ2, gbsBareQ2B,
    gpbI, gfbComp, gfbSelf, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbDB, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

/-- **A small second budget cannot prove the bare bot's defection against DB.**
The displayed inequality is the precise bounded-Löb window; it does not cover
an equal second budget. -/
theorem gbsBareP_noCheapDB {k k' m : Nat} (hDB : 2 * gfbDB.size + 9 ≤ k')
    (hk : 2 * (m + 10000 * ((gbsBareP k k').size + gfbDB.size)
      + 100 * (gpwB k + gpwB k') + 1000000)
      + 1700 * (gfbDB.size + (gbsBareP k k').size + 7)
      + 1800 * gpwB k + 3192000 ≤ k) :
    ¬ gpwPrv gpbAx m (gpwEv (gbsBareP k k') gfbDB Tree.ff) := by
  intro hp
  have hd0 := gpwPrv_run (Ax := gpbAx) (Tree.EvalC.k Tree.ff gfbDB)
  have hd : gpwPrv gpbAx (2 * gfbDB.size + 9) (gpwEv gfbDB gfbDB Tree.ff) :=
    gpwPrv_mono (by change 1 + gfbDB.size + gfbDB.size + 8 ≤ 2 * gfbDB.size + 9; omega) hd0
  have hb := gpwPrv_nec hd hDB
  have hc := gpbPerm (gbsBareP_defC k k' gfbDB) hb
  have hr := gpbPerm (gpbAx_R4 (gbsBareP k k') gfbDB
    (gpwEv gfbDB (gbsBareP k k') Tree.tt)) hp
  have hs := gpbSyl hc hr
  have hn := gpwN_size k
  have hn' := gpwN_size k'
  have hs' : gpwPrv gpbAx
      (m + 10000 * ((gbsBareP k k').size + gfbDB.size)
        + 100 * (gpwB k + gpwB k') + 1000000)
      (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k k') Tree.tt))
        (gpwEv gfbDB (gbsBareP k k') Tree.tt)) := by
    apply gpwPrv_mono _ hs
    simp only [gpwBx, gpwQ, gpwBox, gpwEv, Tree.size, Tree.tt, Tree.ff]
    clear hs hc hr hb hd hd0 hp hDB hk
    generalize (gbsBareP k k').size = cP
    generalize gfbDB.size = cD
    omega
  have he : (gpwEv gfbDB (gbsBareP k k') Tree.tt).size =
      gfbDB.size + (gbsBareP k k').size + 7 := by
    simp only [gpwEv, Tree.size, Tree.tt]; omega
  have hl := gpwTreeLob hs' (by rw [he]; exact hk)
  have ht : ∃ n, Tree.ap n gfbDB (gbsBareP k k') = some Tree.tt :=
    gpwSound_prv gpbAx_true hl
  obtain ⟨n, hn⟩ := ht
  have hfalse : Tree.tt = Tree.ff := gpvAp_K hn
  exact gpbTT_ne_FF hfalse

/-- **Self-defection when the bare second budget falls in the proved window.** -/
theorem gbsBareP_self_smallSecond {k k' : Nat} (hDB : 2 * gfbDB.size + 9 ≤ k')
    (hk : 2 * (k' + 10000 * ((gbsBareP k k').size + gfbDB.size)
      + 100 * (gpwB k + gpwB k') + 1000000)
      + 1700 * (gfbDB.size + (gbsBareP k k').size + 7)
      + 1800 * gpwB k + 3192000 ≤ k) :
    Tree.Eval (gbsBareP k k') (gbsBareP k k') Tree.ff := by
  apply (gbsBareP_defect_iff k k' (gbsBareP k k')).2
  rintro ⟨_, hp⟩
  exact gbsBareP_noCheapDB hDB hk hp

/-- The constant part of the explicit self-defection window at second budget j. -/
def gbsBareSelfConst (j : Nat) : Nat :=
  2 * (j + 10000 * (gbsBarePc + 3 * (gpwN j).size + gfbDB.size)
    + 100 * gpwB j + 1000000)
  + 1700 * (gfbDB.size + gbsBarePc + 3 * (gpwN j).size + 7) + 3192000

/-- An explicit first-budget threshold for each fixed second budget. -/
def gbsBareSelfThr (j : Nat) : Nat := 2 * gbsBareSelfConst j + 64 * 45400 * 45400

/-- Two quantities each below half a budget have sum within it. -/
theorem gbsBareHalf (a b k : Nat) (ha : 2 * a ≤ k) (hb : 2 * b ≤ k) : a + b ≤ k := by
  omega

/-- Arithmetic for the explicit window, separated from large compiled constants. -/
theorem gbsBareWindow_arith (P D j bJ nJ b n k : Nat) (hn : n ≤ b)
    (hb : 2 * 45400 * b ≤ k)
    (hc : 2 * (2 * (j + 10000 * (P + 3 * nJ + D) + 100 * bJ + 1000000)
      + 1700 * (D + P + 3 * nJ + 7) + 3192000) ≤ k) :
    2 * (j + 10000 * (P + 2 * n + 3 * nJ + D) + 100 * (b + bJ) + 1000000)
      + 1700 * (D + (P + 2 * n + 3 * nJ) + 7) + 1800 * b + 3192000 ≤ k := by
  have hhalf := gbsBareHalf _ (45400 * b) k hc (by simpa only [Nat.mul_assoc] using hb)
  apply Nat.le_trans _ hhalf
  clear hc hb hhalf
  omega

/-- **For every sufficiently large fixed second budget, all first budgets above
an explicit threshold give self-defection.** This supplies nonempty instances
of the bounded-Löb window. It makes no equal-budget claim. -/
theorem gbsBareP_self_fixedSecond (k j : Nat) (hj : 2 * gfbDB.size + 9 ≤ j)
    (hk : gbsBareSelfThr j ≤ k) : Tree.Eval (gbsBareP k j) (gbsBareP k j) Tree.ff := by
  apply gbsBareP_self_smallSecond hj
  have hs : 64 * 45400 * 45400 ≤ k :=
    Nat.le_trans (Nat.le_add_left _ _) hk
  have hc : 2 * gbsBareSelfConst j ≤ k :=
    Nat.le_trans (Nat.le_add_right _ _) hk
  have hlog := gpwLogThr (Q := 45400) (gpwB_sq k) hs
  have har := gbsBareWindow_arith gbsBarePc gfbDB.size j (gpwB j) (gpwN j).size
    (gpwB k) (gpwN k).size k (gpwN_size k) hlog hc
  simpa only [gbsBareP_size] using har

end Gat
end TreeCalculus
