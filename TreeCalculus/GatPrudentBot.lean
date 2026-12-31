/-
# PrudentBot as a tree, its exact behaviour, and its defining facts inside the base system

PrudentBot (LaVictoire, Fallenstein, Yudkowsky, Bárász, Christiano,
Herreshoff, 2014) cooperates with `X` iff PA proves that `X` cooperates with
it and PA + Con(PA) proves that `X` defects against DefectBot. Here PA is the
base system `S₁ = gpwPrv gpbAx` of `GatPrudentBotAx` and PA + Con(PA) is its
bounded second level `S₂ = S₁ + Con_K` of `GatPrudentBotSys`. With budgets `k`
(first search), `k'` (second search) and the grade `K` of `Con_K`,
`gpbP k k' K` applied to `X`:

1. builds `q₁ = △ gpbAx (△ ⌜k⌝ ⌜X (gpbP k k' K) ⇓ tt⌝)` (naming itself through the
   fixed point `gfbSelf`) and runs the search tree `gpwSearchT` on it;
2. if that answers `tt`, builds `q₂ = △ gpbAx (△ ⌜k'⌝ ⌜Con_K ⇒ X DefectBot ⇓ ff⌝)` and
   answers what the search answers on it; if it answers `ff`, answers `ff`.

As a tree it is the S node `△ (△ P₁) I` with `P₁ = D ∘ C₁`, where `C₁` is the
first search after the query builder, `D` a triage that maps `tt` to `C₂` (the
second search after its query builder) and `ff` to `K ff`, and `I` the identity,
so `gpbP X = D (C₁ X) X`. `gpbPB k = gpbP k k (4k)` is the bot of the games.

**Exact behaviour** (`gpbP_coop_iff`, `gpbP_defect_iff`, `gpbP_total`):

  `Eval (gpbP k k' K) X tt ↔ gpwPrv gpbAx k (X (gpbP k k' K) ⇓ tt) ∧ gpbPrv2 K k' (X DB ⇓ ff)`,

and `ff` otherwise. So PrudentBot is unexploitable (`gpbP_unexploitable`): it
cooperates only on an `S₁`-proof that the opponent cooperates, and `S₁` is sound.

**Defining facts, theorems of `S₁`**, proved by reading the code (R1, R3 and
the S step R2), never by running a search, each at cost
`1000 |gpbP k k' K| + 500 |Y| + 300000`:

* `gpbP_defC`: `□_k (Y P ⇓ tt) ⇒ □_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ P Y ⇓ tt`;
* `gpbP_defD1`: `(□_k (Y P ⇓ tt) ⇒ ⊥) ⇒ P Y ⇓ ff`;
* `gpbP_defD2`: `□_k (Y P ⇓ tt) ⇒ (□_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ ⊥) ⇒ P Y ⇓ ff`.

The second box is a box of `S₁` about the implication `Con_K ⇒ …`, which is
exactly `S₂`-provability (`gpbPrv2`); this is why a FairBot over `S₁` can check
PrudentBot's second condition with search reflection alone.

* `gpbCon`-based queries: `gpbQ2`, `gpbC2`, `gpbD`, `gpbI`, `gpbQ1`, `gpbC1`, `gpbP1`,
  `gpbPBOf`, **`gpbP`**, **`gpbPB`**
* `gpbQ1_run`, `gpbQ2_run`, `gpbD_tt`, `gpbD_ff`, `gpbI_run`   the cheap runs, with costs
* `gpbC1_eval`, `gpbC2_eval`, `gpbP_run_tt`, `gpbP_run_ff1`, `gpbP_run_ff2`
* **`gpbP_coop_iff`**, `gpbP_defect_iff`, `gpbP_total`, **`gpbP_unexploitable`**
* **`gpbP_defC`**, **`gpbP_defD1`**, `gpbP_defD2`   the defining facts in `S₁`
* `gpbPc`, `gpbPB_size`   `|gpbPB k| = gpbPc + 5 |⌜k⌝| + 3 |⌜4k⌝|`

Not proved here. PrudentBot's second condition uses `Con_K` for a fixed grade
`K`, not Con(PA): it can certify only opponents whose cooperation with
DefectBot is refuted within `K` minus their budget. The defining facts are
three separate implications; there is no conjunction in the language, and
`gpbP_defD2` is not used in the games. The cost bounds are not tight.
-/
import TreeCalculus.GatPrudentBotSys

namespace TreeCalculus
namespace Gat

/-! ## The tree -/

/-- The second query's body, in `x`: `△ A (△ ⌜k'⌝ ⌜Con_K ⇒ x DB ⇓ ff⌝)`. -/
def gpbQ2B (A : Tree) (k' K : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k'))
    (gfbImpE (.const (gpbCon K)) (gfbEvE (.var none) (.const gfbDB) (.const Tree.ff))))

/-- The second query builder. -/
def gpbQ2 (A : Tree) (k' K : Nat) : Tree := Tree.Expr.lam gfbE0 (gpbQ2B A k' K)
/-- The second condition: the search after the second query builder. -/
def gpbC2 (S A : Tree) (k' K : Nat) : Tree := gfbComp S (gpbQ2 A k' K)
/-- The selector: `tt ↦ C₂`, `ff ↦ K ff`. -/
def gpbD (S A : Tree) (k' K : Nat) : Tree :=
  .fork (.fork (.fork .leaf Tree.ff) (.fork .leaf (gpbC2 S A k' K))) .leaf
/-- The identity, `△ (△ (△ △)) △` (four steps). -/
def gpbI : Tree := .fork (.stem (.stem .leaf)) .leaf

/-- PrudentBot rebuilt from the self `w` of its first query builder. -/
def gpbPBE (S A : Tree) (k' K : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (gfbStemE (gpvMkF (.const (.stem (.fork .leaf (gpbD S A k' K))))
      (gpvMkF (.const (.stem (.fork .leaf S))) (gfbSelfE (.var none))))) (.const gpbI)

/-- The first query's body, in `y` (the opponent) and `w` (the self). -/
def gpbQ1B (S A : Tree) (k k' K : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k))
    (gfbEvE (.var (some none)) (gpbPBE S A k' K) (.const Tree.tt)))

/-- `λy. λw.` the first query. -/
def gpbV1 (S A : Tree) (k k' K : Nat) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gpbQ1B S A k k' K))
/-- The first query builder, a fixed point. -/
def gpbQ1 (S A : Tree) (k k' K : Nat) : Tree := gfbSelf (gpbV1 S A k k' K)
/-- The first condition: the search after the first query builder. -/
def gpbC1 (S A : Tree) (k k' K : Nat) : Tree := gfbComp S (gpbQ1 S A k k' K)
/-- `D ∘ C₁`. -/
def gpbP1 (S A : Tree) (k k' K : Nat) : Tree := gfbComp (gpbD S A k' K) (gpbC1 S A k k' K)
/-- PrudentBot for a search tree and a scheme: `X ↦ D (C₁ X) X`. -/
def gpbPBOf (S A : Tree) (k k' K : Nat) : Tree := .fork (.stem (gpbP1 S A k k' K)) gpbI

/-- **PrudentBot**, with budgets `k` (`S₁`) and `k'` (`S₂`), and `Con_K`. -/
def gpbP (k k' K : Nat) : Tree := gpbPBOf gpwSearchT gpbAx k k' K

/-- **PrudentBot of the games**: both budgets `k`, and `Con_{4k}`. -/
def gpbPB (k : Nat) : Tree := gpbP k k (4 * k)

/-! ## The cheap runs -/

theorem gpbQ1_run (S A : Tree) (k k' K : Nat) (Y : Tree) : ∃ n, n ≤ 3000 ∧
    Tree.EvalC (gpbQ1 S A k k' K) Y (gfbQuery A k (gpwEv Y (gpbPBOf S A k k' K) Tree.tt)) n := by
  have hy : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gpbV1 S A k k' K))
      (.var (some none)) Y 0 := Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gpbV1 S A k k' K))
      (.var none) (gpbV1 S A k k' K) 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k))
    (gfbEvE_ev hy
      (gpvMkF_ev (gfbStemE_ev (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf (gpbD S A k' K))))
        (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf S))) (gfbSelfE_ev hw))))
        (Tree.Expr.EvC.const gpbI))
      (Tree.Expr.EvC.const Tree.tt)))
  have h1 : Tree.EvalC (gpbV1 S A k k' K) Y (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gpbQ1B S A k k' K))
      (gfbAbsCost (gpbQ1B S A k k' K) + Tree.Expr.overhead (Tree.Expr.abs (gpbQ1B S A k k' K))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 Y) (gpbQ1B S A k k' K))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gpbQ1B S A k k' K)) (gpbV1 S A k k' K)
      (gfbQuery A k (gpwEv Y (gpbPBOf S A k k' K) Tree.tt)) _ :=
    Tree.Expr.lam_cost hb
  have h3 := gfbSelf_run h1 h2
  refine ⟨_, ?_, h3⟩
  simp only [gpbQ1B, gpbPBE, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost, Tree.Expr.abs,
    Tree.Expr.overhead]
  omega

theorem gpbQ2_run (A : Tree) (k' K : Nat) (X : Tree) : ∃ n, n ≤ 500 ∧
    Tree.EvalC (gpbQ2 A k' K) X (gfbQuery A k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) n := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext gfbE0 X) (.var none) X 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k'))
    (gfbImpE_ev (Tree.Expr.EvC.const (gpbCon K))
      (gfbEvE_ev hx (Tree.Expr.EvC.const gfbDB) (Tree.Expr.EvC.const Tree.ff))))
  have h : Tree.EvalC (gpbQ2 A k' K) X (gfbQuery A k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) _ :=
    Tree.Expr.lam_cost hb
  refine ⟨_, ?_, h⟩
  simp only [gpbQ2B, gfbImpE, gfbEvE, gpvMkF, Tree.Expr.overhead]
  omega

theorem gpbD_tt (S A : Tree) (k' K : Nat) : Tree.EvalC (gpbD S A k' K) Tree.tt (gpbC2 S A k' K) 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k _ _)

theorem gpbD_ff (S A : Tree) (k' K : Nat) : Tree.EvalC (gpbD S A k' K) Tree.ff (.fork .leaf Tree.ff) 1 :=
  Tree.EvalC.tleaf _ _ _

theorem gpbI_run (Y : Tree) : Tree.EvalC gpbI Y Y 4 :=
  Tree.EvalC.s (Tree.EvalC.stem _ _) (Tree.EvalC.leaf _) (Tree.EvalC.k _ _)

/-! ## Behaviour -/

theorem gpbC1_eval (k k' K : Nat) (X r : Tree) :
    Tree.Eval (gpbC1 gpwSearchT gpbAx k k' K) X r ↔
      Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)) r := by
  obtain ⟨_, _, hQ'⟩ := gpbQ1_run gpwSearchT gpbAx k k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gpbC2_eval (k' K : Nat) (X r : Tree) :
    Tree.Eval (gpbC2 gpwSearchT gpbAx k' K) X r ↔
      Tree.Eval gpwSearchT (gfbQuery gpbAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) r := by
  obtain ⟨_, _, hQ'⟩ := gpbQ2_run gpbAx k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gpbP_run_tt {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gpbAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) Tree.tt) :
    Tree.Eval (gpbP k k' K) X Tree.tt :=
  Tree.Eval.s
    (gfbComp_eval ((gpbC1_eval k k' K X Tree.tt).2 h1) (gpbD_tt gpwSearchT gpbAx k' K).eval)
    (gpbI_run X).eval ((gpbC2_eval k' K X Tree.tt).2 h2)

theorem gpbP_run_ff1 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)) Tree.ff) :
    Tree.Eval (gpbP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gpbC1_eval k k' K X Tree.ff).2 h1) (gpbD_ff gpwSearchT gpbAx k' K).eval)
    (gpbI_run X).eval (Tree.Eval.k _ _)

theorem gpbP_run_ff2 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gpwSearchT (gfbQuery gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gpwSearchT
      (gfbQuery gpbAx k' (gpwImp (gpbCon K) (gpwEv X gfbDB Tree.ff))) Tree.ff) :
    Tree.Eval (gpbP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gpbC1_eval k k' K X Tree.tt).2 h1) (gpbD_tt gpwSearchT gpbAx k' K).eval)
    (gpbI_run X).eval ((gpbC2_eval k' K X Tree.ff).2 h2)

theorem gpbSearch1_tt (k : Nat) (s : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gpbAx k s) Tree.tt ↔ gpwPrv gpbAx k s := by
  have h := gpwSearchT_tt (Ax := gpbAx) (kN := gpwN k) (s := s)
  rw [gpwVal_N] at h
  exact h

theorem gpbSearch1_ff (k : Nat) (s : Tree) :
    Tree.Eval gpwSearchT (gfbQuery gpbAx k s) Tree.ff ↔ ¬ gpwPrv gpbAx k s := by
  have h := gpwSearchT_ff (Ax := gpbAx) (kN := gpwN k) (s := s)
  rw [gpwVal_N] at h
  exact h

theorem gpbTT_ne_FF : Tree.tt ≠ Tree.ff := by simp [Tree.tt, Tree.ff]

/-- **PrudentBot cooperates exactly when `S₁` proves within `k` that the opponent
cooperates with it and `S₂` proves within `k'` that the opponent defects against
DefectBot.** -/
theorem gpbP_coop_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gpbP k k' K) X Tree.tt ↔
      gpwPrv gpbAx k (gpwEv X (gpbP k k' K) Tree.tt) ∧ gpbPrv2 K k' (gpwEv X gfbDB Tree.ff) := by
  constructor
  · intro h
    by_cases p1 : gpwPrv gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)
    · by_cases p2 : gpbPrv2 K k' (gpwEv X gfbDB Tree.ff)
      · exact ⟨p1, p2⟩
      · have hf := gpbP_run_ff2 ((gpbSearch1_tt k _).2 p1) ((gpbSearch2_ff K k' _).2 p2)
        exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
    · have hf := gpbP_run_ff1 (K := K) (k' := k') ((gpbSearch1_ff k _).2 p1)
      exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
  · rintro ⟨p1, p2⟩
    exact gpbP_run_tt ((gpbSearch1_tt k _).2 p1) ((gpbSearch2_tt K k' _).2 p2)

/-- **And defects otherwise.** -/
theorem gpbP_defect_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gpbP k k' K) X Tree.ff ↔
      ¬ (gpwPrv gpbAx k (gpwEv X (gpbP k k' K) Tree.tt) ∧ gpbPrv2 K k' (gpwEv X gfbDB Tree.ff)) := by
  constructor
  · intro h hc
    have ht := (gpbP_coop_iff k k' K X).2 hc
    exact gpbTT_ne_FF (Tree.Eval.det ht h)
  · intro h
    by_cases p1 : gpwPrv gpbAx k (gpwEv X (gpbP k k' K) Tree.tt)
    · have p2 : ¬ gpbPrv2 K k' (gpwEv X gfbDB Tree.ff) := fun p2 => h ⟨p1, p2⟩
      exact gpbP_run_ff2 ((gpbSearch1_tt k _).2 p1) ((gpbSearch2_ff K k' _).2 p2)
    · exact gpbP_run_ff1 ((gpbSearch1_ff k _).2 p1)

theorem gpbP_total (k k' K : Nat) (X : Tree) :
    Tree.Eval (gpbP k k' K) X Tree.tt ∨ Tree.Eval (gpbP k k' K) X Tree.ff := by
  by_cases h : gpwPrv gpbAx k (gpwEv X (gpbP k k' K) Tree.tt) ∧ gpbPrv2 K k' (gpwEv X gfbDB Tree.ff)
  · exact Or.inl ((gpbP_coop_iff k k' K X).2 h)
  · exact Or.inr ((gpbP_defect_iff k k' K X).2 h)

/-- **PrudentBot is unexploitable, for every opponent and all budgets.** -/
theorem gpbP_unexploitable (k k' K : Nat) (X : Tree) (h : Tree.Eval (gpbP k k' K) X Tree.tt) :
    Tree.Eval X (gpbP k k' K) Tree.tt := by
  have hp := ((gpbP_coop_iff k k' K X).1 h).1
  have ht : ∃ m, Tree.ap m X (gpbP k k' K) = some Tree.tt := gpwSound_prv gpbAx_true hp
  exact Tree.eval_iff_ap.2 ht

/-! ## The defining facts, inside `S₁` -/

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's cooperation clause, a theorem of `S₁`**:
`□_k (Y P ⇓ tt) ⇒ □_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ P Y ⇓ tt`. -/
theorem gpbP_defC (k k' K : Nat) (Y : Tree) :
    gpwPrv gpbAx (1000 * (gpbP k k' K).size + 500 * Y.size + 300000)
      (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt))
        (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff)))
          (gpwEv (gpbP k k' K) Y Tree.tt))) := by
  obtain ⟨n1, hn1, hq1⟩ := gpbQ1_run gpwSearchT gpbAx k k' K Y
  obtain ⟨n2, hn2, hq2⟩ := gpbQ2_run gpbAx k' K Y
  have a : gpwPrv gpbAx _ (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gpbAx k (gpwEv Y (gpbP k k' K) Tree.tt)) Tree.tt)) :=
    gpbAx_R1 (gpwN k) (gpwEv Y (gpbP k k' K) Tree.tt)
  have c := gpbSH (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) hq1) a
  have d := gpbSH
    (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (Tree.EvalC.k (gpbD gpwSearchT gpbAx k' K) Y))
    c (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (gpbD_tt gpwSearchT gpbAx k' K))
  have b : gpwPrv gpbAx _ (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff)))
      (gpwEv gpwSearchT (gfbQuery gpbAx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) Tree.tt)) :=
    gpbAx_R1 (gpwN k') (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))
  have e := gpbSH
    (gpbRunH (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) hq2) b
  have f := gpbSH2 d (gpwPrv_run (Ax := gpbAx) (gpbI_run Y)) e
  refine gpwPrv_mono ?_ f
  simp only [gpbP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's first defection clause, a theorem of `S₁`**:
`(□_k (Y P ⇓ tt) ⇒ ⊥) ⇒ P Y ⇓ ff`, by R3. -/
theorem gpbP_defD1 (k k' K : Nat) (Y : Tree) :
    gpwPrv gpbAx (1000 * (gpbP k k' K).size + 500 * Y.size + 300000)
      (gpwImp (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf)
        (gpwEv (gpbP k k' K) Y Tree.ff)) := by
  obtain ⟨n1, hn1, hq1⟩ := gpbQ1_run gpwSearchT gpbAx k k' K Y
  have a : gpwPrv gpbAx _ (gpwImp (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf)
      (gpwEv gpwSearchT (gfbQuery gpbAx k (gpwEv Y (gpbP k k' K) Tree.tt)) Tree.ff)) :=
    gpbAx_R3 (gpwN k) (gpwEv Y (gpbP k k' K) Tree.tt)
  have c := gpbSH
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf) hq1) a
  have d := gpbSH
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf)
      (Tree.EvalC.k (gpbD gpwSearchT gpbAx k' K) Y))
    c (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf) (gpbD_ff gpwSearchT gpbAx k' K))
  have f := gpbSH d
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf) (gpbI_run Y))
    (gpbRunH (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k Tree.ff Y))
  refine gpwPrv_mono ?_ f
  simp only [gpbP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's second defection clause, a theorem of `S₁`**:
`□_k (Y P ⇓ tt) ⇒ (□_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ ⊥) ⇒ P Y ⇓ ff`, by R1 and R3. -/
theorem gpbP_defD2 (k k' K : Nat) (Y : Tree) :
    gpwPrv gpbAx (1000 * (gpbP k k' K).size + 500 * Y.size + 300000)
      (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt))
        (gpwImp (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) .leaf)
          (gpwEv (gpbP k k' K) Y Tree.ff))) := by
  obtain ⟨n1, hn1, hq1⟩ := gpbQ1_run gpwSearchT gpbAx k k' K Y
  obtain ⟨n2, hn2, hq2⟩ := gpbQ2_run gpbAx k' K Y
  have a : gpwPrv gpbAx _ (gpwImp (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt))
      (gpwEv gpwSearchT (gfbQuery gpbAx k (gpwEv Y (gpbP k k' K) Tree.tt)) Tree.tt)) :=
    gpbAx_R1 (gpwN k) (gpwEv Y (gpbP k k' K) Tree.tt)
  have c := gpbSH (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) hq1) a
  have d := gpbSH
    (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (Tree.EvalC.k (gpbD gpwSearchT gpbAx k' K) Y))
    c (gpbRunH (gpwBx k (gpwEv Y (gpbP k k' K) Tree.tt)) (gpbD_tt gpwSearchT gpbAx k' K))
  have b : gpwPrv gpbAx _
      (gpwImp (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) .leaf)
        (gpwEv gpwSearchT (gfbQuery gpbAx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) Tree.ff)) :=
    gpbAx_R3 (gpwN k') (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))
  have e := gpbSH
    (gpbRunH (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) .leaf)
      (Tree.EvalC.k gpwSearchT Y))
    (gpbRunH (gpwImp (gpwBx k' (gpwImp (gpbCon K) (gpwEv Y gfbDB Tree.ff))) .leaf) hq2) b
  have f := gpbSH2 d (gpwPrv_run (Ax := gpbAx) (gpbI_run Y)) e
  refine gpwPrv_mono ?_ f
  simp only [gpbP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

/-! ## Size -/

/-- The size of PrudentBot without its numerals. -/
def gpbPc : Nat := (gpbP 0 0 0).size - 8 * (gpwN 0).size

/-- **PrudentBot's size** grows only through its numerals: `⌜k⌝` five times
(twice in its query builder, three times inside the selector's second
query) and `⌜4k⌝` three times. -/
theorem gpbPB_size (k : Nat) :
    (gpbPB k).size = gpbPc + 5 * (gpwN k).size + 3 * (gpwN (4 * k)).size := by
  unfold gpbPc gpbPB
  simp only [gpbP, gpbPBOf, gpbP1, gpbC1, gpbQ1, gpbV1, gpbQ1B, gpbPBE, gpbD, gpbC2, gpbQ2, gpbQ2B,
    gpbI, gpbCon, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbDB, gpwImp, gpwBx, gpwQ, gpwBox, Tree.size, Tree.tt, Tree.ff]
  generalize gpwSearchT.size = cS
  generalize gpbAx.size = cA
  omega

end Gat
end TreeCalculus
