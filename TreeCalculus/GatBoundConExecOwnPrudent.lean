/-
# Own-search PrudentBot with the own-consistency second query

The second query is `OwnCon_K ⇒ opponent DB ⇓ ff`, using the separately
identified own checker and its own consistency sentence. The old `gpwBx`
meaning is unchanged. Cooperation, defection, totality and the cheap object
cooperation/first-defection clauses refer to actual closed tree programs.

**`gbe14OPP_coop_iff`** characterizes cooperation by an own proof of the
opponent's cooperation and an own proof of `OwnCon_K ⇒ opponent DB ⇓ ff`.
**`gbe14OPP_defC`** and **`gbe14OPP_defD1`** give actual object cooperation
and first-defection clauses at cost `10000*|P| + 10000*|Y| + 1000000`.
**`gbe14OPP_DB`**, **`gbe14OPP_CB`** prove the two constant-bot defections.

Not proved here. Self/mutual cooperation and an explicit nonempty
sixteen-cell threshold are further obligations.
-/
import TreeCalculus.GatBoundConExecOwnProof

namespace TreeCalculus
namespace Gat

def gbe14OwnPrv2 (K n : Nat) (φ : Tree) : Prop :=
  gbe14OwnPrv gbe14OwnSearchT n (gpwImp (gbe14OwnCon gbe14OwnSearchT K) φ)

theorem gbe14OwnCon_true (K : Nat) : gpwTrue gpbAx (gbe14OwnCon gbe14OwnSearchT K) := by
  intro h
  exact gbe14OwnConsistent K ((gbe14OwnBox_true _ _).1 h)

theorem gbe14OwnPrv2_sound {K n : Nat} {φ : Tree} (h : gbe14OwnPrv2 K n φ) : gpwTrue gpbAx φ :=
  (gbe14OwnSound h) (gbe14OwnCon_true K)

theorem gbe14OwnBotSearch_tt (k : Nat) (φ : Tree) :
    Tree.Eval gbe14OwnBotSearchT (gfbQuery .leaf k φ) Tree.tt ↔
      gbe14OwnPrv gbe14OwnSearchT k φ := by
  rw [gbe14OwnBotSearch_eval,gbe14OwnSearch_tt,gpwVal_N]

theorem gbe14OwnBotSearch_ff (k : Nat) (φ : Tree) :
    Tree.Eval gbe14OwnBotSearchT (gfbQuery .leaf k φ) Tree.ff ↔
      ¬ gbe14OwnPrv gbe14OwnSearchT k φ := by
  rw [gbe14OwnBotSearch_eval,gbe14OwnSearch_ff,gpwVal_N]

theorem gbe14OwnBotSearch2_tt (K k : Nat) (φ : Tree) :
    Tree.Eval gbe14OwnBotSearchT
      (gfbQuery .leaf k (gpwImp (gbe14OwnCon gbe14OwnSearchT K) φ)) Tree.tt ↔
      gbe14OwnPrv2 K k φ := gbe14OwnBotSearch_tt _ _

theorem gbe14OwnBotSearch2_ff (K k : Nat) (φ : Tree) :
    Tree.Eval gbe14OwnBotSearchT
      (gfbQuery .leaf k (gpwImp (gbe14OwnCon gbe14OwnSearchT K) φ)) Tree.ff ↔
      ¬ gbe14OwnPrv2 K k φ := gbe14OwnBotSearch_ff _ _

theorem gbe14OwnR1P (k : Nat) (φ : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (500*(gbe14OwnSearchT.size+(gpwN k).size+φ.size)+100000)
      (gpwImp (gbe14OwnBox gbe14OwnSearchT k φ)
        (gpwEv gbe14OwnBotSearchT (gfbQuery .leaf k φ) Tree.tt)) :=
  gbe14OwnInclude (gbsInclude (gbe14OwnBot_R1 k φ))

theorem gbe14OwnRun {f x v : Tree} {n : Nat} (h : Tree.EvalC f x v n) :
    gbe14OwnPrv gbe14OwnSearchT (n+f.size+x.size+8) (gpwEv f x v) :=
  gbe14OwnInclude (gbsInclude (gpwPrv_run (Ax := gpbAx) h))

def gbe14OPQ2B (A : Tree) (k' K : Nat) : Tree.Expr (Option Empty) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k'))
    (gfbImpE (.const ((gbe14OwnCon gbe14OwnSearchT) K)) (gfbEvE (.var none) (.const gfbDB) (.const Tree.ff))))

/-- The second query builder. -/
def gbe14OPQ2 (A : Tree) (k' K : Nat) : Tree := Tree.Expr.lam gfbE0 (gbe14OPQ2B A k' K)
/-- The second condition: the search after the second query builder. -/
def gbe14OPC2 (S A : Tree) (k' K : Nat) : Tree := gfbComp S (gbe14OPQ2 A k' K)
/-- The selector: `tt ↦ C₂`, `ff ↦ K ff`. -/
def gbe14OPD (S A : Tree) (k' K : Nat) : Tree :=
  .fork (.fork (.fork .leaf Tree.ff) (.fork .leaf (gbe14OPC2 S A k' K))) .leaf
/-- The identity, `△ (△ (△ △)) △` (four steps). -/
def gbe14OPI : Tree := .fork (.stem (.stem .leaf)) .leaf

/-- PrudentBot rebuilt from the self `w` of its first query builder. -/
def gbe14OPPBE (S A : Tree) (k' K : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (gfbStemE (gpvMkF (.const (.stem (.fork .leaf (gbe14OPD S A k' K))))
      (gpvMkF (.const (.stem (.fork .leaf S))) (gfbSelfE (.var none))))) (.const gbe14OPI)

/-- The first query's body, in `y` (the opponent) and `w` (the self). -/
def gbe14OPQ1B (S A : Tree) (k k' K : Nat) : Tree.Expr (Option (Option Empty)) :=
  gpvMkF (.const A) (gpvMkF (.const (gpwN k))
    (gfbEvE (.var (some none)) (gbe14OPPBE S A k' K) (.const Tree.tt)))

/-- `λy. λw.` the first query. -/
def gbe14OPV1 (S A : Tree) (k k' K : Nat) : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs (gbe14OPQ1B S A k k' K))
/-- The first query builder, a fixed point. -/
def gbe14OPQ1 (S A : Tree) (k k' K : Nat) : Tree := gfbSelf (gbe14OPV1 S A k k' K)
/-- The first condition: the search after the first query builder. -/
def gbe14OPC1 (S A : Tree) (k k' K : Nat) : Tree := gfbComp S (gbe14OPQ1 S A k k' K)
/-- `D ∘ C₁`. -/
def gbe14OPP1 (S A : Tree) (k k' K : Nat) : Tree := gfbComp (gbe14OPD S A k' K) (gbe14OPC1 S A k k' K)
/-- PrudentBot for a search tree and a scheme: `X ↦ D (C₁ X) X`. -/
def gbe14OPPBOf (S A : Tree) (k k' K : Nat) : Tree := .fork (.stem (gbe14OPP1 S A k k' K)) gbe14OPI

/-- **PrudentBot**, with budgets `k` (the own checker) and `k'` (the own consistency extension), and `Con_K`. -/
def gbe14OPP (k k' K : Nat) : Tree := gbe14OPPBOf gbe14OwnBotSearchT Tree.leaf k k' K

/-- **PrudentBot of the games**: both budgets `k`, and `Con_{4k}`. -/
def gbe14OPPB (k : Nat) : Tree := gbe14OPP k k (4 * k)

/-! ## The cheap runs -/

theorem gbe14OPQ1_run (S A : Tree) (k k' K : Nat) (Y : Tree) : ∃ n, n ≤ 3000 ∧
    Tree.EvalC (gbe14OPQ1 S A k k' K) Y (gfbQuery A k (gpwEv Y (gbe14OPPBOf S A k k' K) Tree.tt)) n := by
  have hy : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gbe14OPV1 S A k k' K))
      (.var (some none)) Y 0 := Tree.Expr.EvC.var _
  have hw : Tree.Expr.EvC (Tree.Expr.ext (Tree.Expr.ext gfbE0 Y) (gbe14OPV1 S A k k' K))
      (.var none) (gbe14OPV1 S A k k' K) 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k))
    (gfbEvE_ev hy
      (gpvMkF_ev (gfbStemE_ev (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf (gbe14OPD S A k' K))))
        (gpvMkF_ev (Tree.Expr.EvC.const (.stem (.fork .leaf S))) (gfbSelfE_ev hw))))
        (Tree.Expr.EvC.const gbe14OPI))
      (Tree.Expr.EvC.const Tree.tt)))
  have h1 : Tree.EvalC (gbe14OPV1 S A k k' K) Y (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gbe14OPQ1B S A k k' K))
      (gfbAbsCost (gbe14OPQ1B S A k k' K) + Tree.Expr.overhead (Tree.Expr.abs (gbe14OPQ1B S A k k' K))) :=
    Tree.Expr.lam_cost (gfbAbs_cost (Tree.Expr.ext gfbE0 Y) (gbe14OPQ1B S A k k' K))
  have h2 : Tree.EvalC (Tree.Expr.lam (Tree.Expr.ext gfbE0 Y) (gbe14OPQ1B S A k k' K)) (gbe14OPV1 S A k k' K)
      (gfbQuery A k (gpwEv Y (gbe14OPPBOf S A k k' K) Tree.tt)) _ :=
    Tree.Expr.lam_cost hb
  have h3 := gfbSelf_run h1 h2
  refine ⟨_, ?_, h3⟩
  simp only [gbe14OPQ1B, gbe14OPPBE, gfbEvE, gfbSelfE, gfbStemE, gpvMkF, gfbAbsCost, Tree.Expr.abs,
    Tree.Expr.overhead]
  omega

theorem gbe14OPQ2_run (A : Tree) (k' K : Nat) (X : Tree) : ∃ n, n ≤ 500 ∧
    Tree.EvalC (gbe14OPQ2 A k' K) X (gfbQuery A k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv X gfbDB Tree.ff))) n := by
  have hx : Tree.Expr.EvC (Tree.Expr.ext gfbE0 X) (.var none) X 0 := Tree.Expr.EvC.var _
  have hb := gpvMkF_ev (Tree.Expr.EvC.const A) (gpvMkF_ev (Tree.Expr.EvC.const (gpwN k'))
    (gfbImpE_ev (Tree.Expr.EvC.const ((gbe14OwnCon gbe14OwnSearchT) K))
      (gfbEvE_ev hx (Tree.Expr.EvC.const gfbDB) (Tree.Expr.EvC.const Tree.ff))))
  have h : Tree.EvalC (gbe14OPQ2 A k' K) X (gfbQuery A k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv X gfbDB Tree.ff))) _ :=
    Tree.Expr.lam_cost hb
  refine ⟨_, ?_, h⟩
  simp only [gbe14OPQ2B, gfbImpE, gfbEvE, gpvMkF, Tree.Expr.overhead]
  omega

theorem gbe14OPD_tt (S A : Tree) (k' K : Nat) : Tree.EvalC (gbe14OPD S A k' K) Tree.tt (gbe14OPC2 S A k' K) 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k _ _)

theorem gbe14OPD_ff (S A : Tree) (k' K : Nat) : Tree.EvalC (gbe14OPD S A k' K) Tree.ff (.fork .leaf Tree.ff) 1 :=
  Tree.EvalC.tleaf _ _ _

theorem gbe14OPI_run (Y : Tree) : Tree.EvalC gbe14OPI Y Y 4 :=
  Tree.EvalC.s (Tree.EvalC.stem _ _) (Tree.EvalC.leaf _) (Tree.EvalC.k _ _)

/-! ## Behaviour -/

theorem gbe14OPC1_eval (k k' K : Nat) (X r : Tree) :
    Tree.Eval (gbe14OPC1 gbe14OwnBotSearchT Tree.leaf k k' K) X r ↔
      Tree.Eval gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv X (gbe14OPP k k' K) Tree.tt)) r := by
  obtain ⟨_, _, hQ'⟩ := gbe14OPQ1_run gbe14OwnBotSearchT Tree.leaf k k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbe14OPC2_eval (k' K : Nat) (X r : Tree) :
    Tree.Eval (gbe14OPC2 gbe14OwnBotSearchT Tree.leaf k' K) X r ↔
      Tree.Eval gbe14OwnBotSearchT (gfbQuery Tree.leaf k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv X gfbDB Tree.ff))) r := by
  obtain ⟨_, _, hQ'⟩ := gbe14OPQ2_run Tree.leaf k' K X
  have hQ := hQ'.eval
  constructor
  · intro h
    obtain ⟨q, h1, h2⟩ := gfbComp_inv h
    have e := Tree.Eval.det h1 hQ
    subst e
    exact h2
  · intro h
    exact gfbComp_eval hQ h

theorem gbe14OPP_run_tt {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv X (gbe14OPP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gbe14OwnBotSearchT
      (gfbQuery Tree.leaf k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv X gfbDB Tree.ff))) Tree.tt) :
    Tree.Eval (gbe14OPP k k' K) X Tree.tt :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14OPC1_eval k k' K X Tree.tt).2 h1) (gbe14OPD_tt gbe14OwnBotSearchT Tree.leaf k' K).eval)
    (gbe14OPI_run X).eval ((gbe14OPC2_eval k' K X Tree.tt).2 h2)

theorem gbe14OPP_run_ff1 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv X (gbe14OPP k k' K) Tree.tt)) Tree.ff) :
    Tree.Eval (gbe14OPP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14OPC1_eval k k' K X Tree.ff).2 h1) (gbe14OPD_ff gbe14OwnBotSearchT Tree.leaf k' K).eval)
    (gbe14OPI_run X).eval (Tree.Eval.k _ _)

theorem gbe14OPP_run_ff2 {k k' K : Nat} {X : Tree}
    (h1 : Tree.Eval gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv X (gbe14OPP k k' K) Tree.tt)) Tree.tt)
    (h2 : Tree.Eval gbe14OwnBotSearchT
      (gfbQuery Tree.leaf k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv X gfbDB Tree.ff))) Tree.ff) :
    Tree.Eval (gbe14OPP k k' K) X Tree.ff :=
  Tree.Eval.s
    (gfbComp_eval ((gbe14OPC1_eval k k' K X Tree.tt).2 h1) (gbe14OPD_tt gbe14OwnBotSearchT Tree.leaf k' K).eval)
    (gbe14OPI_run X).eval ((gbe14OPC2_eval k' K X Tree.ff).2 h2)

/-- **PrudentBot cooperates exactly when the own checker proves within `k` that the opponent
cooperates with it and the own checker plus own consistency proves within `k'` that the opponent defects against
DefectBot.** -/
theorem gbe14OPP_coop_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbe14OPP k k' K) X Tree.tt ↔
      gbe14OwnPrv gbe14OwnSearchT k (gpwEv X (gbe14OPP k k' K) Tree.tt) ∧ gbe14OwnPrv2 K k' (gpwEv X gfbDB Tree.ff) := by
  constructor
  · intro h
    by_cases p1 : gbe14OwnPrv gbe14OwnSearchT k (gpwEv X (gbe14OPP k k' K) Tree.tt)
    · by_cases p2 : gbe14OwnPrv2 K k' (gpwEv X gfbDB Tree.ff)
      · exact ⟨p1, p2⟩
      · have hf := gbe14OPP_run_ff2 ((gbe14OwnBotSearch_tt k _).2 p1) ((gbe14OwnBotSearch2_ff K k' _).2 p2)
        exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
    · have hf := gbe14OPP_run_ff1 (K := K) (k' := k') ((gbe14OwnBotSearch_ff k _).2 p1)
      exact absurd (Tree.Eval.det h hf) gpbTT_ne_FF
  · rintro ⟨p1, p2⟩
    exact gbe14OPP_run_tt ((gbe14OwnBotSearch_tt k _).2 p1) ((gbe14OwnBotSearch2_tt K k' _).2 p2)

/-- **And defects otherwise.** -/
theorem gbe14OPP_defect_iff (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbe14OPP k k' K) X Tree.ff ↔
      ¬ (gbe14OwnPrv gbe14OwnSearchT k (gpwEv X (gbe14OPP k k' K) Tree.tt) ∧ gbe14OwnPrv2 K k' (gpwEv X gfbDB Tree.ff)) := by
  constructor
  · intro h hc
    have ht := (gbe14OPP_coop_iff k k' K X).2 hc
    exact gpbTT_ne_FF (Tree.Eval.det ht h)
  · intro h
    by_cases p1 : gbe14OwnPrv gbe14OwnSearchT k (gpwEv X (gbe14OPP k k' K) Tree.tt)
    · have p2 : ¬ gbe14OwnPrv2 K k' (gpwEv X gfbDB Tree.ff) := fun p2 => h ⟨p1, p2⟩
      exact gbe14OPP_run_ff2 ((gbe14OwnBotSearch_tt k _).2 p1) ((gbe14OwnBotSearch2_ff K k' _).2 p2)
    · exact gbe14OPP_run_ff1 ((gbe14OwnBotSearch_ff k _).2 p1)

theorem gbe14OPP_total (k k' K : Nat) (X : Tree) :
    Tree.Eval (gbe14OPP k k' K) X Tree.tt ∨ Tree.Eval (gbe14OPP k k' K) X Tree.ff := by
  by_cases h : gbe14OwnPrv gbe14OwnSearchT k (gpwEv X (gbe14OPP k k' K) Tree.tt) ∧ gbe14OwnPrv2 K k' (gpwEv X gfbDB Tree.ff)
  · exact Or.inl ((gbe14OPP_coop_iff k k' K X).2 h)
  · exact Or.inr ((gbe14OPP_defect_iff k k' K X).2 h)

/-- **PrudentBot is unexploitable, for every opponent and all budgets.** -/
theorem gbe14OPP_unexploitable (k k' K : Nat) (X : Tree) (h : Tree.Eval (gbe14OPP k k' K) X Tree.tt) :
    Tree.Eval X (gbe14OPP k k' K) Tree.tt := by
  have hp := ((gbe14OPP_coop_iff k k' K X).1 h).1
  have ht : ∃ m, Tree.ap m X (gbe14OPP k k' K) = some Tree.tt := gbe14OwnSound hp
  exact Tree.eval_iff_ap.2 ht

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's cooperation clause, a theorem of the own checker**:
`□_k (Y P ⇓ tt) ⇒ □_{k'} (Con_K ⇒ Y DB ⇓ ff) ⇒ P Y ⇓ tt`. -/
theorem gbe14OPP_defC (k k' K : Nat) (Y : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (10000 * (gbe14OPP k k' K).size + 10000 * Y.size + 1000000)
      (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt))
        (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff)))
          (gpwEv (gbe14OPP k k' K) Y Tree.tt))) := by
  obtain ⟨n1, hn1, hq1⟩ := gbe14OPQ1_run gbe14OwnBotSearchT Tree.leaf k k' K Y
  obtain ⟨n2, hn2, hq2⟩ := gbe14OPQ2_run Tree.leaf k' K Y
  have a : gbe14OwnPrv gbe14OwnSearchT _ (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt))
      (gpwEv gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) Tree.tt)) :=
    gbe14OwnR1P k (gpwEv Y (gbe14OPP k k' K) Tree.tt)
  have c := gbe14OwnSH (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) (Tree.EvalC.k gbe14OwnBotSearchT Y))
    (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) hq1) a
  have d := gbe14OwnSH
    (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) (Tree.EvalC.k (gbe14OPD gbe14OwnBotSearchT Tree.leaf k' K) Y))
    c (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) (gbe14OPD_tt gbe14OwnBotSearchT Tree.leaf k' K))
  have b : gbe14OwnPrv gbe14OwnSearchT _ (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff)))
      (gpwEv gbe14OwnBotSearchT (gfbQuery Tree.leaf k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff))) Tree.tt)) :=
    gbe14OwnR1P k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff))
  have e := gbe14OwnSH
    (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff))) (Tree.EvalC.k gbe14OwnBotSearchT Y))
    (gbe14OwnRunH ((gbe14OwnBox gbe14OwnSearchT) k' (gpwImp ((gbe14OwnCon gbe14OwnSearchT) K) (gpwEv Y gfbDB Tree.ff))) hq2) b
  have f := gbe14OwnSH2 d (gbe14OwnRun (gbe14OPI_run Y)) e
  refine gbe14OwnPrv_mono ?_ f
  simp only [gbe14OPP, gbe14OPPBOf, gbe14OPP1, gbe14OPC1, gbe14OPQ1, gbe14OPV1, gbe14OPQ1B, gbe14OPPBE, gbe14OPD, gbe14OPC2, gbe14OPQ2, gbe14OPQ2B,
    gbe14OPI, gbe14OwnCon, gbe14OwnBox, gbe14OwnQ, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gbe14OwnBox, gbe14OwnQ, Tree.size, Tree.tt, Tree.ff]
  omega

set_option maxHeartbeats 1000000 in
/-- **PrudentBot's first defection clause, a theorem of the own checker**:
`(□_k (Y P ⇓ tt) ⇒ ⊥) ⇒ P Y ⇓ ff`, by R3. -/
theorem gbe14OPP_defD1 (k k' K : Nat) (Y : Tree) :
    gbe14OwnPrv gbe14OwnSearchT (10000 * (gbe14OPP k k' K).size + 10000 * Y.size + 1000000)
      (gpwImp (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf)
        (gpwEv (gbe14OPP k k' K) Y Tree.ff)) := by
  obtain ⟨n1, hn1, hq1⟩ := gbe14OPQ1_run gbe14OwnBotSearchT Tree.leaf k k' K Y
  have a : gbe14OwnPrv gbe14OwnSearchT _ (gpwImp (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf)
      (gpwEv gbe14OwnBotSearchT (gfbQuery Tree.leaf k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) Tree.ff)) :=
    gbe14OwnBot_R3 k (gpwEv Y (gbe14OPP k k' K) Tree.tt)
  have c := gbe14OwnSH
    (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k gbe14OwnBotSearchT Y))
    (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf) hq1) a
  have d := gbe14OwnSH
    (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf)
      (Tree.EvalC.k (gbe14OPD gbe14OwnBotSearchT Tree.leaf k' K) Y))
    c (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf) (gbe14OPD_ff gbe14OwnBotSearchT Tree.leaf k' K))
  have f := gbe14OwnSH d
    (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf) (gbe14OPI_run Y))
    (gbe14OwnRunH (gpwImp ((gbe14OwnBox gbe14OwnSearchT) k (gpwEv Y (gbe14OPP k k' K) Tree.tt)) .leaf) (Tree.EvalC.k Tree.ff Y))
  refine gbe14OwnPrv_mono ?_ f
  simp only [gbe14OPP, gbe14OPPBOf, gbe14OPP1, gbe14OPC1, gbe14OPQ1, gbe14OPV1, gbe14OPQ1B, gbe14OPPBE, gbe14OPD, gbe14OPC2, gbe14OPQ2, gbe14OPQ2B,
    gbe14OPI, gbe14OwnCon, gbe14OwnBox, gbe14OwnQ, gfbComp, gfbSelf, gfbEvE, gfbImpE, gfbSelfE, gfbStemE, gpvMkF, Tree.Expr.abs,
    Tree.Expr.lam, gfbQuery, gfbDB, gpwEv, gpwImp, gbe14OwnBox, gbe14OwnQ, Tree.size, Tree.tt, Tree.ff]
  omega

/-- Own PrudentBot defects against DB at every budget. -/
theorem gbe14OPP_DB (k k' K : Nat) : Tree.Eval (gbe14OPP k k' K) gfbDB Tree.ff := by
  apply (gbe14OPP_defect_iff _ _ _ _).2
  rintro ⟨h,_⟩
  have he := Tree.Eval.det (Tree.eval_iff_ap.2 (gbe14OwnSound h))
    (Tree.Eval.k Tree.ff (gbe14OPP k k' K))
  cases he

/-- Own consistency makes the second query sound, excluding CB. -/
theorem gbe14OPP_CB (k k' K : Nat) : Tree.Eval (gbe14OPP k k' K) gfbCB Tree.ff := by
  apply (gbe14OPP_defect_iff _ _ _ _).2
  rintro ⟨_,h⟩
  have he := Tree.Eval.det (Tree.eval_iff_ap.2 (gbe14OwnPrv2_sound h))
    (Tree.Eval.k Tree.tt gfbDB)
  cases he

def gbe14OPc : Nat := (gbe14OPP 0 0 0).size - 8*(gpwN 0).size

theorem gbe14OPP_size (k k' K : Nat) :
    (gbe14OPP k k' K).size = gbe14OPc + 2*(gpwN k).size + 3*(gpwN k').size + 3*(gpwN K).size := by
  unfold gbe14OPc
  simp only [gbe14OPP,gbe14OPPBOf,gbe14OPP1,gbe14OPC1,gbe14OPQ1,gbe14OPV1,gbe14OPQ1B,
    gbe14OPPBE,gbe14OPD,gbe14OPC2,gbe14OPQ2,gbe14OPQ2B,gbe14OPI,gbe14OwnCon,gbe14OwnBox,
    gbe14OwnQ,gfbComp,gfbSelf,gfbEvE,gfbImpE,gfbSelfE,gfbStemE,gpvMkF,Tree.Expr.abs,
    Tree.Expr.lam,gfbDB,gpwImp,gpwEv,Tree.size,Tree.tt,Tree.ff]
  omega


end Gat
end TreeCalculus
