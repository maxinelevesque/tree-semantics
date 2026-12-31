/-
# The actual two indexed searches and simultaneous soundness

**`gh14Fixed`** proves the finite root template passes its own literal final
code to the indexed checker. **`gh14Search_tt`**, **`gh14Search_ff`** and
**`gh14Search_total`** establish actual bounded-search behavior.
**`gh14Sound`** discharges both hypotheses of the simultaneous guarded-size
induction. **`gh14Box_true`** is independent of the reader's axiom scheme.

Not proved here. Runtime efficiency, greatest-fixed-point common knowledge
and a single conjunction Henkin sentence are not asserted.
-/
import TreeCalculus.GatCrossConcreteProg
import TreeCalculus.GatCrossConcreteSound

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gh14CoreT : Tree := Tree.fxEntry gh14Prog 46

def gh14Body : Tree.Expr (Option (Option Empty)) :=
  .app (.const gh14CoreT) (gpvMkF (gfbSelfE (.var none)) (.var (some none)))

def gh14W : Tree := Tree.Expr.lam gfbE0 (Tree.Expr.abs gh14Body)

def gh14SearchT : Tree := gfbSelf gh14W

theorem gh14Fixed (q r : Tree) : Tree.Eval gh14SearchT q r ↔
    Tree.Eval gh14CoreT (.fork gh14SearchT q) r := by
  have h1 : Tree.Eval gh14W q (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) gh14Body) :=
    Tree.Expr.lam_spec (Tree.Expr.lam_ev _ _)
  have ha : Tree.Expr.Ev (Tree.Expr.ext (Tree.Expr.ext gfbE0 q) gh14W)
      (gpvMkF (gfbSelfE (.var none)) (.var (some none))) (.fork gh14SearchT q) :=
    (gpvMkF_ev (gfbSelfE_ev (Tree.Expr.EvC.var none)) (Tree.Expr.EvC.var (some none))).ev
  constructor
  · intro h
    unfold gh14SearchT gfbSelf at h
    cases h with
    | s hw hk hb =>
      cases hk
      have he := Tree.Eval.det hw h1
      subst he
      have ev := Tree.Expr.lam_spec_conv hb
      cases ev with
      | app hf harg hr =>
        cases hf
        have he := Tree.Expr.Ev.det harg ha
        subst he
        exact hr
  · intro h
    have h2 : Tree.Eval (Tree.Expr.lam (Tree.Expr.ext gfbE0 q) gh14Body) gh14W r :=
      Tree.Expr.lam_spec (Tree.Expr.Ev.app (Tree.Expr.Ev.const gh14CoreT) ha h)
    exact Tree.Eval.s h1 (Tree.Eval.k gh14W q) h2

theorem gh14Core_eval (S : Tree) (i : Bool) (kN φ : Tree) :
    Tree.Eval gh14CoreT (.fork S (.fork (gh14Index i) (.fork kN φ)))
      (gtBool (gh14SearchB S i kN φ)) :=
  ((Tree.fxCompile_exact gh14Prog gh14Prog_wf (f := 46) (body := gh14RootF) rfl).2 _ _).1
    (gh14Root_run S i (.fork kN φ) _ (gh14Search_run S i kN φ))

theorem gh14Search_eval (i : Bool) (kN φ : Tree) :
    Tree.Eval (gh14SearchOf gh14SearchT i) (.fork kN φ)
      (gtBool (gh14SearchB gh14SearchT i kN φ)) :=
  (gh14SearchOf_eval _ _ _ _).2 ((gh14Fixed _ _).2 (gh14Core_eval _ _ _ _))

theorem gh14Search_tt (i : Bool) (kN φ : Tree) :
    Tree.Eval (gh14SearchOf gh14SearchT i) (.fork kN φ) Tree.tt ↔
      gh14Prv gh14SearchT i (gpwVal kN) φ := by
  constructor
  · intro h
    have he := Tree.Eval.det h (gh14Search_eval i kN φ)
    cases hb : gh14SearchB gh14SearchT i kN φ
    · rw [hb] at he;cases he
    · exact gh14SearchB_iff.1 hb
  · intro h
    have he := gh14Search_eval i kN φ
    rw [gh14SearchB_iff.2 h] at he
    exact he

theorem gh14Search_ff (i : Bool) (kN φ : Tree) :
    Tree.Eval (gh14SearchOf gh14SearchT i) (.fork kN φ) Tree.ff ↔
      ¬ gh14Prv gh14SearchT i (gpwVal kN) φ := by
  constructor
  · intro h hp
    have he := Tree.Eval.det h ((gh14Search_tt _ _ _).2 hp)
    cases he
  · intro hn
    have he := gh14Search_eval i kN φ
    cases hb : gh14SearchB gh14SearchT i kN φ
    · simpa only [hb,gtBool,Tree.ff] using he
    · exact False.elim (hn (gh14SearchB_iff.1 hb))

/-- Indexed searches are Boolean and total on all raw inputs, including malformed queries. -/
theorem gh14Search_total (i : Bool) (q : Tree) :
    Tree.Eval (gh14SearchOf gh14SearchT i) q Tree.tt ∨
      Tree.Eval (gh14SearchOf gh14SearchT i) q Tree.ff := by
  cases q with
  | leaf =>
    right
    apply (gh14SearchOf_eval _ _ _ _).2
    apply (gh14Fixed _ _).2
    apply ((Tree.fxCompile_exact gh14Prog gh14Prog_wf (f := 46) (body := gh14RootF) rfl).2 _ _).1
    apply gh14Root_run
    unfold gh14SearchF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | stem q =>
    right
    apply (gh14SearchOf_eval _ _ _ _).2
    apply (gh14Fixed _ _).2
    apply ((Tree.fxCompile_exact gh14Prog gh14Prog_wf (f := 46) (body := gh14RootF) rfl).2 _ _).1
    apply gh14Root_run
    unfold gh14SearchF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | fork kN φ =>
    have he := gh14Search_eval i kN φ
    cases hb : gh14SearchB gh14SearchT i kN φ
    · exact Or.inr (by simpa only [hb,gtBool,Tree.ff] using he)
    · exact Or.inl (by simpa only [hb,gtBool,Tree.tt] using he)

theorem gh14Sound {i : Bool} {k : Nat} {φ : Tree}
    (h : gh14Prv gh14SearchT i k φ) : gpwTrue gpbAx φ :=
  gh14Sound_of_search gh14SearchT gh14Search_tt gh14Search_total h

/-- Both literal code and semantic meaning identify the named scheme, independently of the reader. -/
theorem gh14Box_true (R : Tree) (i : Bool) (k : Nat) (φ : Tree) :
    gpwTrue R (gh14Box gh14SearchT i k φ) ↔ gh14Prv gh14SearchT i k φ := by
  simpa only [gh14Box,gpwVal_N] using gh14Q_true_of_search gh14SearchT R gh14Search_tt i (gpwN k) φ

theorem gh14SearchOf_size (S : Tree) (i : Bool) :
    (gh14SearchOf S i).size=S.size+(gh14Index i).size+gtiI.size+9 := by
  simp only [gh14SearchOf,gh14PairT,gfbComp,Tree.size]
  omega

theorem gh14Box_size (S : Tree) (i : Bool) (k : Nat) (φ : Tree) :
    (gh14Box S i k φ).size=(gh14SearchOf S i).size+(gpwN k).size+φ.size+8 := by
  simp only [gh14Box,gh14Q,gbe14OwnQ,gpwEv,Tree.size,Tree.tt]
  omega

theorem gh14Search_distinct (S : Tree) : gh14SearchOf S false≠gh14SearchOf S true := by
  simp [gh14SearchOf,gh14PairT,gfbComp,gh14Index,gtBool]

/-- The actual checker tree for each scheme, with its exact literal root parameter. -/
def gh14Checker (i : Bool) : Tree :=
  gfbComp (Tree.fxEntry gh14Prog 40)
    (gfbComp (gh14PairT gh14SearchT) (gh14PairT (gh14Index i)))

theorem gh14Checker_eval (i : Bool) (t : Tree) :
    Tree.Eval (gh14Checker i) t (gh14ChkT gh14SearchT i t) := by
  have hq := gfbComp_eval (gh14Pair_run (gh14Index i) t).eval
    (gh14Pair_run gh14SearchT (.fork (gh14Index i) t)).eval
  have hc := ((Tree.fxCompile_exact gh14Prog gh14Prog_wf (f := 40) (body := gh14ChkF) rfl).2 _ _).1
    (gh14ChkT_run gh14SearchT i t)
  exact gfbComp_eval hq hc

end Gat
end TreeCalculus
