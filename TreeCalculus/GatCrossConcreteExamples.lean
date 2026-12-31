/-
# Literal scheme distinction and actual low-budget search witnesses

**`gh14Box_index_inj`** extracts the named scheme from its literal box
code, even with different grades and sentences. **`gh14Checkers_distinct`**
shows the actual compiled checkers return different conclusions on the
same one-node certificate. **`gh14Private_searches`** exhibits their four
actual private-atom search outcomes at budget one.
**`gh14NonvacuousCooperation`** combines distinct low-budget theories with
an inhabited unequal-budget pair of actual cooperative bot runs.

Not proved here. The separate Games theorem supplies the explicit foreign
reflection certificates. No single conjunction Henkin or runtime bound is
added by these examples.
-/
import TreeCalculus.GatCrossConcreteGames
import TreeCalculus.GatCrossConcreteObstruction

namespace TreeCalculus
namespace Gat

theorem gh14SearchOf_inj {S : Tree} {i j : Bool}
    (h : gh14SearchOf S i=gh14SearchOf S j) : i=j := by
  cases i <;> cases j
  · rfl
  · exact False.elim (gh14Search_distinct S h)
  · exact False.elim (gh14Search_distinct S h.symm)
  · rfl

/-- The scheme parameter occurs in the syntax, independently of the reader. -/
theorem gh14Box_index_inj {S φ ψ : Tree} {i j : Bool} {k l : Nat}
    (h : gh14Box S i k φ=gh14Box S j l ψ) : i=j := by
  unfold gh14Box gh14Q gbe14OwnQ gpwEv at h
  exact gh14SearchOf_inj (Tree.fork.inj (Tree.fork.inj h).2).1

theorem gh14Checker_private (i : Bool) :
    Tree.Eval (gh14Checker i) .leaf (gpwOptT (gh14Private i) (.stem .leaf)) := by
  have ho : gbe14OwnChk (gh14SearchOf gh14SearchT i) .leaf=none := rfl
  have hr := gbe14OwnChkT_rel (gh14SearchOf gh14SearchT i) .leaf
  have he : gbe14OwnChkT (gh14SearchOf gh14SearchT i) .leaf=.leaf := by
    simpa only [ho,gpwRelO] using hr
  have hh : gh14ChkT gh14SearchT i .leaf=gpwOptT (gh14Private i) (.stem .leaf) := by
    simp only [gh14ChkT.eq_def,he,gh14DispatchT.eq_def]
  simpa only [hh] using gh14Checker_eval i .leaf

theorem gh14Checkers_distinct : gh14Checker false≠gh14Checker true := by
  intro h
  have hf := gh14Checker_private false
  have ht := gh14Checker_private true
  rw [h] at hf
  have he := Tree.Eval.det hf ht
  have ha : gh14Atom 0=gh14Atom 1 := by
    simpa only [gpwOptT,gh14Private,Bool.false_eq_true,ite_false,ite_true,
      Tree.stem.injEq,Tree.fork.injEq,and_true] using he
  have hn := gh14Atom_inj ha
  cases hn

/-- These are runs of the two compiled closed searches, not only distinct ambient readers. -/
theorem gh14Private_searches :
    Tree.Eval (gh14SearchOf gh14SearchT false) (.fork (gpwN 1) (gh14Atom 0)) Tree.tt ∧
    Tree.Eval (gh14SearchOf gh14SearchT true) (.fork (gpwN 1) (gh14Atom 0)) Tree.ff ∧
    Tree.Eval (gh14SearchOf gh14SearchT true) (.fork (gpwN 1) (gh14Atom 1)) Tree.tt ∧
    Tree.Eval (gh14SearchOf gh14SearchT false) (.fork (gpwN 1) (gh14Atom 1)) Tree.ff := by
  obtain ⟨h0,n0,h1,n1⟩ := gh14Private_separation gh14SearchT
  refine ⟨(gh14Search_tt _ _ _).2 ?_,(gh14Search_ff _ _ _).2 ?_,
    (gh14Search_tt _ _ _).2 ?_,(gh14Search_ff _ _ _).2 ?_⟩
  · simpa only [gpwVal_N] using h0
  · simpa only [gpwVal_N] using n0
  · simpa only [gpwVal_N] using h1
  · simpa only [gpwVal_N] using n1

/-- A closed inhabited end-to-end witness, retaining the actual scheme distinction. -/
theorem gh14NonvacuousCooperation :
    gh14Checker false≠gh14Checker true ∧
    gh14Prv gh14SearchT false 1 (gh14Atom 0) ∧ ¬gh14Prv gh14SearchT true 1 (gh14Atom 0) ∧
    gh14Prv gh14SearchT true 1 (gh14Atom 1) ∧ ¬gh14Prv gh14SearchT false 1 (gh14Atom 1) ∧
    ∃ k l, k≠l ∧
      Tree.Eval (gh14Bot gh14SearchT false k) (gh14Bot gh14SearchT true l) Tree.tt ∧
      Tree.Eval (gh14Bot gh14SearchT true l) (gh14Bot gh14SearchT false k) Tree.tt := by
  obtain ⟨h0,n0,h1,n1⟩ := gh14Private_separation gh14SearchT
  obtain ⟨_,hlt,hl,hr⟩ := gh14AtThreshold
  refine ⟨gh14Checkers_distinct,h0,n0,h1,n1,
    8*gh14Threshold gh14SearchT,gh14Threshold gh14SearchT,?_,hl,hr⟩
  omega

end Gat
end TreeCalculus
