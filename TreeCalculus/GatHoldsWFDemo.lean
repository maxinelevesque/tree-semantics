/-
# Generalized algebraic theories: the reading with presuppositions, on examples

Small checks of `Model.HoldsWF` (`GatHoldsWF`) against `Model.Holds`
(`GatModel`), on the counterexamples that motivated it and on the theories of
monoids and categories (`GatExamples`).

* **`gw_fam_sort`**: the sort judgement `⊢ F(c)` with `c` undeclared, which
  holds in every model for `Holds` (`gq_sort_incomplete`), fails for
  `HoldsWF` in the model whose relations are all empty (`gwEmptyModel`): its
  argument would have to be an element of `O`.
* **`gw_undeclared_var`**: with no declarations, `x : A ⊢ x : A` for an
  undeclared sort `A` is valid for `Holds` (`gqValid`) and not for `HoldsWF`,
  and not derivable. This is why `gq_tm_iff` needs `⊢ Γ` and `gw_tm_iff` does
  not.
* **`gw_mon_arity`**: in monoids, `⊢ M(e)` (the carrier sort applied to an
  argument it does not take) holds in every model for `Holds` and in none for
  `HoldsWF`.
* `gw_cat_ctx`, `gw_cat_hom`: `a b : Ob, f : Hom a b` is a valid context and
  `a b : Ob ⊢ Hom(a, b)` a valid sort judgement, by soundness.
* **`gw_cat_bad`**: `a : Ob, f : Hom(a, a) ⊢ Hom(f, a)` uses a morphism where
  an object is expected. In the one-object category `(ℕ, +, 0)`
  (`Examples.Cat.monCat`, objects `{0}`, morphisms all of `ℕ`) it holds for
  `Holds` and fails for `HoldsWF` at `a = 0`, `f = 1`; so it is not valid and
  not derivable.

Not proved here. The demos only refute or confirm particular judgements; the
general results are in `GatHoldsWF` and `GatHoldsWFSortEq` (where the sort
equation counterexample `gw_sortEq_incomplete` is). `gwEmptyModel` is proved
here to model presentations containing only sort declarations
(`gwEmptyModel_isModel`; a sufficient condition, not a necessary one).
-/
import TreeCalculus.GatHoldsWFSortEq
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat

/-- The model over `Unit` in which every relation is empty. -/
def gwEmptyModel : Model Unit := ⟨fun _ _ _ _ => False, fun _ _ => ()⟩

/-- It is a model of every presentation made of sort declarations only. -/
theorem gwEmptyModel_isModel {P : Pres}
    (hP : ∀ (k : Nat) (D : Decl), P[k]? = some D → ∃ Δ, D = Decl.sort Δ) :
    gwEmptyModel.IsModel P where
  symm := fun _ _ _ _ h => h
  trans := fun _ _ _ _ _ h _ => h
  decl := by
    intro k D hk
    obtain ⟨Δ, rfl⟩ := hP k D hk
    intro _ _ _ _ _
    exact Iff.rfl

/-- **`gq_sort_incomplete` is refuted by `HoldsWF`**: `⊢ F(c)`, `c` undeclared,
holds in every model for `Holds`, is not valid for `HoldsWF`, and is not
derivable. -/
theorem gw_fam_sort :
    (∀ (V : Type) [Inhabited V] (M : Model V), M.Holds (.sort [] ⟨1, [.op 5 []]⟩)) ∧
      ¬ gwValid gqFamPres (.sort [] ⟨1, [.op 5 []]⟩) ∧
      ¬ Derivable gqFamPres (.sort [] ⟨1, [.op 5 []]⟩) := by
  refine ⟨gq_sort_incomplete.1, ?_, gq_sort_incomplete.2⟩
  intro H
  have hM : gwEmptyModel.IsModel gqFamPres := gwEmptyModel_isModel (by
    intro k D hk
    rcases k with _ | _ | k <;> simp [gqFamPres] at hk <;> subst hk <;> exact ⟨_, rfl⟩)
  obtain ⟨Δ, hS, hm⟩ := (H Unit gwEmptyModel hM).2.1
  have h1 := hm [] [] (by simp [Model.envRel])
  simp [gqFamPres] at hS
  subst hS
  simp [Model.envRel, Model.argsRel, Model.srel, gwEmptyModel] at h1

/-- **An undeclared sort in the context**: with no declarations,
`x : A ⊢ x : A` is valid for `Holds`, not valid for `HoldsWF`, and not
derivable. -/
theorem gw_undeclared_var :
    gqValid [] (.tm [⟨0, []⟩] (.var 0) ⟨0, []⟩) ∧
      ¬ gwValid [] (.tm [⟨0, []⟩] (.var 0) ⟨0, []⟩) ∧
      ¬ Derivable [] (.tm [⟨0, []⟩] (.var 0) ⟨0, []⟩) := by
  have hwf : Pres.WF [] := by
    intro k D hk
    simp at hk
  have hno : ¬ gwValid [] (.tm [⟨0, []⟩] (.var 0) ⟨0, []⟩) := by
    intro H
    have hM : gwEmptyModel.IsModel [] := gwEmptyModel_isModel (by intro k D hk; simp at hk)
    obtain ⟨Δ, hS, _⟩ := (H Unit gwEmptyModel hM).1.2.1
    simp at hS
  refine ⟨?_, hno, fun h => hno ?_⟩
  · intro V _ M _ ρ ρ' hρ
    simp only [Model.ev_var]
    exact M.argsRel_get hρ (by simp)
  · intro V _ M hM
    exact Model.gw_sound hwf hM h

/-- **Monoids: the carrier sort at a wrong arity.** `⊢ M(e)` holds in every
model for `Holds`, in no model for `HoldsWF`, and is not derivable. -/
theorem gw_mon_arity :
    (∀ (V : Type) [Inhabited V] (M : Model V), M.Holds (.sort [] ⟨0, [Examples.Mon.e]⟩)) ∧
      (∀ (V : Type) [Inhabited V] (M : Model V),
        ¬ M.HoldsWF Examples.Mon.pres (.sort [] ⟨0, [Examples.Mon.e]⟩)) ∧
      ¬ Derivable Examples.Mon.pres (.sort [] ⟨0, [Examples.Mon.e]⟩) := by
  have hbad : ∀ (V : Type) [Inhabited V] (M : Model V),
      ¬ M.HoldsWF Examples.Mon.pres (.sort [] ⟨0, [Examples.Mon.e]⟩) := by
    intro V _ M h
    obtain ⟨Δ, hS, hm⟩ := h.2.1
    have h1 := hm [] [] (by simp [Model.envRel])
    simp [Examples.Mon.pres] at hS
    subst hS
    simp [Model.envRel, Model.argsRel] at h1
  refine ⟨?_, hbad, fun h => hbad Tm (gqModel Examples.Mon.pres []) ?_⟩
  · intro V _ M ρ ρ' h x y
    cases ρ with
    | nil =>
      cases ρ' with
      | nil => exact Iff.rfl
      | cons _ _ => simp [Model.envRel, Model.argsRel] at h
    | cons _ _ => cases ρ' <;> simp [Model.envRel, Model.argsRel] at h
  · exact Model.gw_sound Examples.Mon.pres_wf
      (gqModel_isModel Examples.Mon.pres_wf .teleNil) h

/-- **Categories: `a b : Ob, f : Hom a b` is a valid context.** -/
theorem gw_cat_ctx : gwValid Examples.Cat.pres (.ctx Examples.Cat.Γf) := by
  have h : Derivable Examples.Cat.pres (.ctx Examples.Cat.Γf) :=
    check_sound _ (show check Examples.Cat.pres (.ctx Examples.Cat.Γf)
      (ctxD Examples.Cat.pres Examples.Cat.Γf) = true by decide +kernel)
  intro V _ M hM
  exact Model.gw_sound Examples.Cat.pres_wf hM h

/-- **Categories: `a b : Ob ⊢ Hom(a, b)` is valid.** -/
theorem gw_cat_hom : gwValid Examples.Cat.pres
    (.sort [Examples.Cat.Ob, Examples.Cat.Ob] (Examples.Cat.Hom (.var 0) (.var 1))) := by
  have h : Derivable Examples.Cat.pres
      (.sort [Examples.Cat.Ob, Examples.Cat.Ob] (Examples.Cat.Hom (.var 0) (.var 1))) :=
    check_sound _ (show check Examples.Cat.pres
      (.sort [Examples.Cat.Ob, Examples.Cat.Ob] (Examples.Cat.Hom (.var 0) (.var 1)))
      (sortD Examples.Cat.pres [Examples.Cat.Ob, Examples.Cat.Ob]
        (Examples.Cat.Hom (.var 0) (.var 1))) = true by decide +kernel)
  intro V _ M hM
  exact Model.gw_sound Examples.Cat.pres_wf hM h

/-- `a : Ob, f : Hom(a, a) ⊢ Hom(f, a)`: a morphism where an object is
expected. -/
def gwCatBad : Judgement :=
  .sort [Examples.Cat.Ob, Examples.Cat.Hom (.var 0) (.var 0)] (Examples.Cat.Hom (.var 1) (.var 0))

/-- **An ill-typed sort, seen by `HoldsWF` and not by `Holds`.** In the
one-object category `(ℕ, +, 0)`, `a : Ob, f : Hom(a, a) ⊢ Hom(f, a)` holds for
`Holds` (related environments are equal there) but not for `HoldsWF` (at
`a = 0`, `f = 1`, the argument `f = 1` is not an object); so it is not valid,
and not derivable. -/
theorem gw_cat_bad :
    Examples.Cat.monCat.toModel.Holds gwCatBad ∧
      ¬ Examples.Cat.monCat.toModel.HoldsWF Examples.Cat.pres gwCatBad ∧
      ¬ gwValid Examples.Cat.pres gwCatBad ∧ ¬ Derivable Examples.Cat.pres gwCatBad := by
  have hM := SetModel.toModel_isModel Examples.Cat.monCat_model
  have hbad : ¬ Examples.Cat.monCat.toModel.HoldsWF Examples.Cat.pres gwCatBad := by
    intro h
    obtain ⟨Δ, hS, hm⟩ := h.2.1
    have henv : Examples.Cat.monCat.toModel.envRel
        [Examples.Cat.Ob, Examples.Cat.Hom (.var 0) (.var 0)] [0, 1] [0, 1] := by
      simp [Model.envRel, Model.argsRel, Model.srel, SetModel.toModel, Examples.Cat.monCat,
        Examples.Cat.Ob, Examples.Cat.Hom]
    have h1 := hm [0, 1] [0, 1] henv
    simp [Examples.Cat.pres, Examples.Cat.Hom] at hS
    subst hS
    simp [Model.envRel, Model.argsRel, Model.srel, SetModel.toModel, Examples.Cat.monCat,
      Examples.Cat.Ob, Examples.Cat.Hom] at h1
  refine ⟨?_, hbad, fun H => hbad (H Nat _ hM),
    fun h => hbad (Model.gw_sound Examples.Cat.pres_wf hM h)⟩
  intro ρ ρ' hρ x y
  obtain ⟨rfl, _⟩ := (Examples.Cat.monCat.envRel_iff _ ρ ρ').1 hρ
  exact Iff.rfl

end Gat
end TreeCalculus
