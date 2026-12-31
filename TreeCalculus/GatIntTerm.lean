/-
# Generalized algebraic theories: the intensional term model, complete for every judgement

With the intensional reading of `GatInt` (`GyModel.HoldsI`: sorts denote
objects with their own equality), **every judgement form is complete, sort
equations included**: for a well-formed presentation `P`,
`Derivable P J ↔ gyValid P J` for every `J` (`gy_complete`). Extensionally
this fails for sort equations (`gw_sortEq_incomplete`); here the
counterexample of `GatHoldsWFSortEq` is not valid (`gy_emptyEq_not_valid`).

**The intensional term model** (`gyTerm P Γ`). Elements are terms and objects
are sort expressions (syntax). The object of `S` at argument terms `as` is the
sort expression `S(as)`; two objects are equal when `Γ ⊢ A = B` is derivable;
`t` and `u` are equal elements of `A` when `Γ ⊢ t = u : A` is derivable. Its
underlying extensional model is the term model `gqModel P Γ` of
`GatTermModel`, on the nose (`gyTerm_toModel`), and the object of a scoped
sort expression at an environment `ρ` is its instance `A[ρ]` (`gyTerm_sty`).
For a well-formed `P` and a derivable `Γ` it is an intensional model
(`gyTerm_isIModel`): symmetry and transitivity are the rules, transport is
conversion, a sort symbol sends equal arguments to equal sorts by congruence,
and a sort axiom holds by the axiom rule, at an environment of its context
(which is a substitution, by presupposition).

**Completeness.** For a sort equation: validity gives `Γ ⊢ A` and `Γ ⊢ B`
(through the extensional models, `gyValid_gw`, and `gw_sort_iff_valid`), so
`⊢ Γ`; in the term model over `Γ`, at the generic environment
`var 0, …, var (n-1)`, the objects of `A` and `B` are `A` and `B` themselves,
and their equality there is the derivability of `Γ ⊢ A = B`
(`gy_sortEq_complete`). Here the extensional argument fails: two sorts with no
terms have the same (empty) element relation, but they are different objects
unless their equality is derivable. For every other form intensional and
extensional validity coincide (`gwValid_gy`, `gyValid_gw`), and completeness
is the sixth round's `gw_complete` (whose countermodels are the term model and
its lift with a junk element, read intensionally).

**The example.** In `gwEmptyEqPres` (sorts `A`, `B`, axioms
`x : A ⊢ A = B` and `y : B ⊢ A = B`), `⊢ A = B` is valid extensionally and
not derivable. In the closed intensional term model `A` and `B` have no
elements, so their element relations agree, but they are different objects
(`⊢ A = B` is not derivable), so `⊢ A = B` fails there
(`gy_emptyEq_separates`) and is not intensionally valid.

* **`gyTerm`**, `gyTerm_toModel`, `gyTerm_sty`
* **`gyTerm_isIModel`**           **`P.WF → ⊢ Γ → (gyTerm P Γ).IsIModel P`**
* `gyTerm_tyEq_gen`               at the generic environment, equality of the objects of scoped
                                  `A`, `B` is derivability of `Γ ⊢ A = B`
* **`gy_sortEq_complete`**        **`P.WF → gyValid P (Γ ⊢ A = B) → Derivable P (Γ ⊢ A = B)`**
* **`gy_complete`**               **`P.WF → (Derivable P J ↔ gyValid P J)`**, for every judgement `J`
* `gy_valid_iff_gw`               for every form but sort equations, `gyValid ↔ gwValid`
* `gy_sortEq_valid_iff`           for sort equations, `gyValid ↔ Derivable`, while `gwValid` is
                                  `gw_sortEq_valid_iff'`
* **`gy_emptyEq_separates`**, **`gy_emptyEq_not_valid`**, `gy_emptyEq_gap`
                                  the extensional counterexample, separated intensionally

Not proved here. Validity quantifies over intensional models with elements
and objects in `Type`, as `gwValid` does over universes in `Type`. Everything
assumes `P.WF`. The completeness proof for forms other than sort equations
goes through the extensional models; no new countermodel is needed there.
-/
import TreeCalculus.GatInt

namespace TreeCalculus
namespace Gat

/-! ## The intensional term model -/

/-- **The intensional term model of `P` over `Γ`**: elements are terms,
objects are sort expressions; the object of `S` at `as` is `S(as)`; objects
are equal when their equality is derivable in `Γ`, elements when theirs is. -/
def gyTerm (P : Pres) (Γ : Ctx) : GyModel Tm Srt where
  ty S as := ⟨S, as⟩
  tyEq A B := Derivable P (.sortEq Γ A B)
  el A t u := Derivable P (.tmEq Γ t u A)
  op f ts := .op f ts

/-- Its underlying extensional model is the term model of `GatTermModel`. -/
theorem gyTerm_toModel (P : Pres) (Γ : Ctx) : (gyTerm P Γ).toModel = gqModel P Γ := rfl

section
variable {P : Pres} {Γ : Ctx}

/-- In the intensional term model a scoped sort expression denotes its
instance. -/
theorem gyTerm_sty (ρ : List Tm) (A : Srt) (hA : A.scoped ρ.length = true) :
    (gyTerm P Γ).sty A ρ = A.subst ρ := by
  show (⟨A.sym, (gqModel P Γ).evL ρ A.args⟩ : Srt) = ⟨A.sym, Tm.substL ρ A.args⟩
  rw [gqEvL ρ A.args hA, Tm.substL_eq_map]

/-- **The intensional term model is an intensional model**, for a
well-formed presentation and a derivable context. -/
theorem gyTerm_isIModel (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) : (gyTerm P Γ).IsIModel P where
  tySymm _ _ h := Derivable.sortSymm h
  tyTrans _ _ _ h1 h2 := Derivable.sortTrans h1 h2
  elSymm _ _ _ _ h := Derivable.symm h
  elTrans _ _ _ _ _ h1 h2 := Derivable.trans h1 h2
  transport _ _ h _ _ :=
    ⟨fun e => Derivable.convEq e h, fun e => Derivable.convEq e (Derivable.sortSymm h)⟩
  decl := by
    intro k D hk
    have hsc := Pres.scoped_of_WF hP
    have hD := Pres.scoped_get hsc hk
    have hM := (gqModel_isModel hP hΓ).decl k D hk
    cases D with
    | sort Θ =>
      simp only [Decl.scoped] at hD
      intro ρ ρ' hρ
      exact Derivable.sortCong hk ((gqEnvRel_iff hsc hΓ hD ρ ρ').1 hρ)
    | op Θ B => exact hM
    | ax Θ l r A => exact hM
    | sortAx Θ A B =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ hρ
      have he := (gqEnvRel_iff hsc hΓ hD.1.1 ρ ρ).1 hρ
      have hl : ρ.length = Θ.length := (Derivable.scoped hsc he).1
      have hp := gm_presup hP he
      simp only [gmPreM] at hp
      show Derivable P (.sortEq Γ ((gyTerm P Γ).sty A ρ) ((gyTerm P Γ).sty B ρ))
      rw [gyTerm_sty ρ A (by rw [hl]; exact hD.1.2), gyTerm_sty ρ B (by rw [hl]; exact hD.2)]
      exact Derivable.sortAx hk hp.1

/-- At the generic environment, the objects of scoped sort expressions are
equal exactly when their equality is derivable. -/
theorem gyTerm_tyEq_gen {A B : Srt} (hA : A.scoped Γ.length = true)
    (hB : B.scoped Γ.length = true) :
    (gyTerm P Γ).tyEq ((gyTerm P Γ).sty A (gmIds Γ.length)) ((gyTerm P Γ).sty B (gmIds Γ.length)) ↔
      Derivable P (.sortEq Γ A B) := by
  rw [gyTerm_sty (gmIds Γ.length) A (by rw [gm_ids_length]; exact hA),
    gyTerm_sty (gmIds Γ.length) B (by rw [gm_ids_length]; exact hB),
    gm_srt_subst_ids A hA, gm_srt_subst_ids B hB]
  exact Iff.rfl

/-! ## Completeness for every judgement -/

/-- **Completeness for sort equations**: in a well-formed presentation, an
intensionally valid sort equation is derivable. -/
theorem gy_sortEq_complete (hP : P.WF) {A B : Srt} (H : gyValid P (.sortEq Γ A B)) :
    Derivable P (.sortEq Γ A B) := by
  have HW := gyValid_gw H
  have hA : Derivable P (.sort Γ A) := by
    refine (gw_sort_iff_valid hP).2 ?_
    intro V _ M hM
    exact (HW V M hM).1
  have hB : Derivable P (.sort Γ B) := by
    refine (gw_sort_iff_valid hP).2 ?_
    intro V _ M hM
    exact (HW V M hM).2.1
  have hsc := Pres.scoped_of_WF hP
  have hΓ : Derivable P (.ctx Γ) := ggCtxOf hA
  have hAsc : A.scoped Γ.length = true := Derivable.scoped hsc hA
  have hBsc : B.scoped Γ.length = true := Derivable.scoped hsc hB
  have h := (H Tm Srt (gyTerm P Γ) (gyTerm_isIModel hP hΓ)).2.2 (gmIds Γ.length) (gqGen_env hP hΓ)
  exact (gyTerm_tyEq_gen hAsc hBsc).1 h

/-- **Completeness and soundness for every judgement form.** In a
well-formed presentation, a judgement of any form (context, telescope, sort,
typing, term equation, sort equation, argument list) is derivable iff it holds
with its presuppositions in every intensional model. -/
theorem gy_complete (hP : P.WF) {J : Judgement} : Derivable P J ↔ gyValid P J := by
  constructor
  · exact gy_sound_valid hP
  · intro H
    cases J with
    | sortEq Γ A B => exact gy_sortEq_complete hP H
    | tele => exact (gw_tele_iff_valid hP).2 (gyValid_gw H)
    | sort => exact (gw_sort_iff_valid hP).2 (gyValid_gw H)
    | tm => exact (gw_tm_iff_valid hP).2 (gyValid_gw H)
    | tmEq => exact (gw_tmEq_iff_valid hP).2 (gyValid_gw H)
    | args => exact (gw_args_iff_valid hP).2 (gyValid_gw H)
    | argsEq => exact (gw_argsEq_iff_valid hP).2 (gyValid_gw H)

/-- For every form but sort equations, intensional and extensional validity
agree. -/
theorem gy_valid_iff_gw {J : Judgement} (hJ : ∀ Γ A B, J ≠ .sortEq Γ A B) :
    gyValid P J ↔ gwValid P J :=
  ⟨gyValid_gw, gwValid_gy hJ⟩

/-- For sort equations, intensional validity is derivability (compare
`gw_sortEq_valid_iff'`, where extensional validity is strictly weaker). -/
theorem gy_sortEq_valid_iff (hP : P.WF) {A B : Srt} :
    gyValid P (.sortEq Γ A B) ↔ Derivable P (.sortEq Γ A B) :=
  (gy_complete hP).symm

end

/-! ## The extensional counterexample, separated -/

/-- **The intensional term model separates the two empty sorts** of
`gwEmptyEqPres`: in the closed term model neither `A` nor `B` has an element
(so their element relations agree), yet they are not equal objects, and
`⊢ A = B` does not hold there. Extensionally, `⊢ A = B` is valid. -/
theorem gy_emptyEq_separates :
    (∀ x y, ¬ (gyTerm gwEmptyEqPres []).el gwEA x y) ∧
      (∀ x y, ¬ (gyTerm gwEmptyEqPres []).el gwEB x y) ∧
      ¬ (gyTerm gwEmptyEqPres []).tyEq gwEA gwEB ∧
      (gyTerm gwEmptyEqPres []).IsIModel gwEmptyEqPres ∧
      ¬ (gyTerm gwEmptyEqPres []).HoldsI gwEmptyEqPres (.sortEq [] gwEA gwEB) ∧
      gwValid gwEmptyEqPres (.sortEq [] gwEA gwEB) := by
  have hne : ¬ (gyTerm gwEmptyEqPres []).tyEq gwEA gwEB := by
    intro h
    exact absurd (gwEmptyEq_inv (J := .sortEq [] gwEA gwEB) h rfl) (by decide)
  refine ⟨fun x y h => gwEmptyEq_inv (J := .tmEq [] x y gwEA) h rfl,
    fun x y h => gwEmptyEq_inv (J := .tmEq [] x y gwEB) h rfl, hne,
    gyTerm_isIModel gwEmptyEqPres_wf .teleNil, ?_, gw_sortEq_incomplete.2.2.2.1⟩
  intro h
  exact hne (h.2.2 [] (by simp [Model.envRel]))

/-- **The extensional counterexample is not intensionally valid.** -/
theorem gy_emptyEq_not_valid : ¬ gyValid gwEmptyEqPres (.sortEq [] gwEA gwEB) := by
  intro H
  exact gw_sortEq_incomplete.2.2.2.2 ((gy_complete gwEmptyEqPres_wf).2 H)

/-- The gap between the two semantics, on one judgement: valid
extensionally, not intensionally. -/
theorem gy_emptyEq_gap :
    gwValid gwEmptyEqPres (.sortEq [] gwEA gwEB) ∧ ¬ gyValid gwEmptyEqPres (.sortEq [] gwEA gwEB) :=
  ⟨gw_sortEq_incomplete.2.2.2.1, gy_emptyEq_not_valid⟩

end Gat
end TreeCalculus
