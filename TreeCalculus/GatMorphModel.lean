/-
# Generalized algebraic theories: migration of models along morphisms

For a morphism `F : P → Q` and a model `M` of `Q`, the restricted model
`gmModel F M` (`F^* M`; the object part of the restriction functor Δ_F)
interprets a sort symbol of `P` as the relation
of its image sort and an operation symbol as the value of its image term,
both evaluated at the arguments. The value of a term of `P` in `F^* M` is the
value of its translation in `M` (`gm_ev`), and likewise for sorts and contexts
(`gm_srel`, `gm_envRel`), so a judgement holds in `F^* M` exactly when its
translation holds in `M` (`gm_holds`). If `F` is well formed then `F^* M` is a
model of `P` (`gm_isModel`): the conditions of `P`'s declarations are the
meanings of the obligations, which hold in `M` by soundness. Together with
soundness for `P` this gives a semantic transport that needs no regularity
(`gm_holds_of_derivable`): every model of `Q` satisfies the translation of
every judgement derivable in `P`. The same holds for models in sets
(`gmSetModel`, `gmSet_isModel`, `gmSet_holds`).

The image terms are evaluated with `Model.gmEvC`, which gives a variable
outside the arguments the value of `gmJunk`, matching the translation
`gmInst`; on scoped image terms it is ordinary evaluation (`gm_evC_eq_ev`).

* `Model.gmEvC`, `gm_ev_inst`, `gm_evC_eq_ev`   evaluation of instantiated terms
* `gmModel`, **`gm_ev`**, **`gm_srel`**, `gm_argsRel`, `gm_envRel`
                                  `⟦t⟧_{F^* M} = ⟦F t⟧_M`, and the same for sorts and contexts
* **`gm_holds`**                  **`(F^* M).Holds J ↔ M.Holds (gmJ F J)`**
* **`gm_isModel`**                **`gmWF P Q F → M.IsModel Q → (F^* M).IsModel P`**
* **`gm_holds_of_derivable`**     every model of `Q` satisfies the translation of every
                                  judgement derivable in `P`
* `gmSetModel`, `gmSetModel_toModel`, `gmSet_ev`, `gmSet_inSort`, `gmSet_inCtx`
* **`gmSet_isModel`**, **`gmSet_holds`**, `gmSet_holds_of_derivable`   the same for models in sets

Not proved here. `gmModel F` is only the object part of the restriction
functor Δ_F: no category of models is formalized here (homomorphisms of
models and the action of Δ_F on them are in `GatMigHom`). Its adjoints (Σ_F,
Π_F, free and cofree models along `F`) are not constructed here; `GatMigSigma`
builds Σ_F for extensions by equations. Functoriality of migration in
`F`, on values of terms, is in `GatMorphComp` on fitting terms only
(`gm_comp_ev`).
-/
import TreeCalculus.GatMorph
import TreeCalculus.GatModel

namespace TreeCalculus
namespace Gat

universe u

/-! ## Evaluation of instantiated terms -/

namespace Model

variable {V : Type u}

mutual
/-- Evaluation in which a variable outside the environment is the value of
`gmJunk` (rather than `default`): the evaluation that matches `gmInst`. -/
def gmEvC (M : Model V) (η : List V) : Tm → V
  | .var i => η.getD i (M.op 0 [])
  | .op g us => M.op g (gmEvCL M η us)
/-- `gmEvC` on a list. -/
def gmEvCL (M : Model V) (η : List V) : List Tm → List V
  | [] => []
  | u :: us => gmEvC M η u :: gmEvCL M η us
end

theorem gmEvCL_eq_map (M : Model V) (η : List V) : ∀ us, M.gmEvCL η us = us.map (M.gmEvC η)
  | [] => rfl
  | u :: us => by simp [gmEvCL, gmEvCL_eq_map M η us]

@[simp] theorem gmEvC_var (M : Model V) (η : List V) (i : Nat) :
    M.gmEvC η (.var i) = η.getD i (M.op 0 []) := by simp [gmEvC]

@[simp] theorem gmEvC_op (M : Model V) (η : List V) (g : Nat) (us : List Tm) :
    M.gmEvC η (.op g us) = M.op g (us.map (M.gmEvC η)) := by simp [gmEvC, gmEvCL_eq_map]

variable [Inhabited V]

mutual
/-- Evaluating `gmInst τ u` is evaluating `u` at the values of `τ`. -/
theorem gm_ev_inst (M : Model V) (ρ : List V) (τ : List Tm) : ∀ u : Tm,
    M.ev ρ (gmInst τ u) = M.gmEvC (M.evL ρ τ) u
  | .var i => by
    by_cases h : i < τ.length
    · simp only [gmInst_var, gmEvC_var]
      rw [evL_eq_map, gm_getD_map (M.ev ρ) τ i h gmJunk (M.op 0 [])]
    · have h1 : τ.length ≤ i := Nat.le_of_not_lt h
      have h2 : (M.evL ρ τ).length ≤ i := by simpa using h1
      simp only [gmInst_var, gmEvC_var]
      rw [gm_getD_out τ i h1, gm_getD_out _ i h2]
      simp [gmJunk]
  | .op g us => by
    simp only [gmInst_op, ev_op, gmEvC_op]
    rw [gm_evL_inst M ρ τ us]
theorem gm_evL_inst (M : Model V) (ρ : List V) (τ : List Tm) : ∀ us : List Tm,
    M.evL ρ (us.map (gmInst τ)) = us.map (M.gmEvC (M.evL ρ τ))
  | [] => by simp
  | u :: us => by
    simp only [List.map_cons, evL_cons]
    rw [gm_ev_inst M ρ τ u, gm_evL_inst M ρ τ us]
end

mutual
/-- On a term in scope, `gmEvC` is evaluation. -/
theorem gm_evC_eq_ev (M : Model V) {η : List V} : ∀ u : Tm, u.scoped η.length = true →
    M.gmEvC η u = M.ev η u
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  | .op g us, h => by
    simp only [Tm.scoped] at h
    simp only [gmEvC_op, ev_op]
    rw [gm_evCL_eq_evL M us h]
theorem gm_evCL_eq_evL (M : Model V) {η : List V} : ∀ us : List Tm,
    Tm.scopedL η.length us = true → us.map (M.gmEvC η) = M.evL η us
  | [], _ => by simp
  | u :: us, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, evL_cons]
    rw [gm_evC_eq_ev M u h.1, gm_evCL_eq_evL M us h.2]
end

end Model

/-! ## The restricted model -/

/-- **Migration of models** (`F^* M`): a sort symbol of `P` is the relation of
its image sort, an operation symbol the value of its image term, at the
arguments. -/
def gmModel {V : Type u} (F : GmMorph) (M : Model V) : Model V where
  rel S vs := M.rel (gmSortImg F S).sym ((gmSortImg F S).args.map (M.gmEvC vs))
  op f vs := M.gmEvC vs (gmOpImg F f)

section
variable {V : Type u} [Inhabited V] (F : GmMorph) (M : Model V)

mutual
/-- **Values in the restricted model are values of the translation.** -/
theorem gm_ev (ρ : List V) : ∀ t : Tm, (gmModel F M).ev ρ t = M.ev ρ (gmTm F t)
  | .var i => by simp
  | .op f ts => by
    rw [Model.ev_op, gmTm_op, Model.gm_ev_inst, gm_evL ρ ts]
    rfl
theorem gm_evL (ρ : List V) : ∀ ts : List Tm, (gmModel F M).evL ρ ts = M.evL ρ (ts.map (gmTm F))
  | [] => by simp
  | t :: ts => by
    rw [Model.evL_cons, List.map_cons, Model.evL_cons, gm_ev ρ t, gm_evL ρ ts]
end

/-- **Relations in the restricted model are relations of the translation.** -/
theorem gm_srel (A : Srt) (ρ : List V) : (gmModel F M).srel A ρ = M.srel (gmSrt F A) ρ := by
  have h : M.evL ρ ((gmSortImg F A.sym).args.map (gmInst (A.args.map (gmTm F)))) =
      (gmSortImg F A.sym).args.map (M.gmEvC (M.evL ρ (A.args.map (gmTm F)))) :=
    Model.gm_evL_inst M ρ _ _
  unfold Model.srel
  rw [gm_evL]
  simp only [gmModel, gmSrt, gmSrtInst]
  rw [h]

theorem gm_srel_apply (A : Srt) (ρ : List V) (x y : V) :
    (gmModel F M).srel A ρ x y = M.srel (gmSrt F A) ρ x y := by
  rw [gm_srel]

theorem gm_argsRel (η : List V) : ∀ (Δ : Ctx) (xs ys : List V),
    (gmModel F M).argsRel Δ η xs ys ↔ M.argsRel (gmCtx F Δ) η xs ys
  | [], xs, ys => by cases xs <;> cases ys <;> simp [Model.argsRel, gmCtx]
  | _ :: _, [], [] => by simp [Model.argsRel, gmCtx]
  | _ :: _, [], _ :: _ => by simp [Model.argsRel, gmCtx]
  | _ :: _, _ :: _, [] => by simp [Model.argsRel, gmCtx]
  | A :: Δ, x :: xs, y :: ys => by
    rw [Model.argsRel_cons_cons, gm_srel]
    exact and_congr Iff.rfl (gm_argsRel η Δ xs ys)

theorem gm_envRel (Γ : Ctx) (ρ ρ' : List V) :
    (gmModel F M).envRel Γ ρ ρ' ↔ M.envRel (gmCtx F Γ) ρ ρ' :=
  gm_argsRel F M ρ Γ ρ ρ'

theorem gm_ctx_subst {σ : List Tm} {Δ : Ctx} (h : Ctx.scoped σ.length Δ = true) :
    gmCtx F (Δ.map (Srt.subst σ)) = (gmCtx F Δ).map (Srt.subst (σ.map (gmTm F))) := by
  simp only [gmCtx, List.map_map]
  apply List.map_congr_left
  intro A hA
  exact gm_srt_subst F A (List.all_eq_true.1 h A hA)

/-- **A judgement holds in the restricted model exactly when its translation
holds in the model** (for `args` judgements, when the telescope is in scope of
the substitution). -/
theorem gm_holds {J : Judgement} (hJ : gmArgsOK J) : (gmModel F M).Holds J ↔ M.Holds (gmJ F J) := by
  cases J with
  | tele Γ Δ => simp [Model.Holds, gmJ]
  | sort Γ A => simp only [Model.Holds, gmJ, gm_envRel, gm_srel_apply]
  | tm Γ t A => simp only [Model.Holds, gmJ, gm_envRel, gm_srel_apply, gm_ev]
  | tmEq Γ t u A => simp only [Model.Holds, gmJ, gm_envRel, gm_srel_apply, gm_ev]
  | sortEq Γ A B => simp only [Model.Holds, gmJ, gm_envRel, gm_srel_apply]
  | args Γ σ ts Δ =>
    simp only [gmArgsOK] at hJ
    simp only [Model.Holds, gmJ, gm_envRel, gm_argsRel, gm_evL, gm_ctx_subst F hJ]
  | argsEq Γ σ ss ts Δ =>
    simp only [gmArgsOK] at hJ
    simp only [Model.Holds, gmJ, gm_envRel, gm_argsRel, gm_evL, gm_ctx_subst F hJ]

end

/-- **Migration of models**: along a well-formed morphism `F : P → Q`, the
restriction of a model of `Q` is a model of `P`. -/
theorem gm_isModel {V : Type u} [Inhabited V] {P Q : Pres} {F : GmMorph} {M : Model V}
    (hQ : Q.scoped = true) (hF : gmWF P Q F) (hM : M.IsModel Q) : (gmModel F M).IsModel P where
  symm := fun _ _ _ _ h => hM.symm _ _ _ _ h
  trans := fun _ _ _ _ _ h1 h2 => hM.trans _ _ _ _ _ h1 h2
  decl := by
    intro k D hk
    have hd := hF.2 k D hk
    have hs := Derivable.scoped hQ hd
    have H := Model.sound hQ hM hd
    cases D with
    | sort Δ =>
      intro ρ ρ' hρ x y
      rw [gm_envRel] at hρ
      have hl := M.argsRel_length hρ
      simp only [gmObl, Judgement.scoped] at hs
      simp only [gmObl, Model.Holds] at H
      have e : ∀ η : List V, η.length = (gmCtx F Δ).length →
          (gmModel F M).rel k η = M.srel (gmSortImg F k) η := by
        intro η hη
        simp only [gmModel, Model.srel]
        have hη' : Tm.scopedL η.length (gmSortImg F k).args = true := by rw [hη]; exact hs
        rw [Model.gm_evCL_eq_evL M (gmSortImg F k).args hη']
      rw [e ρ hl.1, e ρ' hl.2]
      exact H ρ ρ' hρ x y
    | op Δ B =>
      intro ρ ρ' hρ
      rw [gm_envRel] at hρ
      have hl := M.argsRel_length hρ
      simp only [gmObl, Judgement.scoped] at hs
      simp only [gmObl, Model.Holds] at H
      rw [gm_srel]
      show M.srel (gmSrt F B) ρ (M.gmEvC ρ (gmOpImg F k)) (M.gmEvC ρ' (gmOpImg F k))
      have s1 : (gmOpImg F k).scoped ρ.length = true := by rw [hl.1]; exact hs.1
      have s2 : (gmOpImg F k).scoped ρ'.length = true := by rw [hl.2]; exact hs.1
      rw [Model.gm_evC_eq_ev M _ s1, Model.gm_evC_eq_ev M _ s2]
      exact H ρ ρ' hρ
    | ax Δ l r A =>
      intro ρ hρ
      rw [gm_envRel] at hρ
      simp only [gmObl, Model.Holds] at H
      rw [gm_srel, gm_ev, gm_ev]
      exact H ρ hρ
    | sortAx Δ A B =>
      intro ρ hρ x y
      rw [gm_envRel] at hρ
      simp only [gmObl, Model.Holds] at H
      rw [gm_srel, gm_srel]
      exact H ρ hρ x y

/-- **Semantic transport**: along a well-formed morphism, every model of `Q`
satisfies the translation of every judgement derivable in `P`. No regularity
is needed. -/
theorem gm_holds_of_derivable {V : Type u} [Inhabited V] {P Q : Pres} {F : GmMorph} {M : Model V}
    (hP : P.scoped = true) (hQ : Q.scoped = true) (hF : gmWF P Q F) (hM : M.IsModel Q)
    {J : Judgement} (hJ : gmArgsOK J) (h : Derivable P J) : M.Holds (gmJ F J) :=
  (gm_holds F M hJ).1 (Model.sound hP (gm_isModel hQ hF hM) h)

/-! ## Models in sets -/

/-- Migration of a model in sets. Its model with equality relations is the
migration of the model with equality relations (`gmSetModel_toModel`). -/
def gmSetModel {V : Type u} (F : GmMorph) (N : SetModel V) : SetModel V where
  mem S vs x := N.mem (gmSortImg F S).sym ((gmSortImg F S).args.map (N.toModel.gmEvC vs)) x
  op f vs := N.toModel.gmEvC vs (gmOpImg F f)

section
variable {V : Type u} [Inhabited V] (F : GmMorph) (N : SetModel V)

omit [Inhabited V] in
theorem gmSetModel_toModel : (gmSetModel F N).toModel = gmModel F N.toModel := rfl

theorem gm_inSort_iff (N : SetModel V) (A : Srt) (ρ : List V) (x : V) :
    N.inSort A ρ x ↔ N.toModel.srel A ρ x x :=
  ⟨fun h => And.intro rfl h, fun h => And.right h⟩

theorem gmSet_ev (ρ : List V) (t : Tm) : (gmSetModel F N).ev ρ t = N.ev ρ (gmTm F t) := by
  show (gmSetModel F N).toModel.ev ρ t = N.toModel.ev ρ (gmTm F t)
  rw [gmSetModel_toModel]
  exact gm_ev F N.toModel ρ t

theorem gmSet_evL (ρ : List V) (ts : List Tm) :
    (gmSetModel F N).toModel.evL ρ ts = N.toModel.evL ρ (ts.map (gmTm F)) := by
  rw [gmSetModel_toModel]
  exact gm_evL F N.toModel ρ ts

theorem gmSet_inSort (A : Srt) (ρ : List V) (x : V) :
    (gmSetModel F N).inSort A ρ x ↔ N.inSort (gmSrt F A) ρ x := by
  rw [gm_inSort_iff, gm_inSort_iff, gmSetModel_toModel, gm_srel]

theorem gmSet_argsIn (η : List V) : ∀ (Δ : Ctx) (xs : List V),
    (gmSetModel F N).argsIn Δ η xs ↔ N.argsIn (gmCtx F Δ) η xs
  | [], xs => by cases xs <;> simp [SetModel.argsIn, gmCtx]
  | _ :: _, [] => by simp [SetModel.argsIn, gmCtx]
  | A :: Δ, x :: xs => by
    simp only [SetModel.argsIn, gmCtx, List.map_cons]
    rw [gmSet_inSort]
    exact and_congr Iff.rfl (gmSet_argsIn η Δ xs)

theorem gmSet_inCtx (Γ : Ctx) (ρ : List V) :
    (gmSetModel F N).inCtx Γ ρ ↔ N.inCtx (gmCtx F Γ) ρ :=
  gmSet_argsIn F N ρ Γ ρ

theorem gm_argsIn_length (N : SetModel V) {η : List V} : ∀ {Δ : Ctx} {xs : List V},
    N.argsIn Δ η xs → xs.length = Δ.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [SetModel.argsIn] at h
    simp [gm_argsIn_length N h.2]
  | [], _ :: _, h => by simp [SetModel.argsIn] at h
  | _ :: _, [], h => by simp [SetModel.argsIn] at h

/-- A judgement holds in the migrated model in sets exactly when its
translation holds. -/
theorem gmSet_holds {J : Judgement} (hJ : gmArgsOK J) :
    (gmSetModel F N).Holds J ↔ N.Holds (gmJ F J) := by
  cases J with
  | tele Γ Δ => simp [SetModel.Holds, gmJ]
  | sort Γ A => simp [SetModel.Holds, gmJ]
  | tm Γ t A => simp only [SetModel.Holds, gmJ, gmSet_inCtx, gmSet_inSort, gmSet_ev]
  | tmEq Γ t u A => simp only [SetModel.Holds, gmJ, gmSet_inCtx, gmSet_inSort, gmSet_ev]
  | sortEq Γ A B => simp only [SetModel.Holds, gmJ, gmSet_inCtx, gmSet_inSort]
  | args Γ σ ts Δ =>
    simp only [gmArgsOK] at hJ
    simp only [SetModel.Holds, gmJ, gmSet_inCtx, gmSet_argsIn, gmSet_evL, gm_ctx_subst F hJ]
  | argsEq Γ σ ss ts Δ =>
    simp only [gmArgsOK] at hJ
    simp only [SetModel.Holds, gmJ, gmSet_inCtx, gmSet_argsIn, gmSet_evL, gm_ctx_subst F hJ]

end

/-- **Migration of models in sets**: along a well-formed morphism
`F : P → Q`, the restriction of a model of `Q` in sets is a model of `P`. -/
theorem gmSet_isModel {V : Type u} [Inhabited V] {P Q : Pres} {F : GmMorph} {N : SetModel V}
    (hQ : Q.scoped = true) (hF : gmWF P Q F) (hN : N.IsModel Q) : (gmSetModel F N).IsModel P := by
  intro k D hk
  have hd := hF.2 k D hk
  have hs := Derivable.scoped hQ hd
  have H := SetModel.gat_sound hQ hN hd
  cases D with
  | sort Δ => trivial
  | op Δ B =>
    intro ρ hρ
    rw [gmSet_inCtx] at hρ
    have hl := gm_argsIn_length N hρ
    simp only [gmObl, Judgement.scoped] at hs
    simp only [gmObl, SetModel.Holds] at H
    rw [gmSet_inSort]
    show N.inSort (gmSrt F B) ρ (N.toModel.gmEvC ρ (gmOpImg F k))
    have s1 : (gmOpImg F k).scoped ρ.length = true := by rw [hl]; exact hs.1
    rw [Model.gm_evC_eq_ev _ _ s1]
    exact H ρ hρ
  | ax Δ l r A =>
    intro ρ hρ
    rw [gmSet_inCtx] at hρ
    simp only [gmObl, SetModel.Holds] at H
    rw [gmSet_inSort, gmSet_ev, gmSet_ev]
    exact H ρ hρ
  | sortAx Δ A B =>
    intro ρ hρ x
    rw [gmSet_inCtx] at hρ
    simp only [gmObl, SetModel.Holds] at H
    rw [gmSet_inSort, gmSet_inSort]
    exact H ρ hρ x

/-- Semantic transport in sets. -/
theorem gmSet_holds_of_derivable {V : Type u} [Inhabited V] {P Q : Pres} {F : GmMorph}
    {N : SetModel V} (hP : P.scoped = true) (hQ : Q.scoped = true) (hF : gmWF P Q F)
    (hN : N.IsModel Q) {J : Judgement} (hJ : gmArgsOK J) (h : Derivable P J) :
    N.Holds (gmJ F J) :=
  (gmSet_holds F N hJ).1 (SetModel.gat_sound hP (gmSet_isModel hQ hF hN) h)

end Gat
end TreeCalculus
