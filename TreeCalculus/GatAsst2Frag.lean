/-
# The assistant completed, II: what the fragment denotes in the normalizing model

In the normalizing model `gjaModel` of `GatAsst2Model`, the translation of a
simple type over `◇` is the constant family at a type `gjaTy A` built from
the model's booleans, Π and Σ (`gjaS_ty0`), the translation of a context is
the type of its environments `gjaEnv Γ` (nested dependent pairs, literally
those of the model, `gjaS_cx`), and the translation of an open term
`t : GnTm Γ A` is the section `gjaEval t` (`gjaS_tm`). `gjaEval` is the
evaluation of normalization by evaluation in the style of Berger and
Schwichtenberg: functions are Lean functions, pairs are pairs, booleans are
`true`, `false` or neutral term families, and `if` on a neutral boolean
reflects the raw `if` of the reified branches. Each case of `gjaS_tm`
evaluates the model's operation on the values of the parts, as `gnS_tm` does
for the set model (`GatNbESem`).

* `gjaTy`, `gjaEnv`, `gjaLook`, **`gjaEval`**   the fragment's semantics in the model
* `gjaS_emp`, `gjaS_A`, **`gjaS_ty0`**, `gjaS_E`, **`gjaS_cx`**, `gjaS_var`,
  **`gjaS_tm`**                   **`⟦t⟧` denotes `gjaEval t` in `gjaModel`**
* **`gjaEval_eq_of_derivable`**   a derivable `⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧` gives
                                  `gjaEval t = gjaEval u`

Not proved here. What `gjaEval` computes at the environment of reflected
variables, and its relation to `gjNorm`: that is `GatAsst2Rel`.
-/
import TreeCalculus.GatAsst2Model
import TreeCalculus.GatNbE

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## The fragment's semantics in the model -/

/-- **A simple type as a type of the model**: booleans, Π and Σ with constant
families. -/
@[reducible] def gjaTy : GnTy → GjaSTy.{0}
  | .bool => gjaBoolSTy
  | .arr A B => gjaPi (gjaTy A) (fun _ => gjaTy B)
  | .prod A B => gjaSg (gjaTy A) (fun _ => gjaTy B)

/-- Environments of a context, as the model's context extension builds them. -/
@[reducible] def gjaEnv : List GnTy → Type 1
  | [] => PUnit
  | A :: Γ => (_ : gjaEnv Γ) × (gjaTy A).T

/-- The value of a variable. -/
def gjaLook : {Γ : List GnTy} → {A : GnTy} → GnVar Γ A → gjaEnv Γ → (gjaTy A).T
  | _, _, .zero, γ => γ.2
  | _, _, .succ x, γ => gjaLook x γ.1

/-- **Evaluation** of an open term of the fragment in the model. -/
def gjaEval : {Γ : List GnTy} → {A : GnTy} → GnTm Γ A → gjaEnv Γ → (gjaTy A).T
  | _, _, .var x, γ => gjaLook x γ
  | _, _, .lam t, γ => fun a => gjaEval t ⟨γ, a⟩
  | _, _, .app t u, γ => gjaEval t γ (gjaEval u γ)
  | _, _, .pair x y, γ => ⟨gjaEval x γ, gjaEval y γ⟩
  | _, _, .fst t, γ => (gjaEval t γ).1
  | _, _, .snd t, γ => (gjaEval t γ).2
  | _, _, .tt, _ => GjaB.tt
  | _, _, .ff, _ => GjaB.ff
  | _, _, @GnTm.ite _ A b x y, γ =>
    gjaIf (C := fun _ => gjaTy A) (gjaEval x γ) (gjaEval y γ) (gjaEval b γ)

/-! ## The translation in the model -/

theorem gjaS_emp : gjaModel.toModel.ev [] emp = .con PUnit := by
  simp only [emp, Model.ev_op, Model.evL_nil, gjaModel_op, gjaOp_21, gjaOpEmp]

theorem gjaS_A {g a0 : Tm} {Γt : Type 1} {X : GjaSTy.{0}} (hg : gjaModel.toModel.ev [] g = .con Γt)
    (ha : gjaModel.toModel.ev [] a0 = .tyS PUnit (fun _ => X)) :
    gjaModel.toModel.ev [] (gnA g a0) = .tyS Γt (fun _ => X) := by
  simp only [gnA, tySub, emp, epsS, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_9,
    gjaOp_21, gjaOp_22, gjaOpTySub, gjaOpEmp, gjaOpEps, hg, ha, gjaCon_con, gjaTyCase_S, gjaSub_sub,
    gjaBind_some, gjaGetD_some]

theorem gjaS_ty0 : ∀ A : GnTy, gjaModel.toModel.ev [] (gnTy0 A) = .tyS PUnit (fun _ => gjaTy A)
  | .bool => by
    simp only [gnTy0, boolTy, emp, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_48,
      gjaOp_21, gjaOpBool, gjaOpEmp, gjaCon_con, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | .arr A B => by
    have ha := gjaS_ty0 A
    have hb := gjaS_ty0 B
    have hE : gjaModel.toModel.ev [] (ext emp (gnTy0 A)) = .con ((_ : PUnit) × (gjaTy A).T) := by
      simp only [ext, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_14, gjaOpExt,
        gjaS_emp, ha, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
    have hB := gjaS_A hE hb
    simp only [gnTy0, gnArr0, piTy, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_26,
      gjaOpPi, gjaS_emp, ha, hB, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | .prod A B => by
    have ha := gjaS_ty0 A
    have hb := gjaS_ty0 B
    have hE : gjaModel.toModel.ev [] (ext emp (gnTy0 A)) = .con ((_ : PUnit) × (gjaTy A).T) := by
      simp only [ext, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_14, gjaOpExt,
        gjaS_emp, ha, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
    have hB := gjaS_A hE hb
    simp only [gnTy0, gnPrd0, sgTy, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_39,
      gjaOpSgTy, gjaS_emp, ha, hB, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
    all_goals rfl

/-- The extension of a context by a closed type. -/
theorem gjaS_E {g a0 : Tm} {Γt : Type 1} {X : GjaSTy.{0}} (hg : gjaModel.toModel.ev [] g = .con Γt)
    (ha : gjaModel.toModel.ev [] a0 = .tyS PUnit (fun _ => X)) :
    gjaModel.toModel.ev [] (gnE g a0) = .con ((_ : Γt) × X.T) := by
  simp only [gnE, ext, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_14, gjaOpExt,
    gjaS_A hg ha, hg, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]

theorem gjaS_cx : ∀ Γ : List GnTy, gjaModel.toModel.ev [] (gnCx Γ) = .con (gjaEnv Γ)
  | [] => gjaS_emp
  | A :: Γ => gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)

theorem gjaS_var : ∀ {Γ : List GnTy} {A : GnTy} (x : GnVar Γ A),
    gjaModel.toModel.ev [] (gnVarT x) = .tmS (gjaEnv Γ) (fun _ => gjaTy A) (gjaLook x)
  | _, _, @GnVar.zero Γ A => by
    simp only [gnVarT, qS, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_16, gjaOpQ,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnVar.succ Γ A B x => by
    have hx := gjaS_var x
    simp only [gnVarT, tmSub, pS, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_12,
      gjaOp_15, gjaOpTmSub, gjaOpP, gjaS_E (gjaS_cx Γ) (gjaS_ty0 B), gjaS_cx Γ,
      gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A (gjaS_cx Γ) (gjaS_ty0 B), hx, gjaCon_con, gjaTyCase_S,
      gjaSub_sub, gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl

/-- **The translation of a term denotes its evaluation**: the section
`gjaEval t` of the constant family `gjaTy A` over the environments of `Γ`. -/
theorem gjaS_tm : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A),
    gjaModel.toModel.ev [] (gnTm t) = .tmS (gjaEnv Γ) (fun _ => gjaTy A) (gjaEval t)
  | _, _, .var x => gjaS_var x
  | _, _, @GnTm.lam Γ A B t => by
    have ih : gjaModel.toModel.ev [] (gnTm t) =
        .tmS ((_ : gjaEnv Γ) × (gjaTy A).T) (fun _ => gjaTy B) (gjaEval t) := gjaS_tm t
    have hE := gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)
    simp only [gnTm, lamTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_27, gjaOpLam,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A hE (gjaS_ty0 B), ih, gjaCon_con, gjaTyCase_S,
      gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.app Γ A B t u => by
    have iht : gjaModel.toModel.ev [] (gnTm t) =
        .tmS (gjaEnv Γ) (fun _ => gjaPi (gjaTy A) fun _ => gjaTy B) (gjaEval t) := gjaS_tm t
    have ihu := gjaS_tm u
    have hE := gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)
    simp only [gnTm, aplTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_37, gjaOpApl,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A hE (gjaS_ty0 B), iht, ihu, gjaCon_con,
      gjaTyCase_S, gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.pair Γ A B x y => by
    have ihx := gjaS_tm x
    have ihy := gjaS_tm y
    have hE := gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)
    simp only [gnTm, prTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_40, gjaOpPr,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A hE (gjaS_ty0 B), ihx, ihy, gjaCon_con,
      gjaTyCase_S, gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.fst Γ A B t => by
    have iht : gjaModel.toModel.ev [] (gnTm t) =
        .tmS (gjaEnv Γ) (fun _ => gjaSg (gjaTy A) fun _ => gjaTy B) (gjaEval t) := gjaS_tm t
    have hE := gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)
    simp only [gnTm, fstTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_41, gjaOpFst,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A hE (gjaS_ty0 B), iht, gjaCon_con, gjaTyCase_S,
      gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.snd Γ A B t => by
    have iht : gjaModel.toModel.ev [] (gnTm t) =
        .tmS (gjaEnv Γ) (fun _ => gjaSg (gjaTy A) fun _ => gjaTy B) (gjaEval t) := gjaS_tm t
    have hE := gjaS_E (gjaS_cx Γ) (gjaS_ty0 A)
    simp only [gnTm, sndTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_42, gjaOpSnd,
      gjaS_cx Γ, gjaS_A (gjaS_cx Γ) (gjaS_ty0 A), gjaS_A hE (gjaS_ty0 B), iht, gjaCon_con, gjaTyCase_S,
      gjaTmS_tm, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.tt Γ => by
    simp only [gnTm, trueTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_50,
      gjaOpTrue, gjaS_cx Γ, gjaCon_con, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.ff Γ => by
    simp only [gnTm, falseTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_51,
      gjaOpFalse, gjaS_cx Γ, gjaCon_con, gjaBind_some, gjaGetD_some]
    all_goals rfl
  | _, _, @GnTm.ite Γ A b x y => by
    have ihb : gjaModel.toModel.ev [] (gnTm b) =
        .tmS (gjaEnv Γ) (fun _ => gjaBoolSTy) (gjaEval b) := gjaS_tm b
    have ihx := gjaS_tm x
    have ihy := gjaS_tm y
    have hB : gjaModel.toModel.ev [] (boolE (gnCx Γ)) =
        .con ((_ : gjaEnv Γ) × gjaBoolSTy.T) := by
      simp only [boolE, ext, boolTy, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op,
        gjaOp_14, gjaOp_48, gjaOpExt, gjaOpBool, gjaS_cx Γ, gjaCon_con, gjaTyCase_S, gjaBind_some,
        gjaGetD_some]
    simp only [gnTm, ifTm, Model.ev_op, Model.evL_cons, Model.evL_nil, gjaModel_op, gjaOp_54, gjaOpIf,
      gjaS_cx Γ, gjaS_A hB (gjaS_ty0 A), ihb, ihx, ihy, gjaCon_con, gjaTyCase_S, gjaTmS_tm,
      gjaBind_some, gjaGetD_some]
    all_goals rfl

/-- **A derivable equation between translated terms gives equal evaluations.** -/
theorem gjaEval_eq_of_derivable {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (gnSort Γ A))) : gjaEval t = gjaEval u := by
  have H : gjaModel.toModel.ev [] (gnTm t) = gjaModel.toModel.ev [] (gnTm u) :=
    (gjaModel_sound h [] trivial).2
  rw [gjaS_tm t, gjaS_tm u] at H
  exact eq_of_heq (GjaV.tmS.inj H).2.2

end Gat
end TreeCalculus
