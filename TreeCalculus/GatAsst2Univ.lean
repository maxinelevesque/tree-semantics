/-
# The assistant completed, VII: beyond the fragment, an equation at the universe

A first step past the simply typed fragment, and only a refutation: the
normalizing model `gjaModel` interprets all of `TT.pres`, its booleans have
neutral elements at every type, and at the universe a neutral code is a type
of its own (`gjaNeuSTy`). So it separates equations that the standard model
`tsModel` (`GatTTSem`), whose booleans are only `true` and `false`, cannot.

The example is large elimination with equal branches:

  `x : Bool ⊢ (if x then bool else bool) = bool : U`.

Both sides are well typed (`gjaEx_ifU_typed`, `gjaEx_ifUR_typed`: derivations
found by the elaborator of `GatNbE` and accepted by `check`, in the kernel).
In `tsModel` the two sides denote the same section, `x ↦ bool` at `x = true`
and at `x = false` (`gjaEx_ifU_ts`), so the standard model cannot refute the
equation. In `gjaModel`, at a neutral `x`, the left side is the neutral code
`if x then bool else bool`, a type named differently from `bool`; so the
equation is **not derivable** (`gjaEx_ifU_not`): `TT.pres` has no η-law for
`Bool`, at the universe either.

* `gjaEx_ifUL`, `gjaEx_ifUR`, `gjaEx_ifUJ`, `gjaEx_ifU_typed`, `gjaEx_ifUR_typed`
* `gjaEx_ifU_ev`, `gjaEx_ifUR_ev`   the two sides in the normalizing model
* `gjaEx_ifU_ts`                    the standard model identifies them
* **`gjaEx_ifU_not`**               the equation is not derivable

Not proved here. Normalization, or any decision procedure, for dependent
types or the universe: this is one refutation, by evaluation in a model
whose neutral codes carry only a name. The model is not shown to separate
every pair of dependent terms that `TT.pres` does not identify.
-/
import TreeCalculus.GatAsst2Model
import TreeCalculus.GatTTSem
import TreeCalculus.GatNbE

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- `x : Bool ⊢ if x then bool else bool`, at the motive `U` over `◇.Bool.Bool`. -/
def gjaEx_ifUL : Tm :=
  ifTm (boolE emp) (uTy (boolE (boolE emp))) (boolCode (boolE emp)) (boolCode (boolE emp))
    (qS emp (boolTy emp))

/-- `x : Bool ⊢ bool`. -/
def gjaEx_ifUR : Tm := boolCode (boolE emp)

/-- `x : Bool ⊢ (if x then bool else bool) = bool : U`. -/
def gjaEx_ifUJ : Judgement := .tmEq [] gjaEx_ifUL gjaEx_ifUR (TmS (boolE emp) (uTy (boolE emp)))

/-- The left side is well typed: a derivation found by the elaborator, accepted by `check`. -/
theorem gjaEx_ifU_typed :
    check TT.pres (.tm [] gjaEx_ifUL (TmS (boolE emp) (uTy (boolE emp))))
      (gnTmD [] gjaEx_ifUL (TmS (boolE emp) (uTy (boolE emp)))) = true := by
  decide +kernel

theorem gjaEx_ifUR_typed :
    check TT.pres (.tm [] gjaEx_ifUR (TmS (boolE emp) (uTy (boolE emp))))
      (gnTmD [] gjaEx_ifUR (TmS (boolE emp) (uTy (boolE emp)))) = true := by
  decide +kernel

/-! ## The two sides in the normalizing model -/

theorem gjaEx_ifU_ev : gjaModel.toModel.ev [] gjaEx_ifUL =
    .tmL ((_ : PUnit) × gjaBoolSTy.T) (fun _ => gjaUStr)
      (fun γ => gjaIf (C := fun _ => gjaUStr) gjaBoolSTy gjaBoolSTy γ.2) := by
  simp only [gjaEx_ifUL, ifTm, boolE, ext, boolTy, uTy, boolCode, qS, emp, Model.ev_op, Model.evL_cons,
    Model.evL_nil, gjaModel_op, gjaOp_14, gjaOp_16, gjaOp_21, gjaOp_48, gjaOp_54, gjaOp_58, gjaOp_68,
    gjaOpExt, gjaOpQ, gjaOpEmp, gjaOpBool, gjaOpIf, gjaOpU, gjaOpBoolC, gjaCon_con, gjaTyCase_S,
    gjaTyCase_L, gjaTmS_tm, gjaTmL_tm, gjaBind_some, gjaGetD_some]
  all_goals rfl

theorem gjaEx_ifUR_ev : gjaModel.toModel.ev [] gjaEx_ifUR =
    .tmL ((_ : PUnit) × gjaBoolSTy.T) (fun _ => gjaUStr) (fun _ => gjaBoolSTy) := by
  simp only [gjaEx_ifUR, boolE, ext, boolTy, boolCode, emp, Model.ev_op, Model.evL_cons,
    Model.evL_nil, gjaModel_op, gjaOp_14, gjaOp_21, gjaOp_48, gjaOp_68, gjaOpExt, gjaOpEmp,
    gjaOpBool, gjaOpBoolC, gjaCon_con, gjaTyCase_S, gjaBind_some, gjaGetD_some]
  all_goals rfl

/-! ## The standard model identifies them -/

theorem gjaEx_ifU_tsL : tsModel.ev [] gjaEx_ifUL =
    .tm ((_ : PUnit) × Bool) (fun _ => TsCode)
      (fun γ => tsIf (C := fun _ => TsCode) TsCode.bool TsCode.bool γ.2) := by
  simp only [gjaEx_ifUL]
  ts_eval
  all_goals rfl

theorem gjaEx_ifU_tsR : tsModel.ev [] gjaEx_ifUR =
    .tm ((_ : PUnit) × Bool) (fun _ => TsCode) (fun _ => TsCode.bool) := by
  simp only [gjaEx_ifUR]
  ts_eval
  all_goals rfl

/-- **In the standard model both sides denote the same section**: it cannot
refute the equation. -/
theorem gjaEx_ifU_ts : tsModel.ev [] gjaEx_ifUL = tsModel.ev [] gjaEx_ifUR := by
  rw [gjaEx_ifU_tsL, gjaEx_ifU_tsR]
  have e : (fun γ : (_ : PUnit) × Bool => tsIf (C := fun _ => TsCode) TsCode.bool TsCode.bool γ.2) =
      (fun _ => TsCode.bool) := by
    funext γ
    obtain ⟨_, b⟩ := γ
    cases b <;> rfl
  rw [e]

/-- **`x : Bool ⊢ (if x then bool else bool) = bool : U` is not derivable.** -/
theorem gjaEx_ifU_not : ¬ Derivable TT.pres gjaEx_ifUJ := by
  intro h
  have H : gjaModel.toModel.ev [] gjaEx_ifUL = gjaModel.toModel.ev [] gjaEx_ifUR :=
    (gjaModel_sound h [] trivial).2
  rw [gjaEx_ifU_ev, gjaEx_ifUR_ev] at H
  have h1 := congrFun (eq_of_heq (GjaV.tmL.inj H).2.2) ⟨PUnit.unit, GjaB.ne fun _ => GjaR.var 0⟩
  have h2 := congrArg GjaSTy.name h1
  change GjaR.ite (GjaR.var 0) GjaR.tyB GjaR.tyB = GjaR.tyB at h2
  cases h2

end Gat
end TreeCalculus
