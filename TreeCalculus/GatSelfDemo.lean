/-
# The self-describing loop, stage 1: derived judgements

Judgements of `giPres` (`GatSelf`, the type theory with ℕ and identity
types) about numerals, paths and codes, each derivable, and accepted by the
runnable checker tree `gxCheckT` of `GatRun`.

* **`giTwoPlusTwo_check`**, `giTwoPlusTwo_gx`   `◇ ⊢ 2 + 2 = 4 : ℕ`, where `+` is a `natrec`
* `giReflSum_check`              `◇ ⊢ refl 4 : Id ℕ (2 + 2) 4`, by a conversion along `2 + 2 = 4`
* **`giSym_derivable`**, `giSym_gx`   a transport by `J`: from `refl 4 : Id ℕ 4 (2 + 2)`, `J` gives
                                  `◇ ⊢ J C (refl 4) (2 + 2) (refl 4) : Id ℕ (2 + 2) 4` (symmetry of
                                  paths, with motive `C = Id ℕ b 4`)
* `giSymBeta_derivable`          its β-instance `J C (refl 4) 4 (refl 4) = refl 4`
* `giCode_op0`, `giDec_op0`, `giQuote_op0_typed`   the coded term `op 0 []` has code `3`, decodes
                                  back, and `◇ ⊢ ⌜op 0 []⌝ : ℕ`
* `giIsOpF_derivable`, `giEqF_derivable`   `◇ ⊢ isOp : Π ℕ Bool` and `◇ ⊢ eq : Π ℕ (Π ℕ Bool)`
* **`giIsOp_op0_derivable`**, `giIsOp_op0_gx`, `giIsOp_var1_derivable`
                                  `◇ ⊢ isOp ⌜op 0 []⌝ = true : Bool` and
                                  `◇ ⊢ isOp ⌜var 1⌝ = false : Bool`, by derivable equations
* `giIsOp_var1_not_true`         and `◇ ⊢ isOp ⌜var 1⌝ = true` is not derivable (by the model)

**How they are checked.** The first two are derivations found by the
rewriting elaborator of `GatTTElab` and checked by `check` in the kernel (a few
seconds). The others were found the same way, but the elaborator's
derivations of them have hundreds of thousands to millions of nodes and took
three to nine minutes each in the kernel; they are now assembled in Lean from
the typing rules of `GatSelfCheckLib`, the congruences and the one-step
equations over variables of `GatSelfCheckStep` (each checked by `check`), and
stated as `Derivable`. Acceptance by `check` and by the tree `gxCheckT` is
then the existence of an accepted derivation (`check_complete`), not a
particular tree.

Not proved here. Only these instances are derived; the general facts
(`isOp ⌜t⌝` and `eq ⌜s⌝ ⌜t⌝` compute the right booleans) are proved in the
model in `GatSelfCode`, not as derivable equations for all `t` (for `isOp`
on all numerals see `ginOddNum`; for its internal statement on all odd
numbers, `GatSelfCheckProof`).
-/
import TreeCalculus.GatSelfCheckStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `2 + 2`, with `+` the `natrec` of `giAddI`. -/
def giTwoPlusTwo : Tm := giAddI Examples.TT.emp (giNum Examples.TT.emp 2) (giNum Examples.TT.emp 2)

def giTwoPlusTwoJ : Judgement :=
  .tmEq [] giTwoPlusTwo (giNum Examples.TT.emp 4) (TmS Examples.TT.emp giN0)
def giTwoPlusTwoD : Deriv :=
  ttEq giCfg [] giTwoPlusTwo (giNum Examples.TT.emp 4) (TmS Examples.TT.emp giN0)

/-- **`◇ ⊢ 2 + 2 = 4 : ℕ`.** -/
theorem giTwoPlusTwo_check : check giPres giTwoPlusTwoJ giTwoPlusTwoD = true := by decide +kernel

theorem giTwoPlusTwo_gx : Tree.Eval gxCheckT (gtEnc giPres giTwoPlusTwoJ giTwoPlusTwoD) Tree.tt :=
  gxCheckT_tt.2 giTwoPlusTwo_check

/-- `Id ℕ (2 + 2) 4`. -/
def giIdSum : Tm := giIdTy Examples.TT.emp giN0 giTwoPlusTwo (giNum Examples.TT.emp 4)

/-- `◇ ⊢ refl 4 : Id ℕ (2 + 2) 4`, by converting along `2 + 2 = 4`. -/
theorem giReflSum_check :
    check giPres (.tm [] (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)) (TmS Examples.TT.emp giIdSum))
      (ttTm giCfg [] (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)) (TmS Examples.TT.emp giIdSum)) =
      true := by
  decide +kernel

/-! ### Symmetry of paths, by `J` -/

/-- The paths from `4`, `◇.ℕ.Id(ℕ[p], 4[p], q)`. -/
def giE4 : Tm := giJE Examples.TT.emp giN0 (giNum Examples.TT.emp 4)
/-- The motive `C = Id ℕ b 4` over `b : ℕ, e : Id ℕ 4 b`. -/
def giSymC : Tm :=
  giIdTy giE4 (giNatTy giE4)
    (tmSub giE4 giG1 giN1 giV1 (pS giG1 (giIdM Examples.TT.emp giN0 (giNum Examples.TT.emp 4))))
    (giNum giE4 4)
/-- `sym e = J C (refl 4) y e : Id ℕ y 4` for `e : Id ℕ 4 y`. -/
def giSym (y e : Tm) : Tm :=
  giJ Examples.TT.emp giN0 (giNum Examples.TT.emp 4) giSymC
    (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)) y e

/-- `J C (refl 4) (2 + 2) (refl 4)`, `refl 4` read as a path `4 = 2 + 2`. -/
def giSymSum : Tm := giSym giTwoPlusTwo (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4))

def giSymJ : Judgement := .tm [] giSymSum (TmS Examples.TT.emp giIdSum)

/-- The motive is a type over the paths from `4`. -/
theorem giSymC_typed : GinT giSymC (Ty giE4) := by
  have hN := ginT_nat ginT_emp
  have h4 := ginT_num ginT_emp 4
  have hIdM : GinT (giIdM Examples.TT.emp giN0 (giNum Examples.TT.emp 4)) (Ty giG1) :=
    ginT_id ginT_G1 (ginT_tySub ginT_G1 ginT_emp hN (ginT_p ginT_emp hN))
      (ginT_tmSub ginT_G1 ginT_emp hN h4 (ginT_p ginT_emp hN)) (ginT_q ginT_emp hN)
  have hE4 : GinT giE4 Con := ginT_ext ginT_G1 hIdM
  exact ginT_id hE4 (ginT_nat hE4)
    (ginConv hE4 (ginT_tmSub hE4 ginT_G1 (ginT_nat ginT_G1) ginT_V1 (ginT_p ginT_G1 hIdM))
      (ginNatSub hE4 ginT_G1 (ginT_p ginT_G1 hIdM))) (ginT_num hE4 4)

/-- The type of a transport by `J` with motive `C`: `C[⟨⟨y⟩, e⟩] = Id ℕ y 4`. -/
theorem giSymTy {y e : Tm} (hy : GinT y (TmS Examples.TT.emp giN0))
    (he : GinT e (TmS Examples.TT.emp (giIdTy Examples.TT.emp giN0 (giNum Examples.TT.emp 4) y))) :
    GinE (giJTy Examples.TT.emp giN0 (giNum Examples.TT.emp 4) giSymC y e)
      (giIdTy Examples.TT.emp giN0 y (giNum Examples.TT.emp 4)) (Ty Examples.TT.emp) := by
  have hN := ginT_nat ginT_emp
  have h4 := ginT_num ginT_emp 4
  have hIdM : GinT (giIdM Examples.TT.emp giN0 (giNum Examples.TT.emp 4)) (Ty giG1) :=
    ginT_id ginT_G1 (ginT_tySub ginT_G1 ginT_emp hN (ginT_p ginT_emp hN))
      (ginT_tmSub ginT_G1 ginT_emp hN h4 (ginT_p ginT_emp hN)) (ginT_q ginT_emp hN)
  have hE4 : GinT giE4 Con := ginT_ext ginT_G1 hIdM
  have hτ : GinT (giJS Examples.TT.emp giN0 (giNum Examples.TT.emp 4) y e) (Sub Examples.TT.emp giE4) :=
    ginT_pair ginT_emp ginT_G1 hIdM (ginT_sg ginT_emp hN hy)
      (ginConv ginT_emp he (.symm (ginS_idMN ginT_emp h4 hy)))
  have hyt : GinT (ginYJN Examples.TT.emp (giNum Examples.TT.emp 4)) (TmS giE4 (giNatTy giE4)) :=
    ginConv hE4 (ginT_tmSub hE4 ginT_G1 (ginT_nat ginT_G1) ginT_V1 (ginT_p ginT_G1 hIdM))
      (ginNatSub hE4 ginT_G1 (ginT_p ginT_G1 hIdM))
  exact .trans (ginS_idSubN ginT_emp hE4 hτ hyt (ginT_num hE4 4))
    (ginCongId ginT_emp hN (ginS_yJN ginT_emp h4 hy he) (ginNumSub ginT_emp hE4 hτ 4))

theorem giTwoPlusTwo_derivable : GinE giTwoPlusTwo (giNum Examples.TT.emp 4) (TmS Examples.TT.emp giN0) :=
  check_sound _ giTwoPlusTwo_check

/-- **A transport by `J`**: `◇ ⊢ J C (refl 4) (2 + 2) (refl 4) : Id ℕ (2 + 2) 4`. -/
theorem giSym_derivable : Derivable giPres giSymJ := by
  have hN := ginT_nat ginT_emp
  have h4 := ginT_num ginT_emp 4
  have hr := ginT_refl ginT_emp hN h4
  have hd := ginConv ginT_emp hr (.symm (giSymTy h4 hr))
  have h22 : GinT giTwoPlusTwo (TmS Examples.TT.emp giN0) :=
    ginT_add ginT_emp (ginT_num ginT_emp 2) (ginT_num ginT_emp 2)
  have he : GinT (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4))
      (TmS Examples.TT.emp (giIdTy Examples.TT.emp giN0 (giNum Examples.TT.emp 4) giTwoPlusTwo)) :=
    ginConv ginT_emp hr (ginCongId ginT_emp hN (.refl h4) (.symm giTwoPlusTwo_derivable))
  exact ginConv ginT_emp (ginT_J ginT_emp hN h4 giSymC_typed hd h22 he) (giSymTy h22 he)

theorem giSym_gx : ∃ d, Tree.Eval gxCheckT (gtEnc giPres giSymJ d) Tree.tt := by
  obtain ⟨d, hd⟩ := check_complete giSym_derivable
  exact ⟨d, gxCheckT_tt.2 hd⟩

/-- The β-law of `J` at work: `J C (refl 4) 4 (refl 4) = refl 4 : Id ℕ 4 4`. -/
theorem giSymBeta_derivable :
    Derivable giPres
      (.tmEq [] (giSym (giNum Examples.TT.emp 4) (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)))
        (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4))
        (TmS Examples.TT.emp (giIdTy Examples.TT.emp giN0 (giNum Examples.TT.emp 4) (giNum Examples.TT.emp 4)))) := by
  have hN := ginT_nat ginT_emp
  have h4 := ginT_num ginT_emp 4
  have hr := ginT_refl ginT_emp hN h4
  have hd := ginConv ginT_emp hr (.symm (giSymTy h4 hr))
  have hax : GinE (giSym (giNum Examples.TT.emp 4) (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)))
      (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4))
      (TmS Examples.TT.emp (giJTy Examples.TT.emp giN0 (giNum Examples.TT.emp 4) giSymC
        (giNum Examples.TT.emp 4) (giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)))) :=
    Derivable.ax (k := 88) (Δ := giJCtx5)
      (l := giJ (v 0) (v 1) (v 2) (v 3) (v 4) (v 2) (giRefl (v 0) (v 1) (v 2))) (r := v 4)
      (A := TmS (v 0) (giJTy (v 0) (v 1) (v 2) (v 3) (v 2) (giRefl (v 0) (v 1) (v 2))))
      (σ := [Examples.TT.emp, giN0, giNum Examples.TT.emp 4, giSymC,
        giRefl Examples.TT.emp giN0 (giNum Examples.TT.emp 4)]) rfl
      (.argsCons ginT_emp (.argsCons hN (.argsCons h4 (.argsCons giSymC_typed (.argsCons hd
        (.argsNil .teleNil))))))
  exact ginConvEq ginT_emp hax (giSymTy h4 hr)

/-! ### A coded term -/

/-- The term `op 0 []`. -/
def giOp0 : Tm := .op 0 []

theorem giCode_op0 : giCodeTm giOp0 = 3 := by decide

theorem giQuote_op0 : giQuote giOp0 = giNum Examples.TT.emp 3 := rfl

/-- Its code decodes back to it. -/
theorem giDec_op0 : giDecTm 4 (giCodeTm giOp0) = some giOp0 :=
  giDecTm_code giOp0 4 (by decide)

theorem giQuote_op0_typed :
    Derivable giPres (.tm [] (giQuote giOp0) (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :=
  giQuote_typed giOp0

/-! ### The internal functions -/

theorem giIsOpF_derivable : Derivable giPres (.tm [] giIsOpF (TmS Examples.TT.emp giNBTy)) :=
  ginIsOpF_typed

theorem giEqF_derivable : Derivable giPres (.tm [] giEqF (TmS Examples.TT.emp giNNBTy)) :=
  ginEqF_typed

def giIsOpOp0J : Judgement :=
  .tmEq [] (giAp1 giIsOpF (giQuote giOp0)) (Examples.TT.trueTm Examples.TT.emp)
    (TmS Examples.TT.emp Examples.TT.bool0)

/-- **`◇ ⊢ isOp ⌜op 0 []⌝ = true : Bool`**, by β, the substitution laws and three
steps of `natrec`. -/
theorem giIsOp_op0_derivable : Derivable giPres giIsOpOp0J :=
  .trans (ginIsOpBeta (ginT_num ginT_emp 3)) (ginOddNum ginT_emp 3)

theorem giIsOp_op0_gx : ∃ d, Tree.Eval gxCheckT (gtEnc giPres giIsOpOp0J d) Tree.tt := by
  obtain ⟨d, hd⟩ := check_complete giIsOp_op0_derivable
  exact ⟨d, gxCheckT_tt.2 hd⟩

/-- `◇ ⊢ isOp ⌜var 1⌝ = false : Bool` (the code of `var 1` is `2`). -/
theorem giIsOp_var1_derivable :
    Derivable giPres
      (.tmEq [] (giAp1 giIsOpF (giQuote (.var 1))) (Examples.TT.falseTm Examples.TT.emp)
        (TmS Examples.TT.emp Examples.TT.bool0)) :=
  .trans (ginIsOpBeta (ginT_num ginT_emp 2)) (ginOddNum ginT_emp 2)

/-- `◇ ⊢ isOp ⌜var 1⌝ = true : Bool` is not derivable: in the model the left
side is `false`. -/
theorem giIsOp_var1_not_true : ¬ Derivable giPres
    (.tmEq [] (giAp1 giIsOpF (giQuote (.var 1))) (Examples.TT.trueTm Examples.TT.emp)
      (TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  have H := (giModel_sound h [] trivial).2
  rw [giEv_isOp, giEv_true] at H
  have := congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit
  exact Bool.noConfusion this

end Gat
end TreeCalculus
