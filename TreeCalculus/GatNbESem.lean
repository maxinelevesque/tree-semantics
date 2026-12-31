/-
# Deciding equality of closed booleans in the type theory

`GatNbECanon` shows that every closed boolean term of the simply typed
fragment is derivably equal in `TT.pres` to its normal form, the boolean it
evaluates to. Here the converse: if `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool` is derivable then
`t` and `u` have the same value, because the set model `tsModel` of
`GatTTSem` is sound and interprets every translated term by its value
(`gnS_tm`). Together:

  `gnNorm t = gnNorm u ↔ Derivable TT.pres (◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool)`   (`gnNorm_iff`; `gnDecide_iff` is the same with a boolean test)

for closed `t u : GnTm [] .bool`. So **equality of closed booleans of the
fragment is decidable in `TT.pres`**, by evaluating both sides
(`gnDecide`), and the answer is certified both ways: a `true` answer by a
computed derivation tree that `check` accepts (`gnDecideD`, from the
certificates of `GatNbECanon`), a `false` answer by the set model.

**The interpretation.** In `tsModel` a context is a type of environments, a
type a family, a term a section. By induction, the translation of a simple
type over `◇` is the constant family at its standard meaning `GnDen A`
(`gnS_ty0`), `A₀[ε]` over a context is that constant family again (`gnS_A`),
the translation of a context is the type of its environments `GnEnv Γ`
(`gnS_cx`), and the translation of a term is the section `gnEval t`
(`gnS_var`, `gnS_tm`). Each case evaluates the model's operation on the
values of the parts; the dependent pairs of `GnDen` and `GnEnv` were chosen
to be literally those of the model.

* `gnS_emp`, `gnS_A`, `gnS_E`, **`gnS_ty0`**, **`gnS_cx`**, `gnS_var`, `gnS_if`, **`gnS_tm`**
                                  **`⟦t⟧` denotes `gnEval t` in the set model**
* **`gnComplete`**                a derivable `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool` gives equal values
* `gnDecide`, **`gnDecide_iff`**, **`gnNorm_iff`**
                                  the decision procedure and its correctness
* `gnDecideD`, **`gnDecideD_spec`**   the certifying version: a derivation accepted by `check`
                                  when derivable, `none` exactly when not
* `gnBoolTm_inj`, `gnNot_derivable`   distinct values: the equation is not derivable

Not proved here. Decidability beyond closed booleans of the fragment: for
closed terms of function type the set model identifies `λx. x` and
`λx. if x then true else false`, which `TT.pres` presumably does not (it has no
η-law for `Bool`), so the model cannot decide them, and nothing here does.
Open terms (neutral `if`), the universe and `El`, dependent `Σ` and `Π` with
non-constant families, and terms of `TT.pres` that are not translations of the
fragment are not covered (`GatAsst*` later normalizes open terms of the
fragment, with certificates).
-/
import TreeCalculus.GatNbECanon
import TreeCalculus.GatTTSem

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## The translation in the set model -/

theorem gnS_emp : tsModel.toModel.ev [] emp = .con PUnit := by
  simp only [emp, Model.ev_op, Model.evL_nil, tsModel_op, tsOp_21, tsOpEmp]

theorem gnS_A {g a0 : Tm} {Γt X : Type} (hg : tsModel.toModel.ev [] g = .con Γt)
    (ha : tsModel.toModel.ev [] a0 = .ty PUnit (fun _ => X)) :
    tsModel.toModel.ev [] (gnA g a0) = .ty Γt (fun _ => X) := by
  simp only [gnA, tySub, emp, epsS, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_9,
    tsOp_21, tsOp_22, tsOpTySub, tsOpEmp, tsOpEps, hg, ha, tsCon_con, tsTy_ty, tsSub_sub, tsBind_some,
    tsGetD_some]

theorem gnS_ty0 : ∀ A : GnTy, tsModel.toModel.ev [] (gnTy0 A) = .ty PUnit (fun _ => GnDen A)
  | .bool => by
    simp only [gnTy0, boolTy, emp, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_48,
      tsOp_21, tsOpBool, tsOpEmp, tsCon_con, tsBind_some, tsGetD_some]
    all_goals rfl
  | .arr A B => by
    have ha := gnS_ty0 A
    have hb := gnS_ty0 B
    have hE : tsModel.toModel.ev [] (ext emp (gnTy0 A)) = .con ((_ : PUnit) × GnDen A) := by
      simp only [ext, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_14, tsOpExt, gnS_emp,
        ha, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    have hB := gnS_A hE hb
    simp only [gnTy0, gnArr0, piTy, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_26,
      tsOpPi, gnS_emp, ha, hB, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    all_goals rfl
  | .prod A B => by
    have ha := gnS_ty0 A
    have hb := gnS_ty0 B
    have hE : tsModel.toModel.ev [] (ext emp (gnTy0 A)) = .con ((_ : PUnit) × GnDen A) := by
      simp only [ext, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_14, tsOpExt, gnS_emp,
        ha, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    have hB := gnS_A hE hb
    simp only [gnTy0, gnPrd0, sgTy, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_39,
      tsOpSgTy, gnS_emp, ha, hB, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    all_goals rfl

/-- The extension of a context by a closed type. -/
theorem gnS_E {g a0 : Tm} {Γt X : Type} (hg : tsModel.toModel.ev [] g = .con Γt)
    (ha : tsModel.toModel.ev [] a0 = .ty PUnit (fun _ => X)) :
    tsModel.toModel.ev [] (gnE g a0) = .con ((_ : Γt) × X) := by
  simp only [gnE, ext, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_14, tsOpExt,
    gnS_A hg ha, hg, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]

theorem gnS_cx : ∀ Γ : List GnTy, tsModel.toModel.ev [] (gnCx Γ) = .con (GnEnv Γ)
  | [] => gnS_emp
  | A :: Γ => gnS_E (gnS_cx Γ) (gnS_ty0 A)

theorem gnS_var : ∀ {Γ : List GnTy} {A : GnTy} (x : GnVar Γ A),
    tsModel.toModel.ev [] (gnVarT x) = .tm (GnEnv Γ) (fun _ => GnDen A) (gnLook x)
  | _, _, @GnVar.zero Γ A => by
    simp only [gnVarT, qS, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_16, tsOpQ,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnVar.succ Γ A B x => by
    have hx := gnS_var x
    simp only [gnVarT, tmSub, pS, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_12,
      tsOp_15, tsOpTmSub, tsOpP, gnS_E (gnS_cx Γ) (gnS_ty0 B), gnS_cx Γ,
      gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A (gnS_cx Γ) (gnS_ty0 B), hx, tsCon_con, tsTy_ty, tsSub_sub,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl

theorem gnS_if {X : Type} (x y : X) (b : Bool) : tsIf (C := fun _ => X) x y b = cond b x y := by
  cases b <;> rfl

/-- **The translation of a term denotes its value**: the section `gnEval t` of
the constant family `GnDen A` over the environments of `Γ`. -/
theorem gnS_tm : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A),
    tsModel.toModel.ev [] (gnTm t) = .tm (GnEnv Γ) (fun _ => GnDen A) (gnEval t)
  | _, _, .var x => gnS_var x
  | _, _, @GnTm.lam Γ A B t => by
    have ih : tsModel.toModel.ev [] (gnTm t) =
        .tm ((_ : GnEnv Γ) × GnDen A) (fun _ => GnDen B) (gnEval t) := gnS_tm t
    have hE := gnS_E (gnS_cx Γ) (gnS_ty0 A)
    simp only [gnTm, lamTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_27, tsOpLam,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A hE (gnS_ty0 B), ih, tsCon_con, tsTy_ty,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.app Γ A B t u => by
    have iht : tsModel.toModel.ev [] (gnTm t) =
        .tm (GnEnv Γ) (fun _ => GnDen A → GnDen B) (gnEval t) := gnS_tm t
    have ihu := gnS_tm u
    have hE := gnS_E (gnS_cx Γ) (gnS_ty0 A)
    simp only [gnTm, aplTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_37, tsOpApl,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A hE (gnS_ty0 B), iht, ihu, tsCon_con, tsTy_ty,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.pair Γ A B x y => by
    have ihx := gnS_tm x
    have ihy := gnS_tm y
    have hE := gnS_E (gnS_cx Γ) (gnS_ty0 A)
    simp only [gnTm, prTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_40, tsOpPr,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A hE (gnS_ty0 B), ihx, ihy, tsCon_con, tsTy_ty,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.fst Γ A B t => by
    have iht : tsModel.toModel.ev [] (gnTm t) =
        .tm (GnEnv Γ) (fun _ => (_ : GnDen A) × GnDen B) (gnEval t) := gnS_tm t
    have hE := gnS_E (gnS_cx Γ) (gnS_ty0 A)
    simp only [gnTm, fstTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_41, tsOpFst,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A hE (gnS_ty0 B), iht, tsCon_con, tsTy_ty,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.snd Γ A B t => by
    have iht : tsModel.toModel.ev [] (gnTm t) =
        .tm (GnEnv Γ) (fun _ => (_ : GnDen A) × GnDen B) (gnEval t) := gnS_tm t
    have hE := gnS_E (gnS_cx Γ) (gnS_ty0 A)
    simp only [gnTm, sndTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_42, tsOpSnd,
      gnS_cx Γ, gnS_A (gnS_cx Γ) (gnS_ty0 A), gnS_A hE (gnS_ty0 B), iht, tsCon_con, tsTy_ty,
      tsTmL_tm, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.tt Γ => by
    simp only [gnTm, trueTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_50, tsOpTrue,
      gnS_cx Γ, tsCon_con, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.ff Γ => by
    simp only [gnTm, falseTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_51,
      tsOpFalse, gnS_cx Γ, tsCon_con, tsBind_some, tsGetD_some]
    all_goals rfl
  | _, _, @GnTm.ite Γ A b x y => by
    have ihb : tsModel.toModel.ev [] (gnTm b) = .tm (GnEnv Γ) (fun _ => Bool) (gnEval b) := gnS_tm b
    have ihx := gnS_tm x
    have ihy := gnS_tm y
    have hB : tsModel.toModel.ev [] (boolE (gnCx Γ)) = .con ((_ : GnEnv Γ) × Bool) := by
      simp only [boolE, ext, boolTy, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_14,
        tsOp_48, tsOpExt, tsOpBool, gnS_cx Γ, tsCon_con, tsTy_ty, tsBind_some, tsGetD_some]
    simp only [gnTm, ifTm, Model.ev_op, Model.evL_cons, Model.evL_nil, tsModel_op, tsOp_54, tsOpIf,
      gnS_cx Γ, gnS_A hB (gnS_ty0 A), ihb, ihx, ihy, tsCon_con, tsTy_ty, tsTmL_tm, tsBind_some,
      tsGetD_some, gnS_if]
    all_goals rfl

/-! ## Completeness, and the decision procedure -/

/-- **Completeness for closed booleans**: a derivable `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool`
gives equal values. -/
theorem gnComplete {t u : GnTm [] .bool}
    (h : Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0))) :
    gnEval t PUnit.unit = gnEval u PUnit.unit := by
  have H : tsModel.toModel.ev [] (gnTm t) = tsModel.toModel.ev [] (gnTm u) :=
    (tsModel_sound h [] trivial).2
  rw [gnS_tm t, gnS_tm u] at H
  exact congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit

/-- **The decision procedure** for `◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool`: compare the normal
forms, that is, the values. -/
def gnDecide (t u : GnTm [] .bool) : Bool := gnEval t PUnit.unit == gnEval u PUnit.unit

/-- **The decision procedure is correct**: it answers `true` exactly when the
equation is derivable in `TT.pres`. -/
theorem gnDecide_iff (t u : GnTm [] .bool) :
    gnDecide t u = true ↔ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) := by
  unfold gnDecide
  rw [beq_iff_eq]
  exact ⟨gnEq_of_eval, gnComplete⟩

theorem gnBoolTm_inj {a b : Bool} (h : gnBoolTm a = gnBoolTm b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [gnBoolTm, trueTm, falseTm] at h)

/-- **Equal normal forms, exactly when derivably equal.** -/
theorem gnNorm_iff (t u : GnTm [] .bool) :
    gnNorm t = gnNorm u ↔ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) := by
  refine ⟨fun h => gnEq_of_eval (gnBoolTm_inj h), fun h => ?_⟩
  unfold gnNorm
  rw [gnComplete h]

/-- **The certifying decision procedure**: a certified derivation of
`◇ ⊢ ⟦t⟧ = ⟦u⟧ : Bool` when the normal forms agree, nothing otherwise. -/
def gnDecideD (t u : GnTm [] .bool) : Option (GnEq (gnTm t) (gnTm u) (TmS emp gnB0)) :=
  if h : gnNorm t = gnNorm u then some (gnEqCert t u h) else none

/-- An answer is a certified derivation, and no answer means no derivation. -/
theorem gnDecideD_spec (t u : GnTm [] .bool) :
    (∀ d, gnDecideD t u = some d →
      check TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) d.1 = true) ∧
    (gnDecideD t u = none → ¬ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0))) := by
  refine ⟨fun d _ => d.2, fun h hd => ?_⟩
  unfold gnDecideD at h
  split at h
  · cases h
  · next hne => exact hne ((gnNorm_iff t u).2 hd)

/-- Distinct values: the equation is not derivable. -/
theorem gnNot_derivable {t u : GnTm [] .bool} (h : gnEval t PUnit.unit ≠ gnEval u PUnit.unit) :
    ¬ Derivable TT.pres (.tmEq [] (gnTm t) (gnTm u) (TmS emp gnB0)) :=
  fun hd => h (gnComplete hd)

end Gat
end TreeCalculus
