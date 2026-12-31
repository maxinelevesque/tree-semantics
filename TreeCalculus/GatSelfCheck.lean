/-
# The self-describing loop, stage 2: syntax operations inside the type theory

Stage 1 (`GatSelfCode`) put two functions on codes into the type theory
`giPres` (ℕ, identity types), an operation test and equality. This module
adds the operations a checker needs to take coded syntax apart, as terms of
`giPres` built from `natrec`, Σ-pairs and the dependent `if` of the booleans,
on the Cantor coding of `GatSelfCheckCode`, and proves in the set model
`giModel` that each computes what it should:

* **unpairing** `ginUnpairI g n : Tm g (Σ ℕ ℕ)`, `natrec` iterating the
  diagonal step `(0, y) ↦ (y + 1, 0)`, `(x + 1, y) ↦ (x, y + 1)` (an `if` on
  `isZero x` returning pairs); its meaning is `ginUnpair` (`ginUnpairM_eq`);
* **tail, head, `drop` and lookup** in a coded list, `ginTlI`, `ginHdI`,
  `ginDropI` (a `natrec` on the index whose step is the tail), `ginNthI`;
* **equality of naturals by a double recursion**, `ginEqI g a b`, a `natrec`
  on `a` into `Π ℕ Bool`: `eq 0 = λ b. isZero b`,
  `eq (succ a) = λ b. if isZero b then false else eq a · (pred b)`. Unlike
  stage 1's `isZero ((a ∸ b) + (b ∸ a))`, it computes on `succ` against
  `succ`: `eq (succ n) (succ n)` reduces to `eq n n` by the rules of the
  theory (an internal proof of reflexivity by induction is then a step away,
  but is not done: see `GatSelfCheckProof`, "Not proved here");
* **the variable rule of `check`**, `ginVarOKI g c i a =
  if isZero (drop c i) then false else eq (nth c i) a`: on the codes of a
  context `Γ`, an index `i` and a sort `A` it is the test that `check` makes at
  a variable node, `Γ[i] = A` (`ginVarN_code`).

The closed functions `ginUnpairF : Π ℕ (Σ ℕ ℕ)`, `ginNthF : Π ℕ (Π ℕ ℕ)`,
`ginEqF2 : Π ℕ (Π ℕ Bool)` and `ginVarF : Π ℕ (Π ℕ (Π ℕ Bool))` are λ-abstractions
of these. Their meanings in `giModel` are the Lean functions `ginUnpair`,
`ginNth`, equality and `ginVarN` (`ginEv_unpairF`, `ginEv_nthF`, `ginEv_eqF2`,
`ginEv_varF`). Applied to quoted codes, `ginVarF` decides the variable rule:
`ginEv_varCode`, and with a checked context derivation, **`ginVar_check_iff`**:

  `check P (Γ ⊢ var i : A) (.var dΓ) = true ↔ ginVarF ⌜Γ⌝ i ⌜A⌝` denotes `true`.

Typing derivations of the four closed functions are in `GatSelfCheckTyped`,
the internal proof in `GatSelfCheckProof`.

* `ginST`, `ginPr`, `ginFst`, `ginSnd`, `ginStepI`, **`ginUnpairI`**, `ginTlI`, `ginHdI`,
  **`ginDropI`**, **`ginNthI`**   unpairing and lookup over any context `g`
* `ginNB`, `ginEqBase`, `ginEqStep`, `ginEqFI`, **`ginEqI`**   equality by double recursion
* **`ginVarOKI`**                  the variable rule on codes
* `ginUnpairF`, `ginNthF`, `ginEqF2`, `ginVarF`   the closed functions
* `ginUnpairM`, `ginDropM`, `ginNthM`, `ginEqM`, `ginVarOKM`, and `ginUnpairM_eq`,
  `ginDropM_eq`, `ginNthM_eq`, **`ginEqM_eq`**, **`ginVarOKM_eq`**   the Lean functions the
                                  terms denote, and that they are the intended ones
* **`ginEv_unpairF`**, **`ginEv_nthF`**, **`ginEv_eqF2`**, **`ginEv_varF`**   meanings in `giModel`
* `ginQuoteCtx`, `ginQuoteSrt`, `ginAp3`, `ginEv_ap3`, **`ginEv_varCode`**,
  **`ginVar_check_iff`**, `ginVar_derivable`   the variable rule of `check`, decided by a
                                  term of the theory on quoted codes

Not proved here. All correctness statements here are about the meaning in
the set model, i.e. metatheoretic: that `ginVarF ⌜Γ⌝ i ⌜A⌝ = true` is a
derivable equation of `giPres` whenever `Γ[i] = A` is not shown, and there is
no internal statement about `ginVarF` (its `drop` and `nth` take pairs apart
with `fst` and `snd`, which have no substitution law in `TT.pres`, only a
derivable one, so instances under substitution need conversions not built
here; `GatSelfSub` builds them); what is derived inside the theory is the typing of the functions
(`GatSelfCheckTyped`) and the theorem of `GatSelfCheckProof`. No substitution on codes, no decoding of coded terms,
and the checker fragment is the variable rule only (no operation nodes, no
conversions).
-/
import TreeCalculus.GatSelfCheckSyn
import TreeCalculus.GatSelfCheckCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## What the terms denote, as Lean functions -/

/-- `isZero` and `pred` as the model computes them. -/
noncomputable def ginIsZM (x : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) x
noncomputable def ginPredM (x : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) x

theorem ginIsZM_eq (x : Nat) : ginIsZM x = decide (x = 0) := by cases x <;> rfl
theorem ginPredM_eq (x : Nat) : ginPredM x = x - 1 := by cases x <;> rfl

/-- The diagonal step on Lean's pairs. -/
noncomputable def ginStepM (r : (_ : Nat) × Nat) : (_ : Nat) × Nat :=
  tsIf (C := fun _ => (_ : Nat) × Nat) ⟨r.2 + 1, 0⟩ ⟨ginPredM r.1, r.2 + 1⟩ (ginIsZM r.1)

/-- What `ginUnpairI` denotes. -/
noncomputable def ginUnpairM (n : Nat) : (_ : Nat) × Nat :=
  Nat.rec (motive := fun _ => (_ : Nat) × Nat) ⟨0, 0⟩ (fun _ r => ginStepM r) n

theorem ginUnpairM_eq (n : Nat) : ginUnpairM n = ⟨(ginUnpair n).1, (ginUnpair n).2⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ginStepM (ginUnpairM n) = ⟨(ginStep (ginUnpair n)).1, (ginStep (ginUnpair n)).2⟩
    rw [ih]
    generalize ginUnpair n = p
    obtain ⟨x, y⟩ := p
    cases x <;> rfl

noncomputable def ginTlM (n : Nat) : Nat := (ginUnpairM (ginPredM n)).2
noncomputable def ginHdM (n : Nat) : Nat := (ginUnpairM (ginPredM n)).1
noncomputable def ginDropM (l i : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) l (fun _ r => ginTlM r) i
noncomputable def ginNthM (l i : Nat) : Nat := ginHdM (ginDropM l i)

theorem ginTlM_eq (n : Nat) : ginTlM n = ginTl n := by
  simp only [ginTlM, ginTl, ginPredM_eq, ginUnpairM_eq]

theorem ginHdM_eq (n : Nat) : ginHdM n = ginHd n := by
  simp only [ginHdM, ginHd, ginPredM_eq, ginUnpairM_eq]

theorem ginDropM_eq (l : Nat) : ∀ i, ginDropM l i = ginDrop l i
  | 0 => rfl
  | i + 1 => by
    show ginTlM (ginDropM l i) = ginTl (ginDrop l i)
    rw [ginDropM_eq l i, ginTlM_eq]

theorem ginNthM_eq (l i : Nat) : ginNthM l i = ginNth l i := by
  simp only [ginNthM, ginNth, ginDropM_eq, ginHdM_eq]

/-- What `ginEqFI` denotes: a recursion into `Nat → Bool`. -/
noncomputable def ginEqM (a b : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun b => ginIsZM b)
    (fun _ r b => tsIf (C := fun _ => Bool) false (r (ginPredM b)) (ginIsZM b)) a b

/-- **The double recursion is equality.** -/
theorem ginEqM_eq : ∀ a b : Nat, ginEqM a b = decide (a = b)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => by
    show ginEqM a b = decide (a + 1 = b + 1)
    rw [ginEqM_eq a b]
    simp

noncomputable def ginVarOKM (c i a : Nat) : Bool :=
  tsIf (C := fun _ => Bool) false (ginEqM (ginNthM c i) a) (ginIsZM (ginDropM c i))

/-- **`varOK` denotes the variable rule on codes.** -/
theorem ginVarOKM_eq (c i a : Nat) : ginVarOKM c i a = ginVarN c i a := by
  unfold ginVarOKM ginVarN
  rw [ginEqM_eq, ginNthM_eq, ginIsZM_eq, ginDropM_eq]
  by_cases h : ginDrop c i = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h), decide_eq_true h]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h), decide_eq_false h]
    rfl

/-! ## Meanings in the model -/

/-- Unfold the new syntax. -/
macro "gin_unfold" : tactic => `(tactic| simp only [ginUnpairF, ginNthF, ginEqF2, ginVarF,
  ginUnpairTy, ginNthTy, ginNNB3, ginNNB2, ginVarTy, ginG3, ginN2, ginV3a, ginV3b, ginV3c,
  ginVarOKI, ginEqI, ginEqFI, ginEqStep, ginEqRec, ginEqBase, ginEH, ginER, ginEK, ginEB, ginNB,
  ginNthI, ginDropI, ginHdI, ginTlI, ginUnpairI, ginStepI, ginUH, ginUR, ginST, ginPr, ginFst,
  ginSnd, giIsZeroI, giPredI, giMotN, giMotB, giStepE, giRV, giG2, giVa, giVb, giG1, giN0, giN1,
  giB1, giB2, giV1])

/-- **`λ n. unpair n` denotes Cantor's unpairing.** -/
theorem ginEv_unpairF : giModel.toModel.ev [] ginUnpairF =
    .tm PUnit (fun _ => (x : Nat) → (_ : Nat) × Nat)
      fun _ x => ⟨(ginUnpair x).1, (ginUnpair x).2⟩ := by
  gin_unfold
  gi_eval
  exact congrArg (TsV.tm PUnit _) (funext fun _ => funext fun x => ginUnpairM_eq x)

/-- **`λ l i. nth l i` denotes lookup in coded lists.** -/
theorem ginEv_nthF : giModel.toModel.ev [] ginNthF =
    .tm PUnit (fun _ => (x : Nat) → (y : Nat) → Nat) fun _ x y => ginNth x y := by
  gin_unfold
  gi_eval
  exact congrArg (TsV.tm PUnit _) (funext fun _ => funext fun x => funext fun y => ginNthM_eq x y)

/-- **`λ a b. eq a b` denotes equality.** -/
theorem ginEv_eqF2 : giModel.toModel.ev [] ginEqF2 =
    .tm PUnit (fun _ => (x : Nat) → (y : Nat) → Bool) fun _ x y => decide (x = y) := by
  gin_unfold
  gi_eval
  exact congrArg (TsV.tm PUnit _) (funext fun _ => funext fun x => funext fun y => ginEqM_eq x y)

/-- **`λ c i a. varOK c i a` denotes the variable rule on codes.** -/
theorem ginEv_varF : giModel.toModel.ev [] ginVarF =
    .tm PUnit (fun _ => (x : Nat) → (y : Nat) → (z : Nat) → Bool)
      fun _ x y z => ginVarN x y z := by
  gin_unfold
  gi_eval
  exact congrArg (TsV.tm PUnit _)
    (funext fun _ => funext fun x => funext fun y => funext fun z => ginVarOKM_eq x y z)

/-! ## The variable rule on quoted codes -/

/-- The numerals of the Cantor codes of a context and of a sort. -/
def ginQuoteCtx (Γ : Ctx) : Tm := giNum Examples.TT.emp (ginCodeCtx Γ)
def ginQuoteSrt (A : Srt) : Tm := giNum Examples.TT.emp (ginCodeSrt A)

/-- Application of a closed `F : Π ℕ (Π ℕ (Π ℕ Bool))` to three closed naturals. -/
def ginAp3 (F u w z : Tm) : Tm :=
  giAp2 (Examples.TT.aplTm Examples.TT.emp giN0 ginNNB2 F u) w z

theorem ginEv_ap3 {F u w z : Tm} {f : Nat → Nat → Nat → Bool} {l m n : Nat}
    (hF : giModel.toModel.ev [] F =
      .tm PUnit (fun _ => (x : Nat) → (y : Nat) → (z : Nat) → Bool) fun _ x y z => f x y z)
    (hu : giModel.toModel.ev [] u = .tm PUnit (fun _ => Nat) fun _ => l)
    (hw : giModel.toModel.ev [] w = .tm PUnit (fun _ => Nat) fun _ => m)
    (hz : giModel.toModel.ev [] z = .tm PUnit (fun _ => Nat) fun _ => n) :
    giModel.toModel.ev [] (ginAp3 F u w z) = .tm PUnit (fun _ => Bool) fun _ => f l m n := by
  simp only [ginAp3, giAp2, giAp1, Examples.TT.aplTm, Model.ev_op, Model.evL_cons, Model.evL_nil,
    hF, hu, hw, hz]
  simp only [ginNNB2, ginNNB3, ginG3, ginN2, giN0, giN1, giB1, giB2, giG1, giG2]
  gi_eval

/-- **`varOK ⌜Γ⌝ i ⌜A⌝` denotes the variable test of `check`**: `Γ[i]` is `A`. -/
theorem ginEv_varCode (Γ : Ctx) (i : Nat) (A : Srt) :
    giModel.toModel.ev []
        (ginAp3 ginVarF (ginQuoteCtx Γ) (giNum Examples.TT.emp i) (ginQuoteSrt A)) =
      .tm PUnit (fun _ => Bool) fun _ => ginVarB Γ i A := by
  have h := ginEv_ap3 (u := ginQuoteCtx Γ) (w := giNum Examples.TT.emp i) (z := ginQuoteSrt A)
    ginEv_varF (giEv_num _) (giEv_num _) (giEv_num _)
  rw [ginVarN_code] at h
  exact h

/-- **The variable rule of `check`, decided inside the theory**: given an
accepted derivation of the context, `check` accepts the variable node exactly
when `varOK ⌜Γ⌝ i ⌜A⌝` denotes `true`. -/
theorem ginVar_check_iff (P : Pres) (Γ : Ctx) (i : Nat) (A : Srt) (dΓ : Deriv)
    (hΓ : check P (.ctx Γ) dΓ = true) :
    check P (.tm Γ (.var i) A) (.var dΓ) = true ↔
      giModel.toModel.ev []
          (ginAp3 ginVarF (ginQuoteCtx Γ) (giNum Examples.TT.emp i) (ginQuoteSrt A)) =
        .tm PUnit (fun _ => Bool) fun _ => true := by
  rw [ginEv_varCode, ginCheck_var, hΓ, Bool.and_true]
  constructor
  · intro h; rw [h]
  · intro h
    exact congrFun (eq_of_heq (TsV.tm.inj h).2.2) PUnit.unit

/-- So a derivable context and a `true` from `varOK` give a derivable variable. -/
theorem ginVar_derivable (P : Pres) (Γ : Ctx) (i : Nat) (A : Srt)
    (hΓ : Derivable P (.ctx Γ))
    (h : giModel.toModel.ev []
          (ginAp3 ginVarF (ginQuoteCtx Γ) (giNum Examples.TT.emp i) (ginQuoteSrt A)) =
        .tm PUnit (fun _ => Bool) fun _ => true) :
    Derivable P (.tm Γ (.var i) A) := by
  obtain ⟨dΓ, hd⟩ := check_complete hΓ
  exact check_sound _ ((ginVar_check_iff P Γ i A dΓ hd).2 h)

end Gat
end TreeCalculus
