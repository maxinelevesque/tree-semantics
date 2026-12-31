/-
# The self-describing loop, stage 1: GAT syntax inside the type theory

`giPres` (`GatSelf`) has natural numbers. This module codes the syntax of
GATs (`GatCore`: terms, sorts, contexts, declarations, presentations,
judgements) as natural numbers, so as closed terms `⌜x⌝ = succⁿ 0 : Tm ◇ ℕ` of
the type theory, and writes the first pieces of the checker as functions of
the type theory, closed terms of type `ℕ → Bool` and `ℕ → ℕ → Bool` built with
`natrec`, whose meaning in the model of `GatSelfModel` is proved to be the
Lean function they are meant to compute.

**The coding** (`GatSelfGodel`): pairs are `⟨a, b⟩ = 2ᵃ (2b + 1)`, terms
`var i ↦ 2i` and `op f ts ↦ 2 ⟨f, ⌜ts⌝⟩ + 1`, and sorts, contexts,
declarations, presentations and judgements are coded injectively from these.
Here the code `n` becomes the numeral `succⁿ 0`: every numeral is a
well-typed closed term of `ℕ` (`giNum_typed`, by induction on `n` with the
rules of `Derivable`), different codes give different numerals, and the
theory proves two quoted terms equal exactly when they are equal
(`giQuote_eq_iff`, one direction through the model).

**Pieces of the checker inside the theory.**
* `giIsOpF : Tm ◇ (Π ℕ Bool)` is `λ n. natrec Bool false (λ m b. if b then false else true) n`,
  the parity of `n`, which on the code of a term says whether it is an
  operation (`op`) or a variable: the first case distinction of `check`.
  In the model, `giIsOpF · ⌜t⌝` is `true` exactly for operations
  (`giEv_isOp`).
* `giEqF : Tm ◇ (Π ℕ (Π ℕ Bool))` is equality of naturals, written with
  first-order `natrec` only: `isZero ((a ∸ b) + (b ∸ a))`, with `∸`, `+`,
  predecessor and `isZero` each one `natrec`. In the model,
  `giEqF · ⌜s⌝ · ⌜t⌝` is `true` exactly when `s = t` (`giEv_eqCode`): the
  syntactic equality test `Tm.beq` that `check` uses everywhere, inside the
  theory.

* `giQuote`, **`giNum_typed`**, `giQuote_typed`, `giNum_inj`, **`giQuote_inj`**,
  **`giQuote_eq_iff`**            `⌜t⌝ : Tm ◇ ℕ`, typed, injective, and
                                  `◇ ⊢ ⌜s⌝ = ⌜t⌝ : ℕ` derivable iff `s = t`
* `giIsOpF`, `giOdd`, **`giEv_isOp`**   the internal "is an operation" test, and its meaning
* `giPredI`, `giAddI`, `giSubI`, `giIsZeroI`, `giEqF`, **`giEv_eqF`**, **`giEv_eqCode`**
                                  internal arithmetic and equality of codes, and their meaning

Not proved here. The correctness of the internal functions is proved in the
model (`giModel`), not as derivable equations of the theory: that
`giEqF · ⌜s⌝ · ⌜t⌝ = true` is derivable for all `s = t` is not shown (`GatSelfDemo`
checks applied instances of `giIsOpF` and the typing of `giEqF`, but no
applied equation of `giEqF`). The internal functions are a first piece only:
there is no internal unpairing, lookup in a coded list, substitution, or
checker of derivations here (`GatSelfCheck*` later adds unpairing and lookup
for a Cantor coding, the variable rule, and an internal induction proof); derivation trees (`Deriv`) are not coded here.
Nothing is said about the type theory proving facts about the codes
(induction over codes, internal soundness); those are the next stages.
-/
import TreeCalculus.GatSelfModel
import TreeCalculus.GatSelfGodel

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## Codes as numerals of the type theory -/

/-- **`⌜t⌝ : Tm ◇ ℕ`**, the numeral of the code of `t`. -/
def giQuote (t : Tm) : Tm := giNum Examples.TT.emp (giCodeTm t)

theorem giSucc_inj {g a b : Tm} (h : giSucc g a = giSucc g b) : a = b := by
  have h2 := (Tm.op.inj h).2
  have h3 := (List.cons.inj h2).2
  exact (List.cons.inj h3).1

theorem giNum_inj {g : Tm} : ∀ {m n : Nat}, giNum g m = giNum g n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [giNum, giZero, giSucc] at h
  | _ + 1, 0, h => by simp [giNum, giZero, giSucc] at h
  | m + 1, n + 1, h => by
    have h' : giSucc g (giNum g m) = giSucc g (giNum g n) := h
    rw [giNum_inj (giSucc_inj h')]

/-- **Quoting is injective.** -/
theorem giQuote_inj {s t : Tm} (h : giQuote s = giQuote t) : s = t :=
  giCodeTm_inj s t (giNum_inj h)

/-- `◇ : Con`. -/
theorem giEmp_tm : Derivable giPres (.tm [] Examples.TT.emp Con) :=
  Derivable.op (f := 21) (Δ := []) (B := Con) (σ := []) rfl (.argsNil .teleNil)

/-- **Every numeral is a closed term of `ℕ`**: `◇ ⊢ succⁿ 0 : ℕ` is derivable. -/
theorem giNum_typed : ∀ n : Nat, Derivable giPres
    (.tm [] (giNum Examples.TT.emp n) (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
  | 0 => Derivable.op (f := 75) (Δ := [Con]) (B := TmS (v 0) (giNatTy (v 0)))
      (σ := [Examples.TT.emp]) rfl (.argsCons giEmp_tm (.argsNil .teleNil))
  | n + 1 => Derivable.op (f := 76) (Δ := [Con, TmS (v 0) (giNatTy (v 0))])
      (B := TmS (v 0) (giNatTy (v 0))) (σ := [Examples.TT.emp, giNum Examples.TT.emp n]) rfl
      (.argsCons giEmp_tm (.argsCons (giNum_typed n) (.argsNil .teleNil)))

/-- **`◇ ⊢ ⌜t⌝ : ℕ`** for every term `t`. -/
theorem giQuote_typed (t : Tm) : Derivable giPres
    (.tm [] (giQuote t) (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :=
  giNum_typed _

/-- **The theory identifies two quotes exactly when the terms are equal**:
`◇ ⊢ ⌜s⌝ = ⌜t⌝ : ℕ` is derivable iff `s = t` (the hard direction through the
model, where `⌜t⌝` denotes the code of `t`). -/
theorem giQuote_eq_iff (s t : Tm) : Derivable giPres
    (.tmEq [] (giQuote s) (giQuote t) (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) ↔ s = t := by
  constructor
  · intro h
    have H := (giModel_sound h [] trivial).2
    simp only [giQuote] at H
    rw [giEv_num, giEv_num] at H
    exact giCodeTm_inj s t (congrFun (eq_of_heq (TsV.tm.inj H).2.2) PUnit.unit)
  · rintro rfl
    exact .refl (giQuote_typed s)

/-! ## The first piece of the checker: is a coded term an operation? -/

/-- `◇.ℕ`, `ℕ` over `◇`, over `◇.ℕ`, and `Bool` over `◇.ℕ` and `◇.ℕ.ℕ`. -/
def giG1 : Tm := giNE Examples.TT.emp
def giN0 : Tm := giNatTy Examples.TT.emp
def giN1 : Tm := giNatTy giG1
def giB1 : Tm := Examples.TT.boolTy giG1
def giB2 : Tm := Examples.TT.boolTy (giNE giG1)

/-- The variable `n : Tm (◇.ℕ) ℕ[p]`. -/
def giV1 : Tm := qS Examples.TT.emp giN0

/-- Negation `if b then false else true` over a context `g`, for `b : Tm g Bool`. -/
def giNotI (g b : Tm) : Tm :=
  Examples.TT.ifTm g (Examples.TT.boolTy (Examples.TT.boolE g)) (Examples.TT.falseTm g)
    (Examples.TT.trueTm g) b

/-- `natrec Bool false (λ m b. ¬ b) n` over `◇.ℕ`: the parity of `n`. -/
def giIsOpBody : Tm :=
  giRec giG1 giB2 (Examples.TT.falseTm giG1)
    (giNotI (ext (giNE giG1) giB2) (qS (giNE giG1) giB2)) giV1

/-- **`λ n. natrec Bool false (λ m b. ¬ b) n : Π ℕ Bool`**, the internal test "the
coded term is an operation". -/
def giIsOpF : Tm := Examples.TT.lamTm Examples.TT.emp giN0 giB1 giIsOpBody

/-- `Π ℕ Bool` over `◇`. -/
def giNBTy : Tm := Examples.TT.piTy Examples.TT.emp giN0 giB1

/-- Application of a closed `F : Π ℕ Bool` to a closed `u : ℕ`. -/
def giAp1 (F u : Tm) : Tm := Examples.TT.aplTm Examples.TT.emp giN0 giB1 F u

/-- Parity. -/
def giOdd : Nat → Bool
  | 0 => false
  | n + 1 => !giOdd n

theorem giOdd_two_mul : ∀ i : Nat, giOdd (2 * i) = false
  | 0 => rfl
  | i + 1 => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
    simp only [giOdd, giOdd_two_mul i, Bool.not_false, Bool.not_true]

theorem giOdd_two_mul_add_one (i : Nat) : giOdd (2 * i + 1) = true := by
  simp only [giOdd, giOdd_two_mul i, Bool.not_false]

/-- Whether a term is an operation. -/
def giIsOpB : Tm → Bool
  | .var _ => false
  | .op _ _ => true

theorem giOdd_code (t : Tm) : giOdd (giCodeTm t) = giIsOpB t := by
  cases t with
  | var i => exact giOdd_two_mul i
  | op f ts => exact giOdd_two_mul_add_one _

theorem giRec_odd : ∀ x : Nat,
    Nat.rec (motive := fun _ => Bool) false (fun _ r => tsIf (C := fun _ => Bool) false true r) x =
      giOdd x
  | 0 => rfl
  | x + 1 => by
    show tsIf (C := fun _ => Bool) false true
      (Nat.rec (motive := fun _ => Bool) false (fun _ r => tsIf (C := fun _ => Bool) false true r) x) =
        giOdd (x + 1)
    rw [giRec_odd x]
    simp only [giOdd]
    cases giOdd x <;> rfl

/-- **The internal test computes parity** in the model. -/
theorem giEv_isOpF : giModel.toModel.ev [] giIsOpF =
    .tm PUnit (fun _ => (x : Nat) → Bool) fun _ x => giOdd x := by
  simp only [giIsOpF, giIsOpBody, giNotI, giG1, giN0, giB1, giB2, giV1]
  gi_eval
  exact congrArg (TsV.tm PUnit _) (funext fun _ => funext fun x => giRec_odd x)

/-- Application in the model, for a closed `F : Π ℕ Bool` and a closed `u : ℕ`. -/
theorem giEv_ap1 {F u : Tm} {f : Nat → Bool} {n : Nat}
    (hF : giModel.toModel.ev [] F = .tm PUnit (fun _ => (x : Nat) → Bool) fun _ x => f x)
    (hu : giModel.toModel.ev [] u = .tm PUnit (fun _ => Nat) fun _ => n) :
    giModel.toModel.ev [] (giAp1 F u) = .tm PUnit (fun _ => Bool) fun _ => f n := by
  simp only [giAp1, Examples.TT.aplTm, Model.ev_op, Model.evL_cons, Model.evL_nil, hF, hu]
  simp only [giN0, giB1, giG1]
  gi_eval

/-- **`isOp ⌜t⌝` is `true` exactly when `t` is an operation**, in the model. -/
theorem giEv_isOp (t : Tm) : giModel.ev [] (giAp1 giIsOpF (giQuote t)) =
    .tm PUnit (fun _ => Bool) fun _ => giIsOpB t := by
  have hu : giModel.toModel.ev [] (giQuote t) = .tm PUnit (fun _ => Nat) fun _ => giCodeTm t :=
    giEv_num (giCodeTm t)
  show giModel.toModel.ev [] _ = _
  rw [giEv_ap1 giEv_isOpF hu, giOdd_code]

/-! ## Equality of codes inside the theory -/

/-- `ℕ` as the motive over `g.ℕ`, and `Bool`. -/
def giMotN (g : Tm) : Tm := giNatTy (giNE g)
def giMotB (g : Tm) : Tm := Examples.TT.boolTy (giNE g)
/-- `g.ℕ.C`, the context of a step. -/
def giStepE (g c : Tm) : Tm := ext (giNE g) c
/-- The previous result `r = q : Tm (g.ℕ.C) C[p]` in a step. -/
def giRV (g c : Tm) : Tm := qS (giNE g) c

/-- Predecessor, `natrec ℕ 0 (λ m r. m) x`, over `g`. -/
def giPredI (g x : Tm) : Tm :=
  giRec g (giMotN g) (giZero g) (giPredV g (giMotN g)) x
/-- Addition, `natrec ℕ x (λ m r. succ r) y`, over `g`. -/
def giAddI (g x y : Tm) : Tm :=
  giRec g (giMotN g) x (giSucc (giStepE g (giMotN g)) (giRV g (giMotN g))) y
/-- Truncated subtraction, `natrec ℕ x (λ m r. pred r) y`, over `g`. -/
def giSubI (g x y : Tm) : Tm :=
  giRec g (giMotN g) x (giPredI (giStepE g (giMotN g)) (giRV g (giMotN g))) y
/-- `isZero x = natrec Bool true (λ m r. false) x`, over `g`. -/
def giIsZeroI (g x : Tm) : Tm :=
  giRec g (giMotB g) (Examples.TT.trueTm g) (Examples.TT.falseTm (giStepE g (giMotB g))) x

/-- `◇.ℕ.ℕ`, and its two variables `a = q[p]` and `b = q`. -/
def giG2 : Tm := giNE giG1
def giVa : Tm := tmSub giG2 giG1 giN1 giV1 (pS giG1 giN1)
def giVb : Tm := qS giG1 giN1

/-- `isZero ((a ∸ b) + (b ∸ a))` over `a b : ℕ`. -/
def giEqBody : Tm :=
  giIsZeroI giG2 (giAddI giG2 (giSubI giG2 giVa giVb) (giSubI giG2 giVb giVa))

/-- **`λ a b. isZero ((a ∸ b) + (b ∸ a)) : Π ℕ (Π ℕ Bool)`**, equality of
naturals, so of codes. -/
def giEqF : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 giB2)
    (Examples.TT.lamTm giG1 giN1 giB2 giEqBody)

/-- `Π ℕ (Π ℕ Bool)` over `◇`. -/
def giNNBTy : Tm := Examples.TT.piTy Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 giB2)

theorem giRec_pred : ∀ x : Nat,
    Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) x = x - 1
  | 0 => rfl
  | _ + 1 => rfl

theorem giRec_add (x : Nat) : ∀ y : Nat,
    Nat.rec (motive := fun _ => Nat) x (fun _ r => r + 1) y = x + y
  | 0 => rfl
  | y + 1 => by
    show Nat.rec (motive := fun _ => Nat) x (fun _ r => r + 1) y + 1 = x + (y + 1)
    rw [giRec_add x y]
    omega

theorem giRec_sub (x : Nat) : ∀ y : Nat,
    Nat.rec (motive := fun _ => Nat) x
      (fun _ r => Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) r) y = x - y
  | 0 => by show x = x - 0; omega
  | y + 1 => by
    show Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m)
      (Nat.rec (motive := fun _ => Nat) x
        (fun _ r => Nat.rec (motive := fun _ => Nat) 0 (fun m _ => m) r) y) = x - (y + 1)
    rw [giRec_sub x y, giRec_pred]
    omega

theorem giRec_isZero : ∀ x : Nat,
    Nat.rec (motive := fun _ => Bool) true (fun _ _ => false) x = decide (x = 0)
  | 0 => rfl
  | _ + 1 => rfl

theorem giEqNat (a b : Nat) : decide (a - b + (b - a) = 0) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : a - b + (b - a) ≠ 0 := by omega
    rw [decide_eq_false this, decide_eq_false h]

/-- **The internal equality is equality** in the model. -/
theorem giEv_eqF : giModel.toModel.ev [] giEqF =
    .tm PUnit (fun _ => (x : Nat) → (y : Nat) → Bool) fun _ x y => decide (x = y) := by
  simp only [giEqF, giEqBody, giIsZeroI, giAddI, giSubI, giPredI, giMotN, giMotB, giStepE, giRV,
    giG2, giVa, giVb, giG1, giN0, giN1, giB2, giV1]
  gi_eval
  refine congrArg (TsV.tm PUnit _) (funext fun _ => funext fun x => funext fun y => ?_)
  simp only [giRec_sub, giRec_add, giRec_isZero, giEqNat]

/-- Application of a closed `F : Π ℕ (Π ℕ Bool)` to two closed naturals,
`(F · u) · w`, the inner application converted to `Π ℕ Bool`. -/
def giAp2 (F u w : Tm) : Tm :=
  giAp1 (Examples.TT.aplTm Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1 giB2) F u) w

theorem giEv_ap2 {F u w : Tm} {f : Nat → Nat → Bool} {m n : Nat}
    (hF : giModel.toModel.ev [] F =
      .tm PUnit (fun _ => (x : Nat) → (y : Nat) → Bool) fun _ x y => f x y)
    (hu : giModel.toModel.ev [] u = .tm PUnit (fun _ => Nat) fun _ => m)
    (hw : giModel.toModel.ev [] w = .tm PUnit (fun _ => Nat) fun _ => n) :
    giModel.toModel.ev [] (giAp2 F u w) = .tm PUnit (fun _ => Bool) fun _ => f m n := by
  simp only [giAp2, giAp1, Examples.TT.aplTm, Model.ev_op, Model.evL_cons, Model.evL_nil, hF, hu,
    hw]
  simp only [giN0, giN1, giB1, giB2, giG1]
  gi_eval

theorem giDecide_code (s t : Tm) : decide (giCodeTm s = giCodeTm t) = s.beq t := by
  cases h : s.beq t with
  | true =>
    rw [(Tm.beq_iff s t).1 h]
    simp
  | false =>
    have : giCodeTm s ≠ giCodeTm t := fun e => by
      rw [giCodeTm_inj s t e] at h
      exact absurd ((Tm.beq_iff t t).2 rfl) (by rw [h]; decide)
    simp [this]

/-- **`eq ⌜s⌝ ⌜t⌝` is `true` exactly when `s = t`** (`Tm.beq`, the syntactic
equality the checker uses), in the model. -/
theorem giEv_eqCode (s t : Tm) : giModel.ev [] (giAp2 giEqF (giQuote s) (giQuote t)) =
    .tm PUnit (fun _ => Bool) fun _ => s.beq t := by
  have hu : giModel.toModel.ev [] (giQuote s) = .tm PUnit (fun _ => Nat) fun _ => giCodeTm s :=
    giEv_num (giCodeTm s)
  have hw : giModel.toModel.ev [] (giQuote t) = .tm PUnit (fun _ => Nat) fun _ => giCodeTm t :=
    giEv_num (giCodeTm t)
  show giModel.toModel.ev [] _ = _
  rw [giEv_ap2 giEv_eqF hu hw, giDecide_code]

end Gat
end TreeCalculus
