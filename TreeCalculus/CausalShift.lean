/-
# The natural-number later presheaf is the shift

**`matchingZeroEquiv`** identifies the unique empty matching family with the
one-element type. **`matchingSuccEquiv`** evaluates a compatible family at
its greatest predecessor, with inverse given by restriction and both round
trips proved. **`laterShiftIso`** packages these identifications as inverse
presheaf morphisms. `matching_restrict_succ` and `next_succ` give the
restriction and next equations explicitly.

**`lob_shift`** gives the unique section satisfying the ordinary initial
value and successor recursion for any morphism from the shift to `X`.
`lobSection_succ` states the successor equation for the original causal Löb
section. The predicate comparison remains W1's `Causal.gfix_nat`.

Not proved here. No Mathlib categorical bridge, realizability-valued
presheaf comparison, or interaction-net run instance is constructed.
-/
import TreeCalculus.CausalCore

namespace TreeCalculus.Causal.Shift

universe v w

/-- An explicit equivalence, using only core Lean. -/
structure FibreEquiv (A : Type v) (B : Type w) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

variable (X : Presheaf.{0,v} natTime)

/-- Convert the reflexive causal order on naturals to the usual order. -/
theorem le_nat {m n : Nat} (h : natTime.le m n) : m ≤ n := by
  rcases h with h | h
  · exact Nat.le_of_eq h
  · exact Nat.le_of_lt h

/-- Convert the usual order to its reflexive causal presentation. -/
theorem nat_le {m n : Nat} (h : m ≤ n) : natTime.le m n :=
  Nat.eq_or_lt_of_le h

/-- The empty predecessor diagram has its canonical matching family. -/
def emptyMatching : Presheaf.Matching X 0 where
  val d hd := False.elim (Nat.not_lt_zero d hd)
  compatible hd _ := False.elim (Nat.not_lt_zero _ hd)

/-- All matching families at zero coincide. -/
theorem matching_zero_unique (x : Presheaf.Matching X 0) : x = emptyMatching X :=
  Presheaf.Matching.ext fun d hd => False.elim (Nat.not_lt_zero d hd)

/-- The zero fibre is explicitly equivalent to a singleton. -/
def matchingZeroEquiv : FibreEquiv (Presheaf.Matching X 0) PUnit where
  toFun _ := PUnit.unit
  invFun _ := emptyMatching X
  left_inv x := (matching_zero_unique X x).symm
  right_inv y := by cases y; rfl

/-- Extend a value at the greatest predecessor by all its restrictions. -/
def fromSucc (n : Nat) (x : X.Obj n) : Presheaf.Matching X (n + 1) where
  val _d hd := X.res (nat_le (Nat.le_of_lt_succ hd)) x
  compatible _ _ := X.res_comp _ _ x

/-- Restricting a value to itself recovers it. -/
theorem eval_fromSucc (n : Nat) (x : X.Obj n) :
    (fromSucc X n x).val n (Nat.lt_succ_self n) = x :=
  X.res_id n x

/-- Compatibility recovers a whole family from its greatest predecessor. -/
theorem fromSucc_eval (n : Nat) (x : Presheaf.Matching X (n + 1)) :
    fromSucc X n (x.val n (Nat.lt_succ_self n)) = x := by
  apply Presheaf.Matching.ext
  intro d hd
  exact x.compatible (Nat.lt_succ_self n) (nat_le (Nat.le_of_lt_succ hd))

/-- The successor fibre is explicitly equivalent to the preceding fibre of X. -/
def matchingSuccEquiv (n : Nat) :
    FibreEquiv (Presheaf.Matching X (n + 1)) (X.Obj n) where
  toFun x := x.val n (Nat.lt_succ_self n)
  invFun := fromSucc X n
  left_inv := fromSucc_eval X n
  right_inv := eval_fromSucc X n

/-- Evaluation commutes with restriction between successor stages. -/
theorem matching_restrict_succ {m n : Nat} (h : m ≤ n)
    (x : Presheaf.Matching X (n + 1)) :
    (Presheaf.Matching.restrict (nat_le (Nat.succ_le_succ h)) x).val m
        (Nat.lt_succ_self m) =
      X.res (nat_le h) (x.val n (Nat.lt_succ_self n)) :=
  (x.compatible (Nat.lt_succ_self n) (nat_le h)).symm

/-- Next at a successor stage is precisely the adjacent restriction of X. -/
theorem next_succ (n : Nat) (x : X.Obj (n + 1)) :
    (matchingSuccEquiv X n).toFun ((Presheaf.next X).app (n + 1) x) =
      X.res (Or.inr (Nat.lt_succ_self n)) x := rfl

/-- The usual shifted fibres, with a singleton at zero. -/
def shiftedObj : Nat → Type v
  | 0 => PUnit
  | n + 1 => X.Obj n

/-- Restrictions of the shift are those of X above zero. -/
def shiftedRes : ∀ {m n : Nat}, natTime.le m n → shiftedObj X n → shiftedObj X m := by
  intro m n h x
  cases m with
  | zero => exact PUnit.unit
  | succ m =>
    cases n with
    | zero => exact False.elim (by have := le_nat h; omega)
    | succ n => exact X.res (nat_le (by have := le_nat h; omega)) x

/-- The standard natural-number shift as a core presheaf. -/
def shifted : Presheaf.{0,v} natTime where
  Obj := shiftedObj X
  res := shiftedRes X
  res_id n x := by
    cases n with
    | zero => cases x; rfl
    | succ n => exact X.res_id n x
  res_comp := by
    intro a b c h k x
    cases a with
    | zero => rfl
    | succ a =>
      cases b with
      | zero => exact False.elim (by have := le_nat h; omega)
      | succ b =>
        cases c with
        | zero => exact False.elim (by have := le_nat k; omega)
        | succ c => exact X.res_comp _ _ x

/-- Evaluate matching families to obtain the shift. -/
def laterToShift : Presheaf.Hom X.later (shifted X) where
  app n x := match n with
    | 0 => PUnit.unit
    | n + 1 => x.val n (Nat.lt_succ_self n)
  natural := by
    intro m n h x
    cases m with
    | zero => rfl
    | succ m =>
      cases n with
      | zero => exact False.elim (by have := le_nat h; omega)
      | succ n =>
        exact x.compatible (Nat.lt_succ_self n)
          (nat_le (by have := le_nat h; omega))

/-- Extend shifted values into compatible predecessor families. -/
def shiftToLater : Presheaf.Hom (shifted X) X.later where
  app n x := match n with
    | 0 => emptyMatching X
    | n + 1 => fromSucc X n x
  natural := by
    intro m n h x
    cases m with
    | zero => exact matching_zero_unique X _
    | succ m =>
      cases n with
      | zero => exact False.elim (by have := le_nat h; omega)
      | succ n =>
        apply Presheaf.Matching.ext
        intro d hd
        exact (X.res_comp _ _ x).symm

/-- A core presheaf isomorphism, with pointwise inverse equations. -/
structure PresheafIso (A B : Presheaf.{0,v} natTime) where
  hom : Presheaf.Hom A B
  inv : Presheaf.Hom B A
  inv_hom : ∀ n x, inv.app n (hom.app n x) = x
  hom_inv : ∀ n x, hom.app n (inv.app n x) = x

/-- Later and the ordinary shift are isomorphic as presheaves. -/
def laterShiftIso : PresheafIso X.later (shifted X) where
  hom := laterToShift X
  inv := shiftToLater X
  inv_hom n x := by
    cases n with
    | zero => exact (matching_zero_unique X x).symm
    | succ n => exact fromSucc_eval X n x
  hom_inv n x := by
    cases n with
    | zero => cases x; rfl
    | succ n => exact eval_fromSucc X n x

/-- The initial and successor equations of familiar step-indexed recursion. -/
def StepFixed (f : Presheaf.Hom (shifted X) X) (s : Presheaf.Section X) : Prop :=
  s.val 0 = f.app 0 PUnit.unit ∧ ∀ n, s.val (n + 1) = f.app (n + 1) (s.val n)

/-- Under the isomorphism, the causal fixed-section equation is step recursion. -/
theorem fixed_iff_stepFixed (f : Presheaf.Hom (shifted X) X) (s : Presheaf.Section X) :
    Presheaf.Fixed ((laterToShift X).comp f) s ↔ StepFixed X f s := by
  constructor
  · intro h
    exact ⟨h 0, fun n => h (n + 1)⟩
  · rintro ⟨h0, hs⟩ n
    cases n with
    | zero => exact h0
    | succ n => exact hs n

/-- Löb on natural-number presheaves is the unique initial/successor recursion. -/
theorem lob_shift (f : Presheaf.Hom (shifted X) X) :
    ∃ s : Presheaf.Section X, StepFixed X f s ∧
      ∀ t : Presheaf.Section X, StepFixed X f t → t = s := by
  obtain ⟨s, hs, hu⟩ := Presheaf.lob ((laterToShift X).comp f)
  exact ⟨s, (fixed_iff_stepFixed X f s).mp hs,
    fun t ht => hu t ((fixed_iff_stepFixed X f t).mpr ht)⟩

/-- The original causal Löb section uses only its immediately preceding value. -/
theorem lobSection_succ (f : Presheaf.Hom X.later X) (n : Nat) :
    (Presheaf.lobSection f).val (n + 1) =
      f.app (n + 1) (fromSucc X n ((Presheaf.lobSection f).val n)) := by
  rw [Presheaf.lobSection_fixed f (n + 1)]
  exact congrArg (f.app (n + 1))
    (fromSucc_eval X n ((Presheaf.lobSection f).matching (n + 1))).symm

end TreeCalculus.Causal.Shift
