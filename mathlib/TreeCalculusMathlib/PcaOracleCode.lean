/-
# Effective raw indices for finite oracle programs

**`pco14Head_smaller`** proves that every decoded recursive subprogram has
a smaller raw index. **`pco14Head_pair`**, **`pco14Head_comp`**,
**`pco14Head_prec`**, and **`pco14Head_rfind`** identify the actual arithmetic
constructor codes. **`pco14Curry_primrec`** proves that program specialization
is an ordinary primitive recursive transformation, independent of the oracle.

Not proved here. Syntax and effective specialization do not yet supply an
oracle universal evaluator, PCA combinators, or oracle separation. Those
require the independently defined evaluation and its relative recursiveness.
-/
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.RecursiveIn
import Lean.Elab.Tactic.Omega

namespace TreeCalculus
namespace Bridge

inductive pco14Instr where
  | zero | succ | left | right | oracle
  | pair (f g : Nat)
  | comp (f g : Nat)
  | prec (f g : Nat)
  | rfind (f : Nat)
  deriving DecidableEq, Repr

def pco14Zero : Nat := 0
def pco14Succ : Nat := 1
def pco14Left : Nat := 2
def pco14Right : Nat := 3
def pco14Oracle : Nat := 4

def pco14Pair (f g : Nat) : Nat := 4 * Nat.pair f g + 5
def pco14Comp (f g : Nat) : Nat := 4 * Nat.pair f g + 6
def pco14Prec (f g : Nat) : Nat := 4 * Nat.pair f g + 7
def pco14Rfind (f : Nat) : Nat := 4 * f + 8

/-- Every natural is a program index; the tail is split into four constructor tags. -/
def pco14Head (e : Nat) : pco14Instr :=
  if e = 0 then .zero else
  if e = 1 then .succ else
  if e = 2 then .left else
  if e = 3 then .right else
  if e = 4 then .oracle else
    let n := e - 5
    let m := n / 4
    if n % 4 = 0 then .pair m.unpair.1 m.unpair.2 else
    if n % 4 = 1 then .comp m.unpair.1 m.unpair.2 else
    if n % 4 = 2 then .prec m.unpair.1 m.unpair.2 else .rfind m

@[simp] theorem pco14Head_zero : pco14Head pco14Zero = .zero := rfl
@[simp] theorem pco14Head_succ : pco14Head pco14Succ = .succ := rfl
@[simp] theorem pco14Head_left : pco14Head pco14Left = .left := rfl
@[simp] theorem pco14Head_right : pco14Head pco14Right = .right := rfl
@[simp] theorem pco14Head_oracle : pco14Head pco14Oracle = .oracle := rfl

theorem pco14Head_tail (n : Nat) :
    pco14Head (n + 5) =
      if n % 4 = 0 then .pair (n / 4).unpair.1 (n / 4).unpair.2 else
      if n % 4 = 1 then .comp (n / 4).unpair.1 (n / 4).unpair.2 else
      if n % 4 = 2 then .prec (n / 4).unpair.1 (n / 4).unpair.2 else .rfind (n / 4) := by
  simp [pco14Head]

@[simp] theorem pco14Head_pair (f g : Nat) : pco14Head (pco14Pair f g) = .pair f g := by
  unfold pco14Pair
  rw [pco14Head_tail]
  have hd : (4 * Nat.pair f g) / 4 = Nat.pair f g := by omega
  have hm : (4 * Nat.pair f g) % 4 = 0 := by omega
  simp [hd, hm, Nat.unpair_pair]

@[simp] theorem pco14Head_comp (f g : Nat) : pco14Head (pco14Comp f g) = .comp f g := by
  change pco14Head ((4 * Nat.pair f g + 1) + 5) = _
  rw [pco14Head_tail]
  have hd : (4 * Nat.pair f g + 1) / 4 = Nat.pair f g := by omega
  have hm : (4 * Nat.pair f g + 1) % 4 = 1 := by omega
  simp [hd, hm, Nat.unpair_pair]

@[simp] theorem pco14Head_prec (f g : Nat) : pco14Head (pco14Prec f g) = .prec f g := by
  change pco14Head ((4 * Nat.pair f g + 2) + 5) = _
  rw [pco14Head_tail]
  have hd : (4 * Nat.pair f g + 2) / 4 = Nat.pair f g := by omega
  have hm : (4 * Nat.pair f g + 2) % 4 = 2 := by omega
  simp [hd, hm, Nat.unpair_pair]

@[simp] theorem pco14Head_rfind (f : Nat) : pco14Head (pco14Rfind f) = .rfind f := by
  change pco14Head ((4 * f + 3) + 5) = _
  rw [pco14Head_tail]
  have hd : (4 * f + 3) / 4 = f := by omega
  have hm : (4 * f + 3) % 4 = 3 := by omega
  simp [hd, hm]

/-- The actual decoder decreases on every recursive program position. -/
theorem pco14Head_smaller (e : Nat) :
    match pco14Head e with
    | .pair f g | .comp f g | .prec f g => f < e ∧ g < e
    | .rfind f => f < e
    | _ => True := by
  by_cases he : e < 5
  · have ha : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp [pco14Head]
  · have heq : (e - 5) + 5 = e := by omega
    have hhead := pco14Head_tail (e - 5)
    rw [heq] at hhead
    rw [hhead]
    have hd := Nat.div_le_self (e - 5) 4
    have hq : (e - 5) / 4 < e := by omega
    have hl := lt_of_le_of_lt (Nat.unpair_left_le ((e - 5) / 4)) hq
    have hr := lt_of_le_of_lt (Nat.unpair_right_le ((e - 5) / 4)) hq
    by_cases h0 : (e - 5) % 4 = 0
    · simpa only [if_pos h0] using And.intro hl hr
    · by_cases h1 : (e - 5) % 4 = 1
      · simpa only [if_neg h0, if_pos h1] using And.intro hl hr
      · by_cases h2 : (e - 5) % 4 = 2
        · simpa only [if_neg h0, if_neg h1, if_pos h2] using And.intro hl hr
        · simpa only [if_neg h0, if_neg h1, if_neg h2] using hq

def pco14Const : Nat → Nat
  | 0 => pco14Zero
  | n + 1 => pco14Comp pco14Succ (pco14Const n)

def pco14Id : Nat := pco14Pair pco14Left pco14Right

def pco14Curry (e a : Nat) : Nat :=
  pco14Comp e (pco14Pair (pco14Const a) pco14Id)

theorem pco14Pair_primrec : Primrec₂ pco14Pair :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))
    (Primrec.const 5)

theorem pco14Comp_primrec : Primrec₂ pco14Comp :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))
    (Primrec.const 6)

theorem pco14Prec_primrec : Primrec₂ pco14Prec :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) (Primrec₂.natPair.comp Primrec.fst Primrec.snd))
    (Primrec.const 7)

theorem pco14Rfind_primrec : Primrec pco14Rfind :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 8)

theorem pco14Const_primrec : Primrec pco14Const :=
  (Primrec.id.nat_iterate (Primrec.const pco14Zero)
    (pco14Comp_primrec.comp (Primrec.const pco14Succ) Primrec.snd).to₂).of_eq fun n => by
      simp
      induction n <;> simp [*, pco14Const, Function.iterate_succ', -Function.iterate_succ]

/-- Effective specialization does not inspect or assume any oracle answers. -/
theorem pco14Curry_primrec : Primrec₂ pco14Curry :=
  pco14Comp_primrec.comp Primrec.fst
    (pco14Pair_primrec.comp (pco14Const_primrec.comp Primrec.snd) (Primrec.const pco14Id))

end Bridge
end TreeCalculus
