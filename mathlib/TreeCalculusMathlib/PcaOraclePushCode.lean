/-
# The syntax of the accepted oracle compiler, with explicit size measures

`popEncode_decode` and `popDecode_encode` identify this finite syntax with
ALL raw indices of the accepted pco14 numbering. `popSubst_encode` identifies
its structural compiler with the actual pco15Subst, including recursive and
minimizing programs. No semantic witness is selected by any definition here.

Not proved here. AST nodes and constructor operations are not bit operations,
raw index magnitude is not bit length, and primitive recursion is not a
polynomial bound. The producer model below counts traversed/copied nodes.
-/
import TreeCalculusMathlib.PcaOracle15Substitution
import Mathlib.Tactic.Ring

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

inductive popCode where
  | zero | succ | left | right | oracle
  | pair (f g : popCode)
  | comp (f g : popCode)
  | prec (f g : popCode)
  | rfind (f : popCode)
  deriving DecidableEq, Repr

def popEncode : popCode → Nat
  | .zero => pco14Zero
  | .succ => pco14Succ
  | .left => pco14Left
  | .right => pco14Right
  | .oracle => pco14Oracle
  | .pair f g => pco14Pair (popEncode f) (popEncode g)
  | .comp f g => pco14Comp (popEncode f) (popEncode g)
  | .prec f g => pco14Prec (popEncode f) (popEncode g)
  | .rfind f => pco14Rfind (popEncode f)

def popDecode (e : Nat) : popCode :=
  match h : pco14Head e with
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => .oracle
  | .pair f g => .pair (popDecode f) (popDecode g)
  | .comp f g => .comp (popDecode f) (popDecode g)
  | .prec f g => .prec (popDecode f) (popDecode g)
  | .rfind f => .rfind (popDecode f)
termination_by e
decreasing_by
  all_goals
    have hs := pco14Head_smaller e
    simp only [h] at hs
    omega

@[simp] theorem popDecode_encode (c : popCode) : popDecode (popEncode c) = c := by
  induction c with
  | zero => rw [popEncode, popDecode, pco14Head_zero]
  | succ => rw [popEncode, popDecode, pco14Head_succ]
  | left => rw [popEncode, popDecode, pco14Head_left]
  | right => rw [popEncode, popDecode, pco14Head_right]
  | oracle => rw [popEncode, popDecode, pco14Head_oracle]
  | pair f g ihf ihg =>
    rw [popEncode, popDecode, pco14Head_pair]
    change popCode.pair (popDecode (popEncode f)) (popDecode (popEncode g)) = .pair f g
    rw [ihf, ihg]
  | comp f g ihf ihg =>
    rw [popEncode, popDecode, pco14Head_comp]
    change popCode.comp (popDecode (popEncode f)) (popDecode (popEncode g)) = .comp f g
    rw [ihf, ihg]
  | prec f g ihf ihg =>
    rw [popEncode, popDecode, pco14Head_prec]
    change popCode.prec (popDecode (popEncode f)) (popDecode (popEncode g)) = .prec f g
    rw [ihf, ihg]
  | rfind f ih =>
    rw [popEncode, popDecode, pco14Head_rfind]
    change popCode.rfind (popDecode (popEncode f)) = .rfind f
    rw [ih]

@[simp] theorem popEncode_decode (e : Nat) : popEncode (popDecode e) = e := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    have hs := pco14Head_smaller e
    rw [popDecode]
    cases hi : pco14Head e <;>
      have hc := pco14Code_of_head hi <;>
      simp only [hi] at hs <;>
      simp only [pco14Recode] at hc
    all_goals simp only [popEncode]
    case zero => exact hc.symm
    case succ => exact hc.symm
    case left => exact hc.symm
    case right => exact hc.symm
    case oracle => exact hc.symm
    case pair f g => rw [ih f hs.1, ih g hs.2]; exact hc.symm
    case comp f g => rw [ih f hs.1, ih g hs.2]; exact hc.symm
    case prec f g => rw [ih f hs.1, ih g hs.2]; exact hc.symm
    case rfind f => rw [ih f hs]; exact hc.symm

theorem popEncode_injective : Function.Injective popEncode := by
  intro c d h
  simpa using congrArg popDecode h

def popSubst (q : popCode) : popCode → popCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => q
  | .pair f g => .pair (popSubst q f) (popSubst q g)
  | .comp f g => .comp (popSubst q f) (popSubst q g)
  | .prec f g => .prec (popSubst q f) (popSubst q g)
  | .rfind f => .rfind (popSubst q f)

@[simp] theorem popSubst_encode (q e : popCode) :
    popEncode (popSubst q e) = pco15Subst (popEncode q) (popEncode e) := by
  induction e <;> simp [popSubst, popEncode, *]

@[simp] theorem popDecode_subst (q e : Nat) :
    popDecode (pco15Subst q e) = popSubst (popDecode q) (popDecode e) := by
  apply popEncode_injective
  simp

@[simp] theorem popSubst_identity (e : popCode) : popSubst .oracle e = e := by
  apply popEncode_injective
  simp [popEncode, pco15Subst_identity]

theorem popSubst_composition (r q e : popCode) :
    popSubst r (popSubst q e) = popSubst (popSubst r q) e := by
  apply popEncode_injective
  simp only [popSubst_encode, pco15Subst_composition]

def popSize : popCode → Nat
  | .zero | .succ | .left | .right | .oracle => 1
  | .pair f g | .comp f g | .prec f g => 1 + popSize f + popSize g
  | .rfind f => 1 + popSize f

def popLeaves : popCode → Nat
  | .oracle => 1
  | .pair f g | .comp f g | .prec f g => popLeaves f + popLeaves g
  | .rfind f => popLeaves f
  | _ => 0

/-- Non-oracle syntax nodes, not execution work. -/
def popSolid : popCode → Nat
  | .oracle => 0
  | .pair f g | .comp f g | .prec f g => 1 + popSolid f + popSolid g
  | .rfind f => 1 + popSolid f
  | _ => 1

theorem popSize_positive (e : popCode) : 0 < popSize e := by
  cases e <;> simp [popSize] <;> omega

theorem popSize_split (e : popCode) : popSize e = popSolid e + popLeaves e := by
  induction e <;> simp [popSize, popSolid, popLeaves, *] <;> omega

theorem popSubst_leaves (q e : popCode) :
    popLeaves (popSubst q e) = popLeaves e * popLeaves q := by
  induction e <;> simp [popSubst, popLeaves, *, Nat.add_mul]

theorem popSubst_solid (q e : popCode) :
    popSolid (popSubst q e) = popSolid e + popLeaves e * popSolid q := by
  induction e <;> simp [popSubst, popSolid, popLeaves, *] <;> ring

/-- Exact expanded output size of the SAME pco15 compiler, via popSubst_encode. -/
theorem popSubst_size (q e : popCode) :
    popSize (popSubst q e) = popSolid e + popLeaves e * popSize q := by
  rw [popSize_split, popSubst_solid, popSubst_leaves, popSize_split q]
  ring

theorem popSubst_size_le (q e : popCode) :
    popSize (popSubst q e) ≤ popSize e * popSize q := by
  rw [popSubst_size, popSize_split e, Nat.add_mul]
  have hp := popSize_positive q
  have h := Nat.mul_le_mul_left (popSolid e) (show 1 ≤ popSize q by omega)
  omega

/-- Actual structural producer with one visit per source node and explicit
copying of all supplied implementation nodes at each oracle occurrence. -/
def popClone : popCode → popCode × Nat
  | .zero => (.zero, 1)
  | .succ => (.succ, 1)
  | .left => (.left, 1)
  | .right => (.right, 1)
  | .oracle => (.oracle, 1)
  | .pair f g =>
      let x := popClone f; let y := popClone g
      (.pair x.1 y.1, 1 + x.2 + y.2)
  | .comp f g =>
      let x := popClone f; let y := popClone g
      (.comp x.1 y.1, 1 + x.2 + y.2)
  | .prec f g =>
      let x := popClone f; let y := popClone g
      (.prec x.1 y.1, 1 + x.2 + y.2)
  | .rfind f => let x := popClone f; (.rfind x.1, 1 + x.2)

theorem popClone_spec (q : popCode) :
    (popClone q).1 = q ∧ (popClone q).2 = popSize q := by
  induction q <;> simp_all [popClone, popSize]

/-- The oracle case traverses popClone; its copy charge is computed by that
traversal, rather than inserted as an assumed bound. No heap claim is made. -/
def popBuild (q : popCode) : popCode → popCode × Nat
  | .zero => (.zero, 1)
  | .succ => (.succ, 1)
  | .left => (.left, 1)
  | .right => (.right, 1)
  | .oracle => let x := popClone q; (x.1, 1 + x.2)
  | .pair f g =>
      let x := popBuild q f; let y := popBuild q g
      (.pair x.1 y.1, 1 + x.2 + y.2)
  | .comp f g =>
      let x := popBuild q f; let y := popBuild q g
      (.comp x.1 y.1, 1 + x.2 + y.2)
  | .prec f g =>
      let x := popBuild q f; let y := popBuild q g
      (.prec x.1 y.1, 1 + x.2 + y.2)
  | .rfind f => let x := popBuild q f; (.rfind x.1, 1 + x.2)

theorem popBuild_code (q e : popCode) : (popBuild q e).1 = popSubst q e := by
  induction e <;> simp [popBuild, popSubst, (popClone_spec q).1, *]

theorem popBuild_work (q e : popCode) :
    (popBuild q e).2 = popSize e + popLeaves e * popSize q := by
  induction e <;> simp [popBuild, popSize, popLeaves, (popClone_spec q).2, *] <;> ring

/-- Repeated expansion of a two-query oracle instruction duplicates its input. -/
def popDouble : popCode := .pair .oracle .oracle

def popTower : Nat → popCode
  | 0 => .oracle
  | k + 1 => popSubst popDouble (popTower k)

theorem popTower_pair (k : Nat) :
    popTower (k + 1) = .pair (popTower k) (popTower k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change popSubst popDouble (popTower (k + 1)) =
      .pair (popSubst popDouble (popTower k)) (popSubst popDouble (popTower k))
    rw [ih]
    rfl

theorem popTower_leaves (k : Nat) : popLeaves (popTower k) = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [popTower, popSubst_leaves, popDouble, popLeaves, ih, pow_succ]

/-- No constant query-overhead factor survives arbitrary stages of this
concrete compiler: the exact recurrence, rather than a polynomial claim. -/
theorem popTower_size (k : Nat) : popSize (popTower k) + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs := popSize_split (popTower k)
    rw [popTower, popSubst_size]
    simp only [popDouble, popSize, popTower_leaves] at *
    simp only [pow_succ] at ih ⊢
    omega

end TreeCalculus.Bridge
