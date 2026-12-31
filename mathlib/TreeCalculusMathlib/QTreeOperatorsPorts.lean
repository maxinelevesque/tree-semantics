/-
# Quantum gates on the original equal-size tree ports

**`qto14Gate_basis`** transports any two-dimensional complex matrix to the
actual tree basis `(b_i,r)`, for arbitrary rest tree `r`, with finite rows
and columns. **`qto14Root_square_basis`** proves two applications of the
specified root gate swap those tree ports. **`qto14Gate_dagger`** transports
conjugate transpose to the paired tree-kernel dagger.

Not proved here. This module supplies actual tree operators, not the whole
loop-free syntax, classical-run bridge, bi-definite closure or labelled dilation.
The port and gate convention is the one recorded in the quantum theory notes
from Carette–Heunen–Kaarsgaard–Sabry; no novelty claim is intended.
-/
import TreeCalculusMathlib.QTreeOperatorsKernel
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

namespace TreeCalculus
namespace Gat

open Tree

/-- The original FLL/SSL qubit ports, both of size three. -/
def qto14Bit : Bool → Tree
  | false => .fork .leaf .leaf
  | true => .stem (.stem .leaf)

def qto14Port (i : Bool) (r : Tree) : Tree := .fork (qto14Bit i) r

def qto14Unport : Tree → Option (Bool × Tree)
  | .fork b r => if b = qto14Bit false then some (false, r)
      else if b = qto14Bit true then some (true, r) else none
  | _ => none

@[simp] theorem qto14Unport_port (i : Bool) (r : Tree) :
    qto14Unport (qto14Port i r) = some (i, r) := by cases i <;> simp [qto14Port, qto14Unport, qto14Bit]

theorem qto14Unport_sound {x : Tree} {i : Bool} {r : Tree}
    (h : qto14Unport x = some (i, r)) : x = qto14Port i r := by
  cases x with
  | leaf => cases h
  | stem t => cases h
  | fork b s =>
    simp only [qto14Unport] at h
    split_ifs at h with h0 h1
    · cases h; subst h0; rfl
    · cases h; subst h1; rfl

@[simp] theorem qto14Port_inj {i j : Bool} {r s : Tree} :
    qto14Port i r = qto14Port j s ↔ i = j ∧ r = s := by
  constructor
  · intro h
    have hh := congrArg qto14Unport h
    simpa using hh
  · rintro ⟨rfl, rfl⟩; rfl

def qto14PortPartial : qto14Partial (Bool × Tree) Tree where
  forward := fun x => some (qto14Port x.1 x.2)
  backward := qto14Unport
  inverse := by
    intro ⟨i, r⟩ y
    constructor
    · intro h; cases h; exact qto14Unport_port i r
    · intro h; exact congrArg some (qto14Unport_sound h).symm

noncomputable def qto14PortKernel : qto14Kernel (Bool × Tree) Tree :=
  qto14PartialKernel qto14PortPartial

@[simp] theorem qto14PortKernel_column (i : Bool) (r : Tree) :
    qto14PortKernel.column (i, r) = Finsupp.single (qto14Port i r) 1 := rfl

@[simp] theorem qto14PortKernel_row (i : Bool) (r : Tree) :
    qto14PortKernel.row (qto14Port i r) = Finsupp.single (i, r) 1 := by
  simp [qto14PortKernel, qto14PartialKernel, qto14PartialColumn, qto14PortPartial]

/-- Direct sum of one matrix for each arbitrary rest tree. -/
noncomputable def qto14Fiber (M : Matrix Bool Bool ℂ) : qto14Kernel (Bool × Tree) (Bool × Tree) where
  column := fun ⟨i, r⟩ => Finsupp.single (false, r) (M false i) + Finsupp.single (true, r) (M true i)
  row := fun ⟨j, r⟩ => Finsupp.single (false, r) (star (M j false)) +
    Finsupp.single (true, r) (star (M j true))
  hermitian := by
    rintro ⟨i, r⟩ ⟨j, s⟩
    cases i <;> cases j <;> by_cases h : r = s <;>
      simp [Finsupp.single_apply, h, eq_comm]

/-- The matrix acts on valid tree ports and is zero on all other trees. -/
noncomputable def qto14Gate (M : Matrix Bool Bool ℂ) : qto14Op :=
  qto14Comp qto14PortKernel (qto14Comp (qto14Fiber M) (qto14Dagger qto14PortKernel))

/-- **A genuine tree-basis bridge, uniform in the rest tree.** -/
theorem qto14Gate_basis (M : Matrix Bool Bool ℂ) (i : Bool) (r : Tree) :
    qto14Action (qto14Gate M) (Finsupp.single (qto14Port i r) 1) =
      M false i • Finsupp.single (qto14Port false r) 1 +
      M true i • Finsupp.single (qto14Port true r) 1 := by
  simp [qto14Gate, qto14Action_comp, LinearMap.comp_apply, qto14Dagger,
    qto14PortKernel_row, qto14Fiber, map_add, map_smul]

theorem qto14Gate_zero {x : Tree} (hx : qto14Unport x = none) (M : Matrix Bool Bool ℂ) :
    qto14Action (qto14Gate M) (Finsupp.single x 1) = 0 := by
  simp [qto14Gate, qto14Action_comp, LinearMap.comp_apply, qto14Dagger,
    qto14PortKernel, qto14PartialKernel, qto14PartialColumn, qto14PortPartial, hx]

theorem qto14Dagger_comp {α β γ : Type} (K : qto14Kernel β γ) (L : qto14Kernel α β) :
    qto14Dagger (qto14Comp K L) = qto14Comp (qto14Dagger L) (qto14Dagger K) := by
  apply qto14Kernel_ext
  intro x
  rfl

theorem qto14Comp_assoc {α β γ δ : Type} (K : qto14Kernel γ δ)
    (L : qto14Kernel β γ) (N : qto14Kernel α β) :
    qto14Comp (qto14Comp K L) N = qto14Comp K (qto14Comp L N) := by
  apply qto14Action_injective
  simp only [qto14Action_comp]
  rfl

theorem qto14Fiber_dagger (M : Matrix Bool Bool ℂ) :
    qto14Dagger (qto14Fiber M) = qto14Fiber M.conjTranspose := by
  apply qto14Kernel_ext
  rintro ⟨i, r⟩
  rfl

/-- **Matrix conjugate transpose is the actual tree-kernel dagger.** -/
theorem qto14Gate_dagger (M : Matrix Bool Bool ℂ) :
    qto14Dagger (qto14Gate M) = qto14Gate M.conjTranspose := by
  simp only [qto14Gate, qto14Dagger_comp, qto14Dagger_involutive,
    qto14Fiber_dagger, qto14Comp_assoc]

noncomputable def qto14A : ℂ := (-1 + Complex.I) / 2

noncomputable def qto14B : ℂ := (-1 - Complex.I) / 2

/-- The CHKS root convention, not the other common square root of X. -/
noncomputable def qto14V : Matrix Bool Bool ℂ := fun j i => if j = i then qto14A else qto14B

def qto14X : Matrix Bool Bool ℂ := fun j i => if j = !i then 1 else 0

def qto14S : Matrix Bool Bool ℂ := fun j i => if j = i then if i then Complex.I else 1 else 0

noncomputable def qto14Root : qto14Op := qto14Gate qto14V

noncomputable def qto14Flip : qto14Op := qto14Gate qto14X

@[simp] theorem qto14A_sq_add_B_sq : qto14A * qto14A + qto14B * qto14B = 0 := by
  apply Complex.ext <;> norm_num [qto14A, qto14B, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

@[simp] theorem qto14A_mul_B_add : qto14A * qto14B + qto14B * qto14A = 1 := by
  apply Complex.ext <;> norm_num [qto14A, qto14B, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- The requested root squared equals X with the stated matrix convention. -/
theorem qto14V_square : qto14V * qto14V = qto14X := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_bool, qto14V, qto14X, add_comm]

/-- **The square-root equation holds on actual tree vectors with arbitrary rest.** -/
theorem qto14Root_square_basis (i : Bool) (r : Tree) :
    qto14Action qto14Root (qto14Action qto14Root (Finsupp.single (qto14Port i r) 1)) =
      Finsupp.single (qto14Port (!i) r) 1 := by
  let e0 : qto14Vec Tree := Finsupp.single (qto14Port false r) 1
  let e1 : qto14Vec Tree := Finsupp.single (qto14Port true r) 1
  cases i <;>
    simp only [qto14Root, qto14Gate_basis, qto14V, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_false, Bool.not_true,
      ↓reduceIte, map_add, map_smul]
  · change qto14A • (qto14A • e0 + qto14B • e1) +
      qto14B • (qto14B • e0 + qto14A • e1) = e1
    calc
      _ = (qto14A * qto14A + qto14B * qto14B) • e0 +
          (qto14A * qto14B + qto14B * qto14A) • e1 := by
        simp only [smul_add, smul_smul, add_smul]
        abel
      _ = _ := by simp
  · change qto14B • (qto14A • e0 + qto14B • e1) +
      qto14A • (qto14B • e0 + qto14A • e1) = e0
    calc
      _ = (qto14A * qto14B + qto14B * qto14A) • e0 +
          (qto14A * qto14A + qto14B * qto14B) • e1 := by
        simp only [smul_add, smul_smul, add_smul]
        abel
      _ = _ := by simp

end Gat
end TreeCalculus
