/-
# Controlled root blocks from finite involutions

**qtm14RootPolynomial_unitary** proves both unitary identities for aI+bE
from the two CHKS coefficient equations and a Hermitian involution E.
**qtm14RootControl_unitary** preserves unitarity after a fixed-point sign
correction. **qtm14RootControl_basis** states the exact controlled basis
action under the additional hypothesis a+b=-1; with that hypothesis the
operator is identity outside its actual two-dimensional blocks.

Not proved here. The involutions must still be instantiated by the actual
bounded machine root ports; this generic algebra alone is not a machine
or synchronized denotation theorem.
-/
import TreeCalculusMathlib.QTreeMachineMatrix
import Mathlib.Tactic.Module

namespace TreeCalculus
namespace Gat

noncomputable def qtm14RootPolynomial {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) (a b : ℂ) : Matrix X X ℂ :=
  a • 1 + b • qtm14PermMatrix e

theorem qtm14RootPolynomial_unitary {X : Type} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (he : ∀ x, e (e x) = x) (a b : ℂ)
    (hn : star a * a + star b * b = 1) (hc : star a * b + star b * a = 0) :
    (qtm14RootPolynomial e a b).conjTranspose * qtm14RootPolynomial e a b = 1 ∧
    qtm14RootPolynomial e a b * (qtm14RootPolynomial e a b).conjTranspose = 1 := by
  classical
  have hE := qtm14PermMatrix_hermitian e he
  have hEE : qtm14PermMatrix e * qtm14PermMatrix e = 1 := by
    simpa only [hE] using qtm14PermMatrix_left e
  have hn' : a * star a + b * star b = 1 := by simpa only [mul_comm] using hn
  have hc' : a * star b + b * star a = 0 := by simpa only [mul_comm, add_comm] using hc
  constructor
  · simp only [qtm14RootPolynomial, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hE, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, one_mul, mul_one, hEE]
    calc
      _ = (star a * a + star b * b) • (1 : Matrix X X ℂ) +
          (star a * b + star b * a) • qtm14PermMatrix e := by module
      _ = 1 := by rw [hn, hc, one_smul, zero_smul, add_zero]
  · simp only [qtm14RootPolynomial, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hE, add_mul, mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, one_mul, mul_one, hEE]
    calc
      _ = (a * star a + b * star b) • (1 : Matrix X X ℂ) +
          (a * star b + b * star a) • qtm14PermMatrix e := by module
      _ = 1 := by rw [hn', hc', one_smul, zero_smul, add_zero]

noncomputable def qtm14FixedSign {X : Type} [DecidableEq X] (e : X ≃ X) (x : X) : ℂ :=
  if e x = x then -1 else 1

noncomputable def qtm14RootControl {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) (a b : ℂ) : Matrix X X ℂ :=
  Matrix.diagonal (qtm14FixedSign e) * qtm14RootPolynomial e a b

theorem qtm14RootControl_unitary {X : Type} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (he : ∀ x, e (e x) = x) (a b : ℂ)
    (hn : star a * a + star b * b = 1) (hc : star a * b + star b * a = 0) :
    (qtm14RootControl e a b).conjTranspose * qtm14RootControl e a b = 1 ∧
    qtm14RootControl e a b * (qtm14RootControl e a b).conjTranspose = 1 := by
  have hd : ∀ x, star (qtm14FixedSign e x) * qtm14FixedSign e x = 1 := by
    intro x
    classical
    by_cases h : e x = x <;> simp [qtm14FixedSign, h]
  have hp := qtm14RootPolynomial_unitary e he a b hn hc
  exact qtm14Unitary_product _ _ (qtm14Diagonal_left _ hd) (qtm14Diagonal_right _ hd) hp.1 hp.2

theorem qtm14RootControl_basis {X : Type} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (he : ∀ x, e (e x) = x) (a b : ℂ) (hs : a + b = -1) (x : X) :
    (qtm14RootControl e a b).mulVec (Pi.single x 1) =
      if e x = x then Pi.single x 1 else a • Pi.single x 1 + b • Pi.single (e x) 1 := by
  classical
  rw [qtm14RootControl, ← Matrix.mulVec_mulVec]
  simp only [qtm14RootPolynomial, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, qtm14PermMatrix_basis, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.diagonal_mulVec_single]
  by_cases h : e x = x
  · simp only [h, if_pos, qtm14FixedSign, ↓reduceIte]
    rw [← add_smul, hs]
    funext y
    by_cases hy : y = x <;> simp [Pi.single_apply, hy]
  · have hh : e (e x) ≠ e x := by rw [he]; exact Ne.symm h
    simp [qtm14FixedSign, h, hh]

theorem qtm14RootControl_fixed {X : Type} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (he : ∀ x, e (e x) = x) (a b : ℂ) (hs : a + b = -1)
    (x : X) (hx : e x = x) :
    (qtm14RootControl e a b).mulVec (Pi.single x 1) = Pi.single x 1 := by
  rw [qtm14RootControl_basis e he a b hs x, if_pos hx]

theorem qtm14RootControl_active {X : Type} [Fintype X] [DecidableEq X]
    (e : X ≃ X) (he : ∀ x, e (e x) = x) (a b : ℂ) (hs : a + b = -1)
    (x : X) (hx : e x ≠ x) :
    (qtm14RootControl e a b).mulVec (Pi.single x 1) =
      a • Pi.single x 1 + b • Pi.single (e x) 1 := by
  rw [qtm14RootControl_basis e he a b hs x, if_neg hx]

end Gat
end TreeCalculus
