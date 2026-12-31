/-
# Matrices of genuine advancing permutations

**qtm14PermMatrix_left**, **qtm14PermMatrix_right** prove both unitary
identities for an arbitrary finite permutation, without an involutivity
assumption. **qtm14PermMatrix_basis** preserves its actual advancing basis
action. **qtm14Diagonal_left**, **qtm14Diagonal_right** treat unit-modulus
controlled phases.

Not proved here. Generic finite matrix identities alone do not identify
controlled machine ports or prove a synchronized denotation theorem.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup

namespace TreeCalculus
namespace Gat

noncomputable def qtm14PermMatrix {X : Type} [DecidableEq X] (e : X ≃ X) : Matrix X X ℂ :=
  fun x y => if x = e y then 1 else 0

theorem qtm14PermMatrix_left {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) :
    (qtm14PermMatrix e).conjTranspose * qtm14PermMatrix e = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  calc
    (∑ y, (qtm14PermMatrix e).conjTranspose x y * qtm14PermMatrix e y z) =
        (qtm14PermMatrix e).conjTranspose x (e x) * qtm14PermMatrix e (e x) z := by
      apply Finset.sum_eq_single (e x)
      · intro y _ hy
        simp [qtm14PermMatrix, Matrix.conjTranspose_apply, hy]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    _ = (1 : Matrix X X ℂ) x z := by
      simp [qtm14PermMatrix, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem qtm14PermMatrix_right {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) :
    qtm14PermMatrix e * (qtm14PermMatrix e).conjTranspose = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  calc
    (∑ y, qtm14PermMatrix e x y * (qtm14PermMatrix e).conjTranspose y z) =
        qtm14PermMatrix e x (e.symm x) * (qtm14PermMatrix e).conjTranspose (e.symm x) z := by
      apply Finset.sum_eq_single (e.symm x)
      · intro y _ hy
        have hx : x ≠ e y := by
          intro he
          apply hy
          simpa using (congrArg e.symm he).symm
        simp [qtm14PermMatrix, hx]
      · intro hn; exact (hn (Finset.mem_univ _)).elim
    _ = (1 : Matrix X X ℂ) x z := by
      simp [qtm14PermMatrix, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

theorem qtm14PermMatrix_basis {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X) (x : X) :
    (qtm14PermMatrix e).mulVec (Pi.single x 1) = Pi.single (e x) 1 := by
  classical
  rw [Matrix.mulVec_single_one]
  funext y
  change (if y = e x then 1 else 0) = (Pi.single (e x) 1 : X → ℂ) y
  by_cases h : y = e x <;> simp [h, Pi.single_apply]

theorem qtm14PermMatrix_hermitian {X : Type} [DecidableEq X] (e : X ≃ X) (he : ∀ x, e (e x) = x) :
    (qtm14PermMatrix e).conjTranspose = qtm14PermMatrix e := by
  classical
  ext x y
  have hxy : y = e x ↔ x = e y := by
    constructor
    · intro h; rw [h, he]
    · intro h; rw [h, he]
  simp [Matrix.conjTranspose_apply, qtm14PermMatrix, hxy]

theorem qtm14Diagonal_left {X : Type} [Fintype X] [DecidableEq X] (d : X → ℂ)
    (hd : ∀ x, star (d x) * d x = 1) :
    (Matrix.diagonal d).conjTranspose * Matrix.diagonal d = 1 := by
  classical
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun x => star (d x) * d x) = 1
  have h : (fun x => star (d x) * d x) = fun _ => (1 : ℂ) := funext hd
  rw [h]
  exact Matrix.diagonal_one

theorem qtm14Diagonal_right {X : Type} [Fintype X] [DecidableEq X] (d : X → ℂ)
    (hd : ∀ x, star (d x) * d x = 1) :
    Matrix.diagonal d * (Matrix.diagonal d).conjTranspose = 1 := by
  classical
  have hr : ∀ x, d x * star (d x) = 1 := fun x => by rw [mul_comm, hd x]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun x => d x * star (d x)) = 1
  have h : (fun x => d x * star (d x)) = fun _ => (1 : ℂ) := funext hr
  rw [h]
  exact Matrix.diagonal_one

theorem qtm14Unitary_product {X : Type} [Fintype X] [DecidableEq X] (A B : Matrix X X ℂ)
    (hAl : A.conjTranspose * A = 1) (hAr : A * A.conjTranspose = 1)
    (hBl : B.conjTranspose * B = 1) (hBr : B * B.conjTranspose = 1) :
    (A * B).conjTranspose * (A * B) = 1 ∧ (A * B) * (A * B).conjTranspose = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul]
    calc
      B.conjTranspose * A.conjTranspose * (A * B) = B.conjTranspose * (A.conjTranspose * A) * B := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hAl, mul_one, hBl]
  · rw [Matrix.conjTranspose_mul]
    calc
      (A * B) * (B.conjTranspose * A.conjTranspose) = A * (B * B.conjTranspose) * A.conjTranspose := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hBr, mul_one, hAr]

end Gat
end TreeCalculus
