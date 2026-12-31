/-
# Exact CHKS gate equations with tree-basis transport

**`qto14Omega_square`** proves omega squared is i and **`qto14Omega_eight`**
proves omega to the eighth power is one. **`qto14V_S_V`** proves the stipulated
nondegeneracy equation `V*S*V = omega² • (S*V*S)` for the specified root.
**`qto14Gate_comp`** transports matrix multiplication to the actual arbitrary-rest
tree operators; **`qto14Root_biDefinite`** gives both basis projection identities
on the exact qubit-port domain.

Not proved here. Matrix transport alone does not establish a controlled source
program implementation of every matrix or unconditional tri/rot closure.
-/
import TreeCalculusMathlib.QTreeOperatorsDenote

namespace TreeCalculus
namespace Gat

open Tree

/-- The positive square root in the actual omega coefficient is nonzero. -/
theorem qto14Sqrt_two_ne_zero : (Real.sqrt 2 : ℝ) ≠ 0 :=
  ne_of_gt (Real.sqrt_pos.mpr (by norm_num))

theorem qto14Sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  have h : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast h

/-- The exact positive-root convention gives omega squared equal to i. -/
theorem qto14Omega_square : qto14Omega ^ 2 = Complex.I := by
  have hn : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast qto14Sqrt_two_ne_zero
  unfold qto14Omega
  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
  rw [qto14Sqrt_two_sq]
  apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]

/-- **The stipulated global phase has exact period dividing eight.** -/
theorem qto14Omega_eight : qto14Omega ^ 8 = 1 := by
  calc
    qto14Omega ^ 8 = (qto14Omega ^ 2) ^ 4 := by ring
    _ = Complex.I ^ 4 := by rw [qto14Omega_square]
    _ = 1 := by norm_num

@[simp] theorem qto14Star_A : star qto14A = qto14B := by
  apply Complex.ext <;> norm_num [qto14A, qto14B, Complex.div_re, Complex.div_im, Complex.star_def]

@[simp] theorem qto14Star_B : star qto14B = qto14A := by
  rw [← qto14Star_A, star_star]

theorem qto14V_unitary_left : qto14V.conjTranspose * qto14V = 1 := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, qto14V,
      qto14A, qto14B, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.star_def]

theorem qto14V_unitary_right : qto14V * qto14V.conjTranspose = 1 := by
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, qto14V,
      qto14A, qto14B, Matrix.one_apply, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.star_def]

/-- **The CHKS nondegeneracy equation fixes the root convention.** -/
theorem qto14V_S_V : qto14V * qto14S * qto14V =
    qto14Omega ^ 2 • (qto14S * qto14V * qto14S) := by
  rw [qto14Omega_square]
  ext i j
  cases i <;> cases j <;> apply Complex.ext <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, qto14V, qto14S, qto14A, qto14B,
      Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

/-- Equality on unit basis vectors determines the actual finite-vector kernel. -/
theorem qto14Basis_ext {α β : Type} {K L : qto14Kernel α β}
    (h : ∀ x, qto14Action K (Finsupp.single x 1) = qto14Action L (Finsupp.single x 1)) : K = L := by
  apply qto14Action_injective
  apply Finsupp.lhom_ext
  intro x z
  have hz : Finsupp.single x z = z • (Finsupp.single x 1 : qto14Vec α) := by simp
  rw [hz, map_smul, map_smul, h x]

/-- **Matrix multiplication is realized by actual composition on the infinite tree basis.** -/
theorem qto14Gate_comp (M N : Matrix Bool Bool ℂ) :
    qto14Comp (qto14Gate M) (qto14Gate N) = qto14Gate (M * N) := by
  apply qto14Basis_ext
  intro x
  rw [qto14Action_comp, LinearMap.comp_apply]
  cases hx : qto14Unport x with
  | none => simp [qto14Gate_zero hx]
  | some t =>
    rcases t with ⟨i, r⟩
    have he := qto14Unport_sound hx
    subst x
    simp only [qto14Gate_basis, map_add, map_smul, Matrix.mul_apply, Fintype.sum_bool]
    module

/-- The exact basis domain of the root; all other tree states are annihilated. -/
def qto14Q (x : Tree) : Prop := ∃ i r, qto14Unport x = some (i, r)

theorem qto14Gate_one : qto14Gate (1 : Matrix Bool Bool ℂ) = qto14Projection qto14Q := by
  classical
  apply qto14Basis_ext
  intro x
  cases hx : qto14Unport x with
  | none =>
    rw [qto14Gate_zero hx, qto14Projection_basis]
    simp [qto14Q, hx]
  | some t =>
    rcases t with ⟨i, r⟩
    have hq : qto14Q x := ⟨i, r, hx⟩
    have he := qto14Unport_sound hx
    subst x
    rw [qto14Gate_basis, qto14Projection_basis, if_pos hq]
    cases i <;> simp [Matrix.one_apply]

/-- **Both root projection identities hold on its actual tree-port subspace.** -/
theorem qto14Root_biDefinite : qto14BiDefinite qto14Root qto14Q qto14Q := by
  constructor
  · change qto14Action (qto14Dagger (qto14Gate qto14V)) * qto14Action (qto14Gate qto14V) = _
    rw [qto14Gate_dagger]
    change (qto14Action (qto14Gate qto14V.conjTranspose)).comp (qto14Action (qto14Gate qto14V)) = _
    rw [← qto14Action_comp, qto14Gate_comp, qto14V_unitary_left, qto14Gate_one]
  · change qto14Action (qto14Gate qto14V) * qto14Action (qto14Dagger (qto14Gate qto14V)) = _
    rw [qto14Gate_dagger]
    change (qto14Action (qto14Gate qto14V)).comp (qto14Action (qto14Gate qto14V.conjTranspose)) = _
    rw [← qto14Action_comp, qto14Gate_comp, qto14V_unitary_right, qto14Gate_one]

/-- The Euler relation is also an equality of actual tree kernels. -/
theorem qto14Tree_V_S_V :
    qto14Comp qto14Root (qto14Comp (qto14Gate qto14S) qto14Root) =
      qto14Scale (qto14Omega ^ 2)
        (qto14Comp (qto14Gate qto14S) (qto14Comp qto14Root (qto14Gate qto14S))) := by
  apply qto14Basis_ext
  intro x
  rw [qto14Root]
  simp only [qto14Gate_comp]
  rw [← mul_assoc, qto14V_S_V, mul_assoc]
  cases hx : qto14Unport x with
  | none =>
    rw [qto14Action_scale]
    simp only [LinearMap.smul_apply, qto14Gate_zero hx, smul_zero]
  | some t =>
    rcases t with ⟨i, r⟩
    have he := qto14Unport_sound hx
    subst x
    rw [qto14Action_scale]
    simp only [LinearMap.smul_apply, qto14Gate_basis]
    simp [smul_add, smul_smul]

end Gat
end TreeCalculus
