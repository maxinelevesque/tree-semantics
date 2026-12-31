/-
# Exact phase coefficients for the bounded controlled machine

**qtm14Omega_norm** computes the unit-modulus equation for the source's
specified omega. **qtm14Phase_dagger** exposes its actual global conjugate
phase kernel, independently of the larger labelled-dilation development.

Not proved here. These coefficient equations do not establish machine
unitarity or source-execution synchronization by themselves.
-/
import TreeCalculusMathlib.QTreeOperatorsGates

namespace TreeCalculus
namespace Gat

theorem qtm14Omega_norm : star qto14Omega * qto14Omega = 1 := by
  calc
    star qto14Omega * qto14Omega =
        ((1 - Complex.I) * (1 + Complex.I)) / (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by
      simp [qto14Omega, Complex.star_def, div_mul_div_comm, pow_two, sub_eq_add_neg]
    _ = 1 := by
      rw [qto14Sqrt_two_sq]
      apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem qtm14Phase_dagger :
    qto14Dagger qto14Phase = qto14Scale (star qto14Omega) (qto14Identity Tree) := by
  apply qto14Kernel_ext
  intro x
  rfl

end Gat
end TreeCalculus
