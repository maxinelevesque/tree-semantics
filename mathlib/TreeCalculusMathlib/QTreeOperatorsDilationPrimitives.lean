/-
# Concrete classical, root and global-phase isometry channels

**`qto14Definite_dilation`** retains a distinct original-input failure label
on the complement of a displayed basis domain. **`qto14Root_dilation`** and
**`qto14Root_inverse_dilation`** instantiate it for the actual forward and
inverse tree root. **`qto14Phase_biDefinite`** proves both global-phase
unitary identities on all tree states, and **`qto14Phase_dilation`** supplies
its concrete channel. **`qto14Classical_dilation`** covers every successful
or failed classical source input through the actual compiled tree kernel.

Not proved here. Root's failure labels are the nonport trees, rather than
an identity completion. Eval and loops remain outside the source grammar.
-/
import TreeCalculusMathlib.QTreeOperatorsDilationCore
import TreeCalculusMathlib.QTreeOperatorsGates

namespace TreeCalculus
namespace Gat

theorem qto14Projection_complement {α : Type} (D : α → Prop) :
    qto14Action (qto14Projection D) + qto14Action (qto14Projection (fun x => ¬ D x)) = 1 := by
  classical
  apply Finsupp.lhom_ext
  intro x z
  by_cases hx : D x <;> simp [hx]

@[simp] theorem qto14Projection_true {α : Type} :
    qto14Action (qto14Projection (fun _ : α => True)) = 1 := by
  apply Finsupp.lhom_ext
  intro x z
  simp

/-- A concrete completion; the original input itself is the failure label. -/
noncomputable def qto14Definite_dilation {U : qto14Op} {D : Tree → Prop}
    (h : qto14Definite U D) : qto14Dilation U Tree where
  failure := qto14Projection (fun x => ¬ D x)
  gram := by
    change qto14Action (qto14Dagger U) * qto14Action U +
      qto14Action (qto14Dagger (qto14Projection (fun x => ¬ D x))) *
        qto14Action (qto14Projection (fun x => ¬ D x)) = 1
    rw [h, qto14Projection_dagger,
      qto14Projection_of_subset (fun x => ¬ D x) (fun x => ¬ D x) (fun _ hx => hx)]
    exact qto14Projection_complement D

noncomputable def qto14Root_dilation : qto14Dilation qto14Root Tree :=
  qto14Definite_dilation qto14Root_biDefinite.1

noncomputable def qto14Root_inverse_dilation : qto14Dilation (qto14Dagger qto14Root) Tree :=
  qto14Definite_dilation (qto14BiDefinite_reverse qto14Root_biDefinite).1

/-- The positive-real-square-root convention has unit complex norm. -/
theorem qto14Omega_norm : star qto14Omega * qto14Omega = 1 := by
  calc
    star qto14Omega * qto14Omega =
        ((1 - Complex.I) * (1 + Complex.I)) / (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by
      simp [qto14Omega, Complex.star_def, div_mul_div_comm, pow_two, sub_eq_add_neg]
    _ = 1 := by
      rw [qto14Sqrt_two_sq]
      apply Complex.ext <;> norm_num [Complex.mul_re, Complex.mul_im]

theorem qto14Phase_dagger :
    qto14Dagger qto14Phase = qto14Scale (star qto14Omega) (qto14Identity Tree) := by
  apply qto14Kernel_ext
  intro x
  rfl

/-- **Global phase has both unitary identities on the full tree basis.** -/
theorem qto14Phase_biDefinite :
    qto14BiDefinite qto14Phase (fun _ => True) (fun _ => True) := by
  have hn : qto14Omega * star qto14Omega = 1 := by
    rw [mul_comm]
    exact qto14Omega_norm
  constructor
  · change qto14Action (qto14Dagger qto14Phase) * qto14Action qto14Phase = _
    rw [qto14Phase_dagger, qto14Phase, qto14Action_scale, qto14Action_scale,
      qto14Identity_action, qto14Projection_true]
    simp only [smul_mul_smul, smul_smul, one_mul, mul_one, starRingEnd_apply,
      qto14Omega_norm, hn, one_smul]
  · rw [qto14Phase_dagger, qto14Phase, qto14Action_scale, qto14Action_scale,
      qto14Identity_action, qto14Projection_true]
    simp only [smul_mul_smul, smul_smul, one_mul, mul_one, starRingEnd_apply,
      qto14Omega_norm, hn, one_smul]

noncomputable def qto14Phase_dilation : qto14Dilation qto14Phase Tree :=
  qto14Definite_dilation qto14Phase_biDefinite.1

noncomputable def qto14Phase_inverse_dilation : qto14Dilation (qto14Dagger qto14Phase) Tree :=
  qto14Definite_dilation (qto14BiDefinite_reverse qto14Phase_biDefinite).1

noncomputable def qto14Classical_dilation (p : qto14Prog) (hp : qto14Classical p) :
    qto14Dilation (qto14Denote p) Tree := by
  rw [qto14Classical_denote p hp]
  exact qto14Partial_dilation _

end Gat
end TreeCalculus
