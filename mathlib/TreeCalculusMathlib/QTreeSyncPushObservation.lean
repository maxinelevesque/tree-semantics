import TreeCalculusMathlib.QTreeSyncPushAmbiguity

namespace TreeCalculus.Gat
noncomputable section

/-- Apply the *same* coherent inverse after either completion and measure
the input basis vector. This operation needs access to both sectors. -/
def qspReturn (V : Matrix qspRawOut qspRawOut ℂ) (x : qspRaw) : ℝ :=
  Complex.normSq ((qspRawUnitary.conjTranspose * V) (.inl x) (.inl x))

theorem qspReturn_original (x : qspRaw) : qspReturn qspRawUnitary x = 1 := by
  simp [qspReturn, qspRawUnitary_unitary.1]

theorem qspAlternative_amplitude (x : qspRaw) :
    (qspRawUnitary.conjTranspose * qspAlternative) (.inl x) (.inl x) =
      if qspRawPort x then 0 else -1 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [(qspAlternative_rows (.inl x)).1, (qspAlternative_rows (.inl x)).2,
    Matrix.conjTranspose_apply, qspRawUnitary_column]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem (qspFailurePartner x) (Finset.mem_univ _)]
  · by_cases hp : qspRawPort x <;> simp [qspRawChannel, qspRawSuccess, hp]
    apply Complex.ext <;>
      norm_num [qto14A, qto14B, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.star_def]
  all_goals
    intro z _ hz
    simp [qspRawChannel, qspRawSuccess, hz]

theorem qspReturn_alternative (x : qspRaw) :
    qspReturn qspAlternative x = if qspRawPort x then 0 else 1 := by
  by_cases h : qspRawPort x <;> simp [qspReturn, qspAlternative_amplitude, h]

/-- Valid ports separate perfectly. The malformed column has only a global sign. -/
theorem qspReturn_observation :
    (∀ x, qspRawPort x → qspReturn qspRawUnitary x = 1 ∧ qspReturn qspAlternative x = 0) ∧
    qspReturn qspRawUnitary 0 = 1 ∧ qspReturn qspAlternative 0 = 1 := by
  refine ⟨fun x hx => ⟨qspReturn_original x, ?_⟩, qspReturn_original 0, ?_⟩
  · simp [qspReturn_alternative, hx]
  · norm_num [qspReturn_alternative, qspRawPort]

end
end TreeCalculus.Gat
