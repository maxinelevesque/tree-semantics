/-
# A finite unequal-arm execution with interference and reverse controls

The source applies V, then a conditional with arm lengths 0 and 2, then
V-dagger. The nonempty arm contains a minus sign followed by an explicit
identity. Thus its delay is zero while the empty arm takes two reversible
delay steps. At time 4 in a 5-position clock the amplitudes are (i*b,-i*a).
The cancellation of both diagonal amplitudes is exact interference in the
same output basis. Clock cleanup and reversal are actual unitary matrices.

Not proved here. The time and register bounds refer to this compiled clock
architecture, not round-14 interpreter ticks or hardware gate-synthesis
costs. General tree programs and coherently varying remainder registers
remain outside the stated one-qubit phase-arm fragment.
-/
import TreeCalculusMathlib.QTreeSync15Tree

namespace TreeCalculus
namespace Gat

noncomputable section

def qtc15Qubit (a b : ℂ) : Bool → ℂ := fun i => if i then b else a

theorem qtc15Example_matrix : qtc15Denote qtc15Example =
    (fun j i => if j = i then 0 else if j then -Complex.I else Complex.I) := by
  ext j i
  cases j <;> cases i <;> apply Complex.ext <;>
    norm_num [qtc15Example, qtc15Denote, qtc15BranchMatrix, qtc15Word, qtc15Sign,
      Matrix.diagonal, Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply,
      qto14V, qto14A, qto14B, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.star_def]

theorem qtc15Example_action (a b : ℂ) :
    (qtc15Denote qtc15Example).mulVec (qtc15Qubit a b) =
      qtc15Qubit (Complex.I * b) (-Complex.I * a) := by
  rw [qtc15Example_matrix]
  funext i
  cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_bool, qtc15Qubit]

/-- An actual fourth power; the strict horizon is 4 < 5. -/
theorem qtc15Example_power (a b : ℂ) :
    ((qtc15Step (qtc15Compile qtc15Example) 4) ^ 4).mulVec
        (qtc15Embed 4 ⟨0, by decide⟩ (qtc15Qubit a b)) =
      qtc15Embed 4 ⟨4, by decide⟩ (qtc15Qubit (Complex.I * b) (-Complex.I * a)) := by
  have h := qtc15Source_power qtc15Example (qtc15Qubit a b)
  rw [qtc15Example_action] at h
  exact h

theorem qtc15Example_clean (a b : ℂ) :
    (qtc15CleanMatrix qtc15Example).mulVec
        (qtc15Embed 4 ⟨0, by decide⟩ (qtc15Qubit a b)) =
      qtc15Embed 4 ⟨0, by decide⟩ (qtc15Qubit (Complex.I * b) (-Complex.I * a)) := by
  have h := qtc15Clean_power qtc15Example (qtc15Qubit a b)
  rw [qtc15Example_action] at h
  exact h

theorem qtc15Example_reverse (a b : ℂ) :
    (qtc15CleanMatrix qtc15Example).conjTranspose.mulVec
        (qtc15Embed 4 ⟨0, by decide⟩ (qtc15Qubit (Complex.I * b) (-Complex.I * a))) =
      qtc15Embed 4 ⟨0, by decide⟩ (qtc15Qubit a b) := by
  have h := qtc15Clean_reverse qtc15Example (qtc15Qubit a b)
  rw [qtc15Example_action] at h
  exact h

theorem qtc15Example_resources :
    qtc15Time qtc15Example = 4 ∧
      qtc15Dimension qtc15Example = 10 ∧
      (∀ s : qtc15Register qtc15Example, (qtc15RegisterCode qtc15Example s).size ≤ 8) ∧
      4 < 5 := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  exact qtc15Register_bound qtc15Example

theorem qtc15Skip_zero (v : Bool → ℂ) :
    (qtc15CleanMatrix .skip).mulVec (qtc15Embed 0 ⟨0, by decide⟩ v) =
      qtc15Embed 0 ⟨0, by decide⟩ v := by
  simpa only [qtc15Time, qtc15Denote, Matrix.one_mulVec] using qtc15Clean_power .skip v

theorem qtc15Example_tree (r : Tree) (a b : ℂ) :
    qto14Action (qto14Denote (qtc15TreeSource qtc15Example))
        (qtc15PortVector r (qtc15Qubit a b)) =
      qtc15PortVector r (qtc15Qubit (Complex.I * b) (-Complex.I * a)) := by
  rw [qtc15TreeSource_vector, qtc15Example_action]

end
end Gat
end TreeCalculus
