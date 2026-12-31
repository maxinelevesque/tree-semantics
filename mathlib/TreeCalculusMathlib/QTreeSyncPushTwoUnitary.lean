/-
Two applications with disjoint failure registers. At stage s, the other
register is an identity summand. This realizes the stipulated finite table
on a clean input and retains both histories for the adjoint.
-/
import TreeCalculusMathlib.QTreeSyncPushFailureUnitary

namespace TreeCalculus.Gat
noncomputable section

abbrev qspStageLayout := qspRawOut ⊕ qspFailure

def qspStageSplit (s : Bool) : qspTwoOut ≃ qspStageLayout where
  toFun
    | .inl x => .inl (.inl x)
    | .inr ((t, i), x) => if t = s then .inl (.inr (i, x)) else .inr (i, x)
  invFun
    | .inl (.inl x) => .inl x
    | .inl (.inr (i, x)) => .inr ((s, i), x)
    | .inr (i, x) => .inr ((!s, i), x)
  left_inv := by
    rintro (x | ⟨⟨t, i⟩, x⟩)
    · rfl
    · cases t <;> cases s <;> rfl
  right_inv := by
    rintro ((x | ⟨i, x⟩) | ⟨i, x⟩) <;> cases s <;> rfl

def qspStageCore : Matrix qspStageLayout qspStageLayout ℂ :=
  qspSumMatrix qspRawUnitary 1

def qspStage (s : Bool) : Matrix qspTwoOut qspTwoOut ℂ :=
  fun y x => qspStageCore (qspStageSplit s y) (qspStageSplit s x)

theorem qspStage_unitary (s : Bool) :
    (qspStage s).conjTranspose * qspStage s = 1 ∧
    qspStage s * (qspStage s).conjTranspose = 1 := by
  have hu : qspStageCore.conjTranspose * qspStageCore = 1 ∧
      qspStageCore * qspStageCore.conjTranspose = 1 :=
    qspSumMatrix_unitary _ _ qspRawUnitary_unitary (by simp)
  have changeSum (f : qspStageLayout → ℂ) :
      (∑ z, f (qspStageSplit s z)) = ∑ z, f z := Equiv.sum_comp (qspStageSplit s) f
  constructor
  · ext x y
    change (∑ z, star (qspStageCore (qspStageSplit s z) (qspStageSplit s x)) *
      qspStageCore (qspStageSplit s z) (qspStageSplit s y)) = _
    rw [changeSum (fun z =>
      star (qspStageCore z (qspStageSplit s x)) * qspStageCore z (qspStageSplit s y))]
    have h := congrArg (fun M : Matrix qspStageLayout qspStageLayout ℂ =>
      M (qspStageSplit s x) (qspStageSplit s y)) hu.1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · ext x y
    change (∑ z, qspStageCore (qspStageSplit s x) (qspStageSplit s z) *
      star (qspStageCore (qspStageSplit s y) (qspStageSplit s z))) = _
    rw [changeSum (fun z =>
      qspStageCore (qspStageSplit s x) z * star (qspStageCore (qspStageSplit s y) z))]
    have h := congrArg (fun M : Matrix qspStageLayout qspStageLayout ℂ =>
      M (qspStageSplit s x) (qspStageSplit s y)) hu.2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

def qspTwoUnitary := qspStage true * qspStage false

theorem qspTwoUnitary_unitary :
    qspTwoUnitary.conjTranspose * qspTwoUnitary = 1 ∧
    qspTwoUnitary * qspTwoUnitary.conjTranspose = 1 := by
  unfold qspTwoUnitary
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qspStage true).conjTranspose,
      (qspStage_unitary true).1, Matrix.one_mul, (qspStage_unitary false).1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qspStage false),
      (qspStage_unitary false).2, Matrix.one_mul, (qspStage_unitary true).2]

set_option maxHeartbeats 1600000 in
theorem qspTwoUnitary_column (y : qspTwoOut) (x : qspRaw) :
    qspTwoUnitary y (.inl x) = qspTwoChannel y x := by
  rw [qspTwoUnitary, Matrix.mul_apply, ← Equiv.sum_comp (qspStageSplit false).symm
    (fun z => qspStage true y z * qspStage false z (.inl x))]
  simp only [Fintype.sum_sum_type, qspStage, Equiv.apply_symm_apply]
  rcases y with z | ⟨⟨t, i⟩, z⟩
  · by_cases hp : qspRawPort x <;>
      simp [qspStageSplit, qspStageCore, qspSumMatrix, qspRawUnitary_column,
        qspRawChannel, qspRawSuccess, qspTwoChannel, hp, mul_ite, ite_mul]
  · cases t <;> by_cases hp : qspRawPort x <;>
      simp [qspStageSplit, qspStageCore, qspSumMatrix, qspRawUnitary_column,
        qspRawChannel, qspRawSuccess, qspTwoChannel, Matrix.one_apply, hp,
        mul_ite, mul_comm, eq_comm]
    rw [Finset.sum_eq_single x]
    · simp [hp]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

def qspTwoInput (v : qspRaw → ℂ) : qspTwoOut → ℂ := Sum.elim v (fun _ => 0)

theorem qspTwoUnitary_entry (v : qspRaw → ℂ) :
    qspTwoUnitary.mulVec (qspTwoInput v) = qspTwoChannel.mulVec v := by
  funext y
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, qspTwoInput, qspTwoUnitary_column]

theorem qspTwoUnitary_reverse (v : qspRaw → ℂ) :
    qspTwoUnitary.conjTranspose.mulVec (qspTwoChannel.mulVec v) = qspTwoInput v := by
  rw [← qspTwoUnitary_entry, Matrix.mulVec_mulVec, qspTwoUnitary_unitary.1, Matrix.one_mulVec]

end
end TreeCalculus.Gat
