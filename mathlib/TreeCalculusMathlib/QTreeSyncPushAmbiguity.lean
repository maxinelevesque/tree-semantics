import TreeCalculusMathlib.QTreeSyncPushTwoUnitary

namespace TreeCalculus.Gat
noncomputable section

/-- Preserve even the named failure sites and all entry probabilities.
A sign on the entire failure summand is still free. -/
def qspSign : Matrix qspRawOut qspRawOut ℂ :=
  qspSumMatrix 1 (-1)

def qspAlternative := qspSign * qspRawUnitary

theorem qspAlternative_unitary :
    qspAlternative.conjTranspose * qspAlternative = 1 ∧
    qspAlternative * qspAlternative.conjTranspose = 1 := by
  have h : qspSign.conjTranspose * qspSign = 1 ∧ qspSign * qspSign.conjTranspose = 1 :=
    qspSumMatrix_unitary _ _ (by simp) (by simp)
  unfold qspAlternative
  rw [Matrix.conjTranspose_mul]
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc qspSign.conjTranspose,
      h.1, Matrix.one_mul, qspRawUnitary_unitary.1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc qspRawUnitary,
      qspRawUnitary_unitary.2, Matrix.one_mul, h.2]

theorem qspAlternative_rows (x : qspRawOut) :
    (∀ y, qspAlternative (.inl y) x = qspRawUnitary (.inl y) x) ∧
    (∀ f, qspAlternative (.inr f) x = -qspRawUnitary (.inr f) x) := by
  constructor <;> intro z <;>
    simp [qspAlternative, Matrix.mul_apply, Fintype.sum_sum_type,
      qspSign, qspSumMatrix, Matrix.one_apply, ite_mul]

theorem qspAlternative_intensity (x y : qspRawOut) :
    star (qspAlternative y x) * qspAlternative y x =
      star (qspRawUnitary y x) * qspRawUnitary y x := by
  cases y with
  | inl z => rw [(qspAlternative_rows x).1]
  | inr f => rw [(qspAlternative_rows x).2, star_neg, neg_mul_neg]

theorem qspAlternative_tree (x : qspRaw) :
    qto14Action (qto14Denote qto14TriRootProg) (Finsupp.single (qspRawCode x) 1) =
      ∑ y : qspRaw, qspAlternative (.inl y) (.inl x) • Finsupp.single (qspRawCode y) 1 := by
  simp only [qspRawSuccess_tree, (qspAlternative_rows (.inl x)).1,
    qspRawUnitary_column, qspRawChannel_success]

theorem qspAlternative_distinct :
    qspAlternative (.inr (0, 0)) (.inl 0) ≠ qspRawUnitary (.inr (0, 0)) (.inl 0) := by
  rw [(qspAlternative_rows _).2, qspRawUnitary_column]
  norm_num [qspRawChannel, qspFailurePartner, qspRawPort]

end
end TreeCalculus.Gat
