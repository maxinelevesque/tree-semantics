/-
# Constructive reversible completion of the finite failure channel

Every input is paired with its own distinct labelled failure sector.
Malformed inputs swap with that sector; valid qubit inputs use the actual
two-dimensional CHKS root block. All unused sectors are fixed. This gives
a square unitary implementing the channel from a clean success sector and
an actual adjoint inverse, rather than many-to-one deletion of histories.

Not proved here. This is an explicit 56-dimensional finite-register unitary,
not primitive binary-qubit synthesis, qtm14 refinement or an unbounded model.
The finite classifier/lookup is explicit; no constant hardware lookup cost
is asserted. The success projection still has the original norm loss.
-/
import TreeCalculusMathlib.QTreeSyncPushFailure

namespace TreeCalculus
namespace Gat

noncomputable section

def qspFailureUnpartner (f : qspFailure) : Option qspRaw :=
  if f = qspFailurePartner 0 then some 0
  else if f = qspFailurePartner 1 then some 1
  else if f = qspFailurePartner 2 then some 2
  else if f = qspFailurePartner 3 then some 3
  else if f = qspFailurePartner 4 then some 4
  else if f = qspFailurePartner 5 then some 5
  else if f = qspFailurePartner 6 then some 6 else none

theorem qspFailureUnpartner_partner (x : qspRaw) :
    qspFailureUnpartner (qspFailurePartner x) = some x := by fin_cases x <;> decide

theorem qspFailureUnpartner_sound : ∀ (f : qspFailure) (x : qspRaw),
    qspFailureUnpartner f = some x → qspFailurePartner x = f := by decide

abbrev qspUnused := {f : qspFailure // qspFailureUnpartner f = none}
abbrev qspRawLayout := (qspRaw × Bool) ⊕ qspUnused

/-- Computed finite lookup with a displayed inverse, including unused sectors. -/
def qspRawSplit : qspRawOut ≃ qspRawLayout where
  toFun := fun y => match y with
    | .inl x => .inl (x, false)
    | .inr f => match h : qspFailureUnpartner f with
      | some x => .inl (x, true)
      | none => .inr ⟨f, h⟩
  invFun := fun y => match y with
    | .inl (x, false) => .inl x
    | .inl (x, true) => .inr (qspFailurePartner x)
    | .inr f => .inr f.val
  left_inv := by
    intro y
    cases y with
    | inl x => rfl
    | inr f => revert f; decide
  right_inv := by
    intro y
    cases y with
    | inl p => revert p; decide
    | inr f => revert f; decide


def qspSumMatrix {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    Matrix (X ⊕ Y) (X ⊕ Y) ℂ
  | .inl x, .inl y => A x y
  | .inr x, .inr y => B x y
  | _, _ => 0

theorem qspSumMatrix_one {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    qspSumMatrix (1 : Matrix X X ℂ) (1 : Matrix Y Y ℂ) = 1 := by
  ext x y
  cases x <;> cases y <;> simp [qspSumMatrix, Matrix.one_apply]

theorem qspSumMatrix_mul {X Y : Type} [Fintype X] [Fintype Y]
    (A B : Matrix X X ℂ) (C D : Matrix Y Y ℂ) :
    qspSumMatrix A C * qspSumMatrix B D = qspSumMatrix (A * B) (C * D) := by
  ext x y
  cases x <;> cases y <;> simp [qspSumMatrix, Matrix.mul_apply, Fintype.sum_sum_type]

theorem qspSumMatrix_dagger {X Y : Type} (A : Matrix X X ℂ) (B : Matrix Y Y ℂ) :
    (qspSumMatrix A B).conjTranspose = qspSumMatrix A.conjTranspose B.conjTranspose := by
  ext x y
  cases x <;> cases y <;> simp [qspSumMatrix, Matrix.conjTranspose_apply]

theorem qspSumMatrix_unitary {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : Matrix X X ℂ) (B : Matrix Y Y ℂ)
    (hA : A.conjTranspose * A = 1 ∧ A * A.conjTranspose = 1)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) :
    (qspSumMatrix A B).conjTranspose * qspSumMatrix A B = 1 ∧
      qspSumMatrix A B * (qspSumMatrix A B).conjTranspose = 1 := by
  constructor
  · rw [qspSumMatrix_dagger, qspSumMatrix_mul, hA.1, hB.1, qspSumMatrix_one]
  · rw [qspSumMatrix_dagger, qspSumMatrix_mul, hA.2, hB.2, qspSumMatrix_one]

theorem qspX_unitary : qto14X.conjTranspose * qto14X = 1 ∧
    qto14X * qto14X.conjTranspose = 1 := by
  simpa only [qto14V_square] using qtm14Unitary_product qto14V qto14V
    qto14V_unitary_left qto14V_unitary_right qto14V_unitary_left qto14V_unitary_right

def qspRawPairs : Matrix (qspRaw × Bool) (qspRaw × Bool) ℂ :=
  qtc15Block 6 (fun x => if qspRawPort x then qto14V else qto14X)

theorem qspRawPairs_unitary : qspRawPairs.conjTranspose * qspRawPairs = 1 ∧
    qspRawPairs * qspRawPairs.conjTranspose = 1 := by
  apply qtc15Block_unitary
  intro x
  by_cases h : qspRawPort x
  · simp only [h, ↓reduceIte]
    exact ⟨qto14V_unitary_left, qto14V_unitary_right⟩
  · simp only [h, ↓reduceIte]
    exact qspX_unitary

def qspRawCore : Matrix qspRawLayout qspRawLayout ℂ := qspSumMatrix qspRawPairs 1

theorem qspRawCore_unitary : qspRawCore.conjTranspose * qspRawCore = 1 ∧
    qspRawCore * qspRawCore.conjTranspose = 1 :=
  qspSumMatrix_unitary _ _ qspRawPairs_unitary (by simp)

def qspRawUnitary : Matrix qspRawOut qspRawOut ℂ :=
  fun y x => qspRawCore (qspRawSplit y) (qspRawSplit x)

theorem qspRawSum_change (f : qspRawLayout → ℂ) :
    (∑ x : qspRawOut, f (qspRawSplit x)) = ∑ y : qspRawLayout, f y := by
  apply Finset.sum_bij (fun x _ => qspRawSplit x)
  · intro x _; exact Finset.mem_univ _
  · intro x _ y _ h; exact qspRawSplit.injective h
  · intro y _
    exact ⟨qspRawSplit.symm y, Finset.mem_univ _, qspRawSplit.apply_symm_apply y⟩
  · intro x _; rfl

theorem qspRawUnitary_unitary : qspRawUnitary.conjTranspose * qspRawUnitary = 1 ∧
    qspRawUnitary * qspRawUnitary.conjTranspose = 1 := by
  constructor
  · ext x y
    change (∑ z, star (qspRawCore (qspRawSplit z) (qspRawSplit x)) *
      qspRawCore (qspRawSplit z) (qspRawSplit y)) = _
    rw [qspRawSum_change (fun z =>
      star (qspRawCore z (qspRawSplit x)) * qspRawCore z (qspRawSplit y))]
    have h := congrArg (fun M : Matrix qspRawLayout qspRawLayout ℂ =>
      M (qspRawSplit x) (qspRawSplit y)) qspRawCore_unitary.1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  · ext x y
    change (∑ z, qspRawCore (qspRawSplit x) (qspRawSplit z) *
      star (qspRawCore (qspRawSplit y) (qspRawSplit z))) = _
    rw [qspRawSum_change (fun z =>
      qspRawCore (qspRawSplit x) z * star (qspRawCore (qspRawSplit y) z))]
    have h := congrArg (fun M : Matrix qspRawLayout qspRawLayout ℂ =>
      M (qspRawSplit x) (qspRawSplit y)) qspRawCore_unitary.2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h

/-- The unitary's clean-sector columns are the concrete channel, including failures. -/
theorem qspRawUnitary_column (y : qspRawOut) (x : qspRaw) :
    qspRawUnitary y (.inl x) = qspRawChannel y x := by
  cases y with
  | inl z =>
    by_cases h : z = x
    · subst z
      by_cases hp : qspRawPort x <;>
        simp [qspRawUnitary, qspRawCore, qspRawPairs, qspRawSplit,
          qspSumMatrix, qtc15Block, qspRawChannel, qspRawSuccess, qto14V, qto14X, hp]
    · simp [qspRawUnitary, qspRawCore, qspRawPairs, qspRawSplit,
        qspSumMatrix, qtc15Block, qspRawChannel, qspRawSuccess, h]
  | inr f =>
    cases hu : qspFailureUnpartner f with
    | none =>
      have hn : f ≠ qspFailurePartner x := by
        intro h
        rw [h, qspFailureUnpartner_partner] at hu
        cases hu
      have he : qspRawSplit (.inr f) = .inr ⟨f, hu⟩ :=
        qspRawSplit.apply_symm_apply (.inr ⟨f, hu⟩)
      rw [qspRawUnitary, he]
      simp [qspRawCore, qspRawSplit, qspSumMatrix, qspRawChannel, hn]
    | some z =>
      have hf := qspFailureUnpartner_sound f z hu
      have he : qspRawSplit (.inr (qspFailurePartner z)) = .inl (z, true) :=
        qspRawSplit.apply_symm_apply (.inl (z, true))
      rw [← hf, qspRawUnitary, he]
      by_cases h : z = x
      · subst z
        by_cases hp : qspRawPort x <;>
          simp [qspRawCore, qspRawPairs, qspRawSplit, qspSumMatrix, qtc15Block,
            qspRawChannel, qto14V, qto14X, hp]
      · have hn : qspFailurePartner z ≠ qspFailurePartner x :=
          fun he => h (qspFailurePartner_injective he)
        simp [qspRawCore, qspRawPairs, qspRawSplit, qspSumMatrix, qtc15Block,
          qspRawChannel, h, hn]


def qspRawInput (v : qspRaw → ℂ) : qspRawOut → ℂ := Sum.elim v (fun _ => 0)

theorem qspRawUnitary_entry (v : qspRaw → ℂ) :
    qspRawUnitary.mulVec (qspRawInput v) = qspRawChannel.mulVec v := by
  funext y
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, qspRawInput, qspRawUnitary_column]

theorem qspRawUnitary_reverse (v : qspRaw → ℂ) :
    qspRawUnitary.conjTranspose.mulVec (qspRawChannel.mulVec v) = qspRawInput v := by
  rw [← qspRawUnitary_entry, Matrix.mulVec_mulVec, qspRawUnitary_unitary.1, Matrix.one_mulVec]

theorem qspUnused_dimension : Fintype.card qspUnused = 42 := by decide

end
end Gat
end TreeCalculus
