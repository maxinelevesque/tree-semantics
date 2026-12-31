/-
# Finite matrices for reversible application

For a finite subtype of pairs of trees, the identity completion of the
restricted `RtcApply` graph is an involution. Its graph defines a symmetric
zero-one matrix over the complex numbers, with one nonzero entry in each row
and column. It agrees with every application edge whose endpoints lie in the
subtype; invariance of the subtype supplies the second endpoint for each
successful input in it.

* **`qtcMatrix_symmetric`**: the graph matrix equals its transpose.
* **`qtcMatrix_edge`**: every application edge in the subtype has entry one.
* **`qtcMatrix_row_unique`**: each row has exactly one entry equal to one.

Not proved here. The later `QTreeUnitary` establishes matrix multiplication,
unitarity, Hermiticity and basis action for finite subtypes. Quantum gates,
infinite-dimensional operators and an advancing evaluator remain separate.
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import TreeCalculus.QTreeEncBound

namespace TreeCalculus
namespace Gat

/-- Graph matrix of the identity completion of application on a subtype. -/
noncomputable def qtcMatrix (S : Tree × Tree → Prop) :
    Matrix {a // S a} {a // S a} ℂ := by
  classical
  exact fun x y => if qtcBoundApply S x = y then 1 else 0

theorem qtcMatrix_symmetric (S : Tree × Tree → Prop) :
    (qtcMatrix S).transpose = qtcMatrix S := by
  classical
  ext x y
  have h : qtcBoundApply S y = x ↔ qtcBoundApply S x = y := by
    constructor
    · intro he
      have := congrArg (qtcBoundApply S) he
      simpa [qtcBoundApply_involutive] using this.symm
    · intro he
      have := congrArg (qtcBoundApply S) he
      simpa [qtcBoundApply_involutive] using this.symm
  simp [qtcMatrix, h]

theorem qtcMatrix_edge (S : Tree × Tree → Prop) {x y : {a // S a}}
    (h : qtcApply x.1 y.1) : qtcMatrix S x y = 1 := by
  classical
  simp [qtcMatrix, qtcBoundApply_edge S h]

theorem qtcMatrix_row_unique (S : Tree × Tree → Prop) (x : {a // S a}) :
    ∃! y, qtcMatrix S x y = 1 := by
  classical
  refine ⟨qtcBoundApply S x, ?_, ?_⟩
  · simp [qtcMatrix]
  · intro y hy
    by_contra hn
    have hn' : qtcBoundApply S x ≠ y := Ne.symm hn
    simp [qtcMatrix, hn'] at hy

end Gat
end TreeCalculus
