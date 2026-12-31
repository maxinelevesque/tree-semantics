/-
# Unitarity of the bounded reversible-application graph matrix

The existing `qtcMatrix S` of `QTreeApply` is the zero-one graph matrix of
the identity completion `qtcBoundApply S`. For any finite subtype of pairs
of trees, its square is the identity and its conjugate transpose is itself.
Consequently both unitary identities hold. Bounded pairs have a finite
index type by the injective two-bit tree encoding; this finiteness does
not require a decision procedure for reversible application.

* **`qtu14Matrix_mul_self`**: `qtcMatrix S * qtcMatrix S = 1`, by summing
  over the single possible intermediate state `qtcBoundApply S x`.
* **`qtu14Matrix_conjTranspose`**, **`qtu14Matrix_hermitian`**: the conjugate
  transpose is the matrix itself, also packaged as `Matrix.IsHermitian`.
* **`qtu14Matrix_conjTranspose_mul`**, **`qtu14Matrix_mul_conjTranspose`**:
  both inverse-product identities; **`qtu14Matrix_unitary`** packages them
  as membership in `Matrix.unitaryGroup`.
* **`qtu14Matrix_apply_edge`**: multiplication sends a successful input
  basis vector to the output basis vector when both endpoints lie in `S`.
  **`qtu14Matrix_apply_closed`** obtains the second endpoint from closure.
* **`qtu14Stem_example`**: the actual reversible stem rule gives a
  nonidentity swap inside the size-four bounded subtype, with both basis
  actions and a unitary matrix. **`qtu14Stem_matrix_ne_one`** states that
  this matrix is not the identity.

Not proved here. The completion remains noncomputable and fixes inputs
with no application edge inside the restricted subtype. This is a finite
matrix theorem for the existing classical big-step application graph, not
a quantum evaluator, gate denotation, or advancing machine transition.
-/
import TreeCalculusMathlib.QTreeApply
import TreeCalculus.QTreeEnc
import Mathlib.Data.Fintype.OfMap
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.UnitaryGroup

namespace TreeCalculus
namespace Gat

/-- The finite sum has one possible intermediate state, the completed image. -/
theorem qtu14Matrix_mul_self (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] :
    qtcMatrix S * qtcMatrix S = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply]
  calc
    (∑ y, qtcMatrix S x y * qtcMatrix S y z) =
        qtcMatrix S x (qtcBoundApply S x) * qtcMatrix S (qtcBoundApply S x) z := by
      apply Finset.sum_eq_single (qtcBoundApply S x)
      · intro y _ hy
        simp [qtcMatrix, Ne.symm hy]
      · intro hn
        exact (hn (Finset.mem_univ _)).elim
    _ = (1 : Matrix {a // S a} {a // S a} ℂ) x z := by
      simp [qtcMatrix, qtcBoundApply_involutive, Matrix.one_apply]

/-- Conjugation fixes each zero-one entry, and the graph is symmetric. -/
theorem qtu14Matrix_conjTranspose (S : Tree × Tree → Prop) :
    (qtcMatrix S).conjTranspose = qtcMatrix S := by
  classical
  ext x y
  have hs : qtcMatrix S y x = qtcMatrix S x y :=
    congrFun (congrFun (qtcMatrix_symmetric S) x) y
  change star (qtcMatrix S y x) = qtcMatrix S x y
  rw [hs]
  simp only [qtcMatrix]
  split_ifs <;> simp

/-- The existing graph matrix is Hermitian without a finiteness restriction. -/
theorem qtu14Matrix_hermitian (S : Tree × Tree → Prop) :
    (qtcMatrix S).IsHermitian := qtu14Matrix_conjTranspose S

/-- The conjugate transpose is a left inverse. -/
theorem qtu14Matrix_conjTranspose_mul (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] :
    (qtcMatrix S).conjTranspose * qtcMatrix S = 1 := by
  rw [qtu14Matrix_conjTranspose, qtu14Matrix_mul_self]

/-- The conjugate transpose is a right inverse. -/
theorem qtu14Matrix_mul_conjTranspose (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] :
    qtcMatrix S * (qtcMatrix S).conjTranspose = 1 := by
  rw [qtu14Matrix_conjTranspose, qtu14Matrix_mul_self]

/-- Packaging of the inverse identities in Mathlib's unitary group. -/
theorem qtu14Matrix_unitary (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] :
    qtcMatrix S ∈ Matrix.unitaryGroup {a // S a} ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change qtcMatrix S * (qtcMatrix S).conjTranspose = 1
  exact qtu14Matrix_mul_conjTranspose S

/-- On every basis vector the matrix acts by the completed involution. -/
theorem qtu14Matrix_basis (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] (x : {a // S a}) :
    (qtcMatrix S).mulVec (Pi.single x 1) = Pi.single (qtcBoundApply S x) 1 := by
  classical
  rw [Matrix.mulVec_single_one]
  funext y
  change qtcMatrix S y x = (Pi.single (qtcBoundApply S x) 1 : {a // S a} → ℂ) y
  by_cases hy : y = qtcBoundApply S x
  · subst y
    simp [qtcMatrix, qtcBoundApply_involutive]
  · have hn : qtcBoundApply S y ≠ x := by
      intro he
      apply hy
      calc
        y = qtcBoundApply S (qtcBoundApply S y) :=
          (qtcBoundApply_involutive S y).symm
        _ = qtcBoundApply S x := congrArg (qtcBoundApply S) he
    simp [qtcMatrix, hn, Pi.single_eq_of_ne hy]

/-- Actual application edges with both endpoints in the subtype are preserved. -/
theorem qtu14Matrix_apply_edge (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] {x y : {a // S a}}
    (h : qtcApply x.1 y.1) :
    (qtcMatrix S).mulVec (Pi.single x 1) = Pi.single y 1 := by
  rw [qtu14Matrix_basis, qtcBoundApply_edge S h]

/-- Closure supplies the second subtype endpoint of a successful application. -/
theorem qtu14Matrix_apply_closed (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}]
    (closed : ∀ a b, S a → qtcApply a b → S b)
    (x : {a // S a}) (y : Tree × Tree) (h : qtcApply x.1 y) :
    (qtcMatrix S).mulVec (Pi.single x 1) = Pi.single ⟨y, closed x.1 y x.2 h⟩ 1 :=
  qtu14Matrix_apply_edge S h

/-- No edge in the restricted graph means that identity completion fixes x. -/
theorem qtu14BoundApply_fixed (S : Tree × Tree → Prop) (x : {a // S a})
    (h : ∀ y : {a // S a}, ¬ qtcApply x.1 y.1) : qtcBoundApply S x = x := by
  classical
  have hn : ¬ ∃ y, qtcRestricted qtcApply S x y := by
    rintro ⟨y, hy⟩
    exact h y hy
  simp [qtcBoundApply, qtcSelect, hn]

/-- Missing restricted application edges act as identity on basis states. -/
theorem qtu14Matrix_basis_fixed (S : Tree × Tree → Prop)
    [Fintype {a // S a}] [DecidableEq {a // S a}] (x : {a // S a})
    (h : ∀ y : {a // S a}, ¬ qtcApply x.1 y.1) :
    (qtcMatrix S).mulVec (Pi.single x 1) = Pi.single x 1 := by
  rw [qtu14Matrix_basis, qtu14BoundApply_fixed S x h]

/-- Two finite bit registers encode a bounded pair. -/
def qtu14PairEnc (n : Nat) (p : {a // qtcPairBound n a}) :
    (Fin (2 * n) → Bool) × (Fin (2 * n) → Bool) :=
  (qtcEnc n ⟨p.1.1, p.2.1⟩, qtcEnc n ⟨p.1.2, p.2.2⟩)

theorem qtu14PairEnc_injective (n : Nat) : Function.Injective (qtu14PairEnc n) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · have hh := qtcEnc_injective n ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩ (congrArg Prod.fst h)
    exact congrArg Subtype.val hh
  · have hh := qtcEnc_injective n ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩ (congrArg Prod.snd h)
    exact congrArg Subtype.val hh

/-- A named finite enumeration, used locally rather than installed globally. -/
@[instance_reducible]
noncomputable def qtu14PairFintype (n : Nat) : Fintype {a // qtcPairBound n a} :=
  Fintype.ofInjective (qtu14PairEnc n) (qtu14PairEnc_injective n)

section

attribute [local instance] qtu14PairFintype

/-- The node-bounded graph matrix is unitary at every bound, including zero. -/
theorem qtu14Bounded_unitary (n : Nat) :
    qtcMatrix (qtcPairBound n) ∈ Matrix.unitaryGroup {a // qtcPairBound n a} ℂ :=
  qtu14Matrix_unitary (qtcPairBound n)

/-- Input of the reversible stem rule; both components fit four nodes. -/
def qtu14StemInput : {a // qtcPairBound 4 a} :=
  ⟨(.fork .leaf .leaf, .leaf), by change 3 ≤ 4 ∧ 1 ≤ 4; decide⟩

/-- The stem rule flips the program marker and stems the value. -/
def qtu14StemOutput : {a // qtcPairBound 4 a} :=
  ⟨(.fork (.stem .leaf) .leaf, .stem .leaf), by change 4 ≤ 4 ∧ 2 ≤ 4; decide⟩

theorem qtu14Stem_edge : qtcApply qtu14StemInput.1 qtu14StemOutput.1 :=
  RevTC.RtcApply.stem .leaf

theorem qtu14Stem_ne : qtu14StemInput ≠ qtu14StemOutput := by decide

/-- The bounded graph matrix itself is nonidentity, as witnessed off diagonal. -/
theorem qtu14Stem_matrix_ne_one :
    qtcMatrix (qtcPairBound 4) ≠
      (1 : Matrix {a // qtcPairBound 4 a} {a // qtcPairBound 4 a} ℂ) := by
  intro he
  have h := congrFun (congrFun he qtu14StemInput) qtu14StemOutput
  rw [qtcMatrix_edge _ qtu14Stem_edge] at h
  simpa [Matrix.one_apply, qtu14Stem_ne] using h

/-- An actual nonidentity application, both basis actions, and unitarity. -/
theorem qtu14Stem_example :
    qtu14StemInput ≠ qtu14StemOutput ∧
    qtcApply qtu14StemInput.1 qtu14StemOutput.1 ∧
    (qtcMatrix (qtcPairBound 4)).mulVec (Pi.single qtu14StemInput 1) =
      Pi.single qtu14StemOutput 1 ∧
    (qtcMatrix (qtcPairBound 4)).mulVec (Pi.single qtu14StemOutput 1) =
      Pi.single qtu14StemInput 1 ∧
    qtcMatrix (qtcPairBound 4) ∈ Matrix.unitaryGroup {a // qtcPairBound 4 a} ℂ := by
  refine ⟨qtu14Stem_ne, qtu14Stem_edge, qtu14Matrix_apply_edge _ qtu14Stem_edge, ?_,
    qtu14Bounded_unitary 4⟩
  exact qtu14Matrix_apply_edge _ (qtcApply_symm _ _ qtu14Stem_edge)

end

end Gat
end TreeCalculus
