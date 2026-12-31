/-
# Finite-column and finite-row complex kernels

**`qto14Kernel`** records finitely supported columns and rows with the
conjugate-transpose entry law. **`qto14Pairing_law`** extends that law to the
finite Hermitian pairing on arbitrary finitely supported vectors.
**`qto14Comp`** constructs composition with finite rows as well as columns;
**`qto14Action_comp`** proves actual linear action composes.
**`qto14Dagger_involutive`** swaps the paired finite kernels twice.

Not proved here. No adjoint is asserted for arbitrary algebraic endomorphisms,
and no Hilbert-space completion or unbounded evaluator is constructed.
-/
import TreeCalculusMathlib.QTreeApply
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

namespace TreeCalculus
namespace Gat

abbrev qto14Vec (α : Type) := α →₀ ℂ

/-- Both rows and columns are finite; the Hermitian entry law is explicit. -/
structure qto14Kernel (α β : Type) where
  column : α → qto14Vec β
  row : β → qto14Vec α
  hermitian : ∀ x y, row y x = star (column x y)

abbrev qto14Op := qto14Kernel Tree Tree

noncomputable def qto14Action {α β : Type} (K : qto14Kernel α β) :
    qto14Vec α →ₗ[ℂ] qto14Vec β := Finsupp.linearCombination ℂ K.column

@[simp] theorem qto14Action_single {α β : Type} (K : qto14Kernel α β) (x : α) (z : ℂ) :
    qto14Action K (Finsupp.single x z) = z • K.column x := by
  simp [qto14Action]

def qto14Dagger {α β : Type} (K : qto14Kernel α β) : qto14Kernel β α where
  column := K.row
  row := K.column
  hermitian := by
    intro y x
    have h := congrArg star (K.hermitian x y)
    simpa using h.symm

@[simp] theorem qto14Dagger_involutive {α β : Type} (K : qto14Kernel α β) :
    qto14Dagger (qto14Dagger K) = K := by cases K; rfl

@[ext] theorem qto14Kernel_ext {α β : Type} {K L : qto14Kernel α β}
    (h : ∀ x, K.column x = L.column x) : K = L := by
  cases K with
  | mk kc kr kh =>
    cases L with
    | mk lc lr lh =>
      have hc : kc = lc := funext h
      cases hc
      have hr : kr = lr := by
        funext y
        apply Finsupp.ext
        intro x
        exact (kh x y).trans (lh x y).symm
      cases hr
      rfl

noncomputable def qto14Pairing {α : Type} (v w : qto14Vec α) : ℂ :=
  v.sum fun x z => star z * w x

@[simp] theorem qto14Pairing_zero_left {α : Type} (w : qto14Vec α) :
    qto14Pairing 0 w = 0 := by simp [qto14Pairing]

@[simp] theorem qto14Pairing_zero_right {α : Type} (v : qto14Vec α) :
    qto14Pairing v 0 = 0 := by simp [qto14Pairing]

theorem qto14Pairing_add_left {α : Type} (u v w : qto14Vec α) :
    qto14Pairing (u + v) w = qto14Pairing u w + qto14Pairing v w := by
  exact Finsupp.sum_add_index' (by intro x; simp) (by intro x a b; simp [star_add, add_mul])

theorem qto14Pairing_add_right {α : Type} (u v w : qto14Vec α) :
    qto14Pairing u (v + w) = qto14Pairing u v + qto14Pairing u w := by
  simp [qto14Pairing, Finsupp.sum, mul_add, Finset.sum_add_distrib]

@[simp] theorem qto14Pairing_single_left {α : Type} (x : α) (z : ℂ) (w : qto14Vec α) :
    qto14Pairing (Finsupp.single x z) w = star z * w x := by
  simp [qto14Pairing]

@[simp] theorem qto14Pairing_single_right {α : Type} (v : qto14Vec α) (x : α) (z : ℂ) :
    qto14Pairing v (Finsupp.single x z) = star (v x) * z := by
  classical
  unfold qto14Pairing
  rw [Finsupp.sum_eq_single x]
  · simp
  · intro y hy hyx
    simp [Finsupp.single_eq_of_ne hyx]
  · intro hx
    simp

/-- **The paired row/column law gives the finite Hermitian adjoint identity.** -/
theorem qto14Pairing_law {α β : Type} (K : qto14Kernel α β)
    (v : qto14Vec α) (w : qto14Vec β) :
    qto14Pairing (qto14Action K v) w = qto14Pairing v (qto14Action (qto14Dagger K) w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, qto14Pairing_add_left, hv, hv']
  | single x c =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w w' hw hw' =>
      simp only [map_add, qto14Pairing_add_left, qto14Pairing_add_right, hw, hw']
    | single y d =>
      simp only [qto14Action_single, qto14Pairing_single_left,
        qto14Pairing_single_right, Finsupp.smul_apply, smul_eq_mul,
        qto14Dagger, K.hermitian, star_mul]
      ring

/-- Composition is `K` after `L`, with the reverse row order. -/
noncomputable def qto14Comp {α β γ : Type} (K : qto14Kernel β γ) (L : qto14Kernel α β) :
    qto14Kernel α γ where
  column := fun x => qto14Action K (L.column x)
  row := fun z => qto14Action (qto14Dagger L) (K.row z)
  hermitian := by
    intro x z
    have hL := qto14Pairing_law L (Finsupp.single x 1) (K.row z)
    have hK := qto14Pairing_law K (L.column x) (Finsupp.single z 1)
    simp only [qto14Action_single, one_smul, qto14Dagger,
      qto14Pairing_single_left, qto14Pairing_single_right, star_one, one_mul, mul_one] at hL hK
    exact hL.symm.trans hK.symm

/-- **Finite kernel composition agrees with composition of its actual linear maps.** -/
theorem qto14Action_comp {α β γ : Type} (K : qto14Kernel β γ) (L : qto14Kernel α β) :
    qto14Action (qto14Comp K L) = (qto14Action K).comp (qto14Action L) := by
  apply Finsupp.lhom_ext
  intro x z
  simp [qto14Action_single, qto14Comp]

/-- A kernel is determined by its actual linear action on finite vectors. -/
theorem qto14Action_injective {α β : Type} {K L : qto14Kernel α β}
    (h : qto14Action K = qto14Action L) : K = L := by
  apply qto14Kernel_ext
  intro x
  have hx := LinearMap.congr_fun h (Finsupp.single x 1)
  simpa using hx

/-- Partial basis bijections provide both finite columns and rows. -/
structure qto14Partial (α β : Type) where
  forward : α → Option β
  backward : β → Option α
  inverse : ∀ x y, forward x = some y ↔ backward y = some x

noncomputable def qto14PartialColumn {α β : Type} (f : α → Option β) (x : α) : qto14Vec β :=
  match f x with
  | none => 0
  | some y => Finsupp.single y 1

theorem qto14PartialColumn_entry {α β : Type} [DecidableEq β]
    (f : α → Option β) (x : α) (y : β) :
    qto14PartialColumn f x y = if f x = some y then 1 else 0 := by
  classical
  cases hf : f x with
  | none => simp [qto14PartialColumn, hf]
  | some z => simp [qto14PartialColumn, hf, Finsupp.single_apply, eq_comm]

noncomputable def qto14PartialKernel {α β : Type} (f : qto14Partial α β) : qto14Kernel α β where
  column := qto14PartialColumn f.forward
  row := qto14PartialColumn f.backward
  hermitian := by
    classical
    intro x y
    rw [qto14PartialColumn_entry, qto14PartialColumn_entry]
    by_cases hf : f.forward x = some y
    · have hb := (f.inverse x y).mp hf
      simp [hf, hb]
    · have hb : f.backward y ≠ some x := fun h => hf ((f.inverse x y).mpr h)
      simp [hf, hb]

end Gat
end TreeCalculus
