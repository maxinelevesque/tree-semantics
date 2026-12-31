/-
# Basis projections and two-sided bi-definite composition

**`qto14BiDefinite`** means exactly `U†U=P_D` and `UU†=P_R` on the
finite-vector space. **`qto14Partial_biDefinite`** proves these identities
for every actual partial basis bijection. **`qto14BiDefinite_reverse`**
swaps the two projections. **`qto14BiDefinite_seq`** proves composition
under explicit projection-intertwining conditions on both sides of the
meeting subspace, together with the displayed basis-subset inclusions.

Not proved here. Unconditional quantum composition or shape-arm closure is
not asserted; a generic algebraic endomorphism is never given an adjoint.
-/
import TreeCalculusMathlib.QTreeOperatorsPorts

namespace TreeCalculus
namespace Gat

noncomputable def qto14Zero (α β : Type) : qto14Kernel α β where
  column := fun _ => 0
  row := fun _ => 0
  hermitian := by intros; simp

noncomputable def qto14Add {α β : Type} (K L : qto14Kernel α β) : qto14Kernel α β where
  column := fun x => K.column x + L.column x
  row := fun y => K.row y + L.row y
  hermitian := by intro x y; simp [K.hermitian, L.hermitian, star_add]

noncomputable def qto14Scale {α β : Type} (z : ℂ) (K : qto14Kernel α β) : qto14Kernel α β where
  column := fun x => z • K.column x
  row := fun y => star z • K.row y
  hermitian := by intro x y; simp [K.hermitian, star_mul, smul_eq_mul, mul_comm]

theorem qto14Action_add {α β : Type} (K L : qto14Kernel α β) :
    qto14Action (qto14Add K L) = qto14Action K + qto14Action L := by
  apply Finsupp.lhom_ext
  intro x z
  simp [qto14Add, smul_add]

theorem qto14Action_scale {α β : Type} (z : ℂ) (K : qto14Kernel α β) :
    qto14Action (qto14Scale z K) = z • qto14Action K := by
  apply Finsupp.lhom_ext
  intro x c
  simp only [qto14Action_single, LinearMap.smul_apply]
  change c • (z • K.column x) = z • (c • K.column x)
  exact smul_comm c z (K.column x)

/-- Basis projections are themselves finite-column, finite-row kernels. -/
noncomputable def qto14Projection {α : Type} (D : α → Prop) : qto14Kernel α α := by
  classical
  exact {
    column := fun x => if D x then Finsupp.single x 1 else 0
    row := fun x => if D x then Finsupp.single x 1 else 0
    hermitian := by
      intro x y
      by_cases hxy : x = y
      · subst y; by_cases hx : D x <;> simp [hx]
      · by_cases hx : D x <;> by_cases hy : D y <;>
          simp [hx, hy, Finsupp.single_apply, hxy, Ne.symm hxy] }

@[simp] theorem qto14Projection_column {α : Type} (D : α → Prop) [DecidablePred D] (x : α) :
    (qto14Projection D).column x = if D x then Finsupp.single x 1 else 0 := by
  classical
  by_cases hx : D x <;> simp [qto14Projection, hx]

@[simp] theorem qto14Projection_dagger {α : Type} (D : α → Prop) :
    qto14Dagger (qto14Projection D) = qto14Projection D := by
  apply qto14Kernel_ext
  intro x
  rfl

@[simp] theorem qto14Projection_basis {α : Type} (D : α → Prop) [DecidablePred D]
    (x : α) (z : ℂ) :
    qto14Action (qto14Projection D) (Finsupp.single x z) =
      if D x then Finsupp.single x z else 0 := by
  classical
  by_cases hx : D x <;> simp [qto14Projection, hx]

theorem qto14Projection_inter {α : Type} (D E : α → Prop) :
    qto14Action (qto14Projection D) * qto14Action (qto14Projection E) =
      qto14Action (qto14Projection (fun x => D x ∧ E x)) := by
  classical
  apply Finsupp.lhom_ext
  intro x z
  by_cases hd : D x <;> by_cases he : E x <;> simp [hd, he]

theorem qto14Projection_of_subset {α : Type} (D E : α → Prop) (h : ∀ x, E x → D x) :
    qto14Action (qto14Projection D) * qto14Action (qto14Projection E) = qto14Action (qto14Projection E) := by
  rw [qto14Projection_inter]
  congr 2
  funext x
  exact propext ⟨And.right, fun hx => ⟨h x hx, hx⟩⟩

/-- One-sided definiteness, distinguished from the two-sided property below. -/
def qto14Definite (K : qto14Op) (D : Tree → Prop) : Prop :=
  qto14Action (qto14Dagger K) * qto14Action K = qto14Action (qto14Projection D)

/-- Both initial and final subspaces must be spans of displayed basis subsets. -/
def qto14BiDefinite (K : qto14Op) (D R : Tree → Prop) : Prop :=
  qto14Definite K D ∧
    qto14Action K * qto14Action (qto14Dagger K) = qto14Action (qto14Projection R)

/-- Classical partial basis bijections satisfy both actual projection identities. -/
theorem qto14Partial_biDefinite (f : qto14Partial Tree Tree) :
    qto14BiDefinite (qto14PartialKernel f)
      (fun x => ∃ y, f.forward x = some y) (fun y => ∃ x, f.backward y = some x) := by
  classical
  constructor
  · apply Finsupp.lhom_ext
    intro x z
    cases hx : f.forward x with
    | none => simp [qto14Definite, qto14PartialKernel, qto14Dagger, qto14PartialColumn, hx]
    | some y =>
      have hy := (f.inverse x y).mp hx
      simp [qto14Definite, qto14PartialKernel, qto14Dagger, qto14PartialColumn, hx, hy]
  · apply Finsupp.lhom_ext
    intro y z
    cases hy : f.backward y with
    | none => simp [qto14PartialKernel, qto14Dagger, qto14PartialColumn, hy]
    | some x =>
      have hx := (f.inverse x y).mpr hy
      simp [qto14PartialKernel, qto14Dagger, qto14PartialColumn, hx, hy]

/-- Reversal exchanges both projection identities, rather than only initial definiteness. -/
theorem qto14BiDefinite_reverse {K : qto14Op} {D R : Tree → Prop}
    (h : qto14BiDefinite K D R) : qto14BiDefinite (qto14Dagger K) R D := by
  simpa [qto14BiDefinite, qto14Definite] using And.intro h.2 h.1

/-- **Two-sided meeting-subspace composition.** The middle projections are
transported to displayed basis subsets on both outer sides. -/
theorem qto14BiDefinite_seq {K L : qto14Op} {D R E F D' F' : Tree → Prop}
    (hK : qto14BiDefinite K D R) (hL : qto14BiDefinite L E F)
    (hD : ∀ x, D' x → D x) (hF : ∀ x, F' x → F x)
    (hentry : qto14Action (qto14Projection E) * qto14Action K =
      qto14Action K * qto14Action (qto14Projection D'))
    (hexit : qto14Action (qto14Projection R) * qto14Action (qto14Dagger L) =
      qto14Action (qto14Dagger L) * qto14Action (qto14Projection F')) :
    qto14BiDefinite (qto14Comp L K) D' F' := by
  rcases hK with ⟨hKD, hKR⟩
  rcases hL with ⟨hLE, hLF⟩
  change qto14Action (qto14Dagger K) * qto14Action K = _ at hKD
  change qto14Action (qto14Dagger L) * qto14Action L = _ at hLE
  constructor
  · change qto14Action (qto14Dagger (qto14Comp L K)) * qto14Action (qto14Comp L K) = _
    rw [qto14Dagger_comp, qto14Action_comp, qto14Action_comp]
    change (qto14Action (qto14Dagger K) * qto14Action (qto14Dagger L)) *
      (qto14Action L * qto14Action K) = _
    calc
      _ = qto14Action (qto14Dagger K) *
          ((qto14Action (qto14Dagger L) * qto14Action L) * qto14Action K) := by simp only [mul_assoc]
      _ = qto14Action (qto14Dagger K) * (qto14Action K * qto14Action (qto14Projection D')) := by rw [hLE, hentry]
      _ = (qto14Action (qto14Dagger K) * qto14Action K) * qto14Action (qto14Projection D') := by simp only [mul_assoc]
      _ = qto14Action (qto14Projection D') := by rw [hKD, qto14Projection_of_subset D D' hD]
  · rw [qto14Dagger_comp, qto14Action_comp, qto14Action_comp]
    change (qto14Action L * qto14Action K) *
      (qto14Action (qto14Dagger K) * qto14Action (qto14Dagger L)) = _
    calc
      _ = qto14Action L *
          ((qto14Action K * qto14Action (qto14Dagger K)) * qto14Action (qto14Dagger L)) := by simp only [mul_assoc]
      _ = qto14Action L * (qto14Action (qto14Dagger L) * qto14Action (qto14Projection F')) := by rw [hKR, hexit]
      _ = (qto14Action L * qto14Action (qto14Dagger L)) * qto14Action (qto14Projection F') := by simp only [mul_assoc]
      _ = qto14Action (qto14Projection F') := by rw [hLF, qto14Projection_of_subset F F' hF]

end Gat
end TreeCalculus
