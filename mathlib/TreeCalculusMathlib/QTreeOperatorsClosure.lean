/-
# Shape-preserving quantum arms and conditional bi-definite tri

**`qto14Guard_biDefinite`** restricts a bi-definite operator to one shape
class when it commutes with that class projection. **`qto14Tri_biDefinite`**
combines three such arms, proving both basis projection identities on the
unions of their guarded domains and ranges. Entry/exit guard orthogonality
is proved from the distinct shape indices, rather than postulated as a
Gram identity for the composite.

Not proved here. Arbitrary arms need not commute with their class projection;
root in the two bit-shape arms is the explicit excluded contraction example.
-/
import TreeCalculusMathlib.QTreeOperatorsClassicalKernel

namespace TreeCalculus
namespace Gat

theorem qto14Dagger_add {α β : Type} (U V : qto14Kernel α β) :
    qto14Dagger (qto14Add U V) = qto14Add (qto14Dagger U) (qto14Dagger V) := by
  apply qto14Kernel_ext
  intro x
  rfl

theorem qto14Guard_dagger (i : Fin 3) (U : qto14Op) :
    qto14Dagger (qto14Guard i U) = qto14Guard i (qto14Dagger U) := by
  simp only [qto14Guard, qto14Dagger_comp, qto14Projection_dagger,
    qto14ShapeProjection, qto14Comp_assoc]

theorem qto14Projection_sandwich {α : Type} (S D : α → Prop) :
    qto14Action (qto14Projection S) * qto14Action (qto14Projection D) *
      qto14Action (qto14Projection S) = qto14Action (qto14Projection (fun x => S x ∧ D x)) := by
  rw [qto14Projection_inter, qto14Projection_inter]
  congr 2
  funext x
  exact propext (by simp [and_assoc, and_comm, and_left_comm])

/-- Commuting with the actual shape projector is the explicit arm restriction. -/
theorem qto14Guard_biDefinite (i : Fin 3) {U : qto14Op} {D R : Tree → Prop}
    (h : qto14BiDefinite U D R)
    (hc : qto14Comp (qto14ShapeProjection i) U = qto14Comp U (qto14ShapeProjection i)) :
    qto14BiDefinite (qto14Guard i U)
      (fun x => qto14Shape x = some i ∧ D x)
      (fun x => qto14Shape x = some i ∧ R x) := by
  let P := qto14ShapeProjection i
  have hPP : qto14Action P * qto14Action P = qto14Action P :=
    qto14Projection_of_subset _ _ (fun _ hx => hx)
  have hc' : qto14Action P * qto14Action U = qto14Action U * qto14Action P := by
    have he := congrArg qto14Action hc
    change (qto14Action (qto14ShapeProjection i)).comp (qto14Action U) =
      (qto14Action U).comp (qto14Action (qto14ShapeProjection i))
    simpa only [qto14Action_comp] using he
  have hg : qto14Guard i U = qto14Comp U P := by
    apply qto14Action_injective
    simp only [qto14Guard, qto14Action_comp]
    change qto14Action P * (qto14Action U * qto14Action P) =
      qto14Action U * qto14Action P
    rw [← mul_assoc, hc', mul_assoc, hPP]
  rcases h with ⟨hd, hr⟩
  change qto14Action (qto14Dagger U) * qto14Action U = _ at hd
  rw [hg]
  constructor
  · change qto14Action (qto14Dagger (qto14Comp U P)) * qto14Action (qto14Comp U P) = _
    rw [qto14Dagger_comp, qto14Action_comp, qto14Action_comp]
    change (qto14Action P * qto14Action (qto14Dagger U)) *
      (qto14Action U * qto14Action P) = _
    calc
      _ = qto14Action P * (qto14Action (qto14Dagger U) * qto14Action U) *
          qto14Action P := by simp only [mul_assoc]
      _ = _ := by rw [hd]; exact qto14Projection_sandwich _ _
  · rw [qto14Dagger_comp, qto14Action_comp, qto14Action_comp]
    change (qto14Action U * qto14Action P) *
      (qto14Action P * qto14Action (qto14Dagger U)) = _
    calc
      _ = qto14Action U * (qto14Action P * qto14Action P) *
          qto14Action (qto14Dagger U) := by simp only [mul_assoc]
      _ = qto14Action P * (qto14Action U * qto14Action (qto14Dagger U)) := by
        rw [hPP, ← hc']
        simp only [mul_assoc]
      _ = _ := by rw [hr]; exact qto14Projection_inter _ _

/-- Distinct shape projections are orthogonal on the actual tree basis. -/
theorem qto14Shape_orthogonal (i j : Fin 3) (hij : i ≠ j) :
    qto14Action (qto14ShapeProjection i) * qto14Action (qto14ShapeProjection j) = 0 := by
  classical
  apply Finsupp.lhom_ext
  intro x z
  by_cases hi : qto14Shape x = some i
  · have hj : qto14Shape x ≠ some j := by
      intro he
      exact hij (Option.some.inj (hi.symm.trans he))
    simp [qto14ShapeProjection, hi, hj, hij, Ne.symm hij]
  · by_cases hj : qto14Shape x = some j <;>
      simp [qto14ShapeProjection, hi, hj, hij, Ne.symm hij]

theorem qto14Guard_cross (i j : Fin 3) (hij : i ≠ j) (U V : qto14Op) :
    qto14Action (qto14Dagger (qto14Guard i U)) * qto14Action (qto14Guard j V) = 0 := by
  rw [qto14Guard_dagger]
  simp only [qto14Guard, qto14Action_comp]
  change (qto14Action (qto14ShapeProjection i) *
      (qto14Action (qto14Dagger U) * qto14Action (qto14ShapeProjection i))) *
    (qto14Action (qto14ShapeProjection j) *
      (qto14Action V * qto14Action (qto14ShapeProjection j))) = 0
  calc
    _ = qto14Action (qto14ShapeProjection i) * qto14Action (qto14Dagger U) *
        (qto14Action (qto14ShapeProjection i) * qto14Action (qto14ShapeProjection j)) *
        qto14Action V * qto14Action (qto14ShapeProjection j) := by simp only [mul_assoc]
    _ = 0 := by rw [qto14Shape_orthogonal i j hij]; simp

theorem qto14Guard_cross_range (i j : Fin 3) (hij : i ≠ j) (U V : qto14Op) :
    qto14Action (qto14Guard i U) * qto14Action (qto14Dagger (qto14Guard j V)) = 0 := by
  simpa only [qto14Guard_dagger, qto14Dagger_involutive] using
    qto14Guard_cross i j hij (qto14Dagger U) (qto14Dagger V)

theorem qto14Projection_union3 {α : Type} (D E F : α → Prop)
    (hDE : ∀ x, ¬ (D x ∧ E x)) (hDF : ∀ x, ¬ (D x ∧ F x)) (hEF : ∀ x, ¬ (E x ∧ F x)) :
    qto14Action (qto14Projection D) +
      (qto14Action (qto14Projection E) + qto14Action (qto14Projection F)) =
      qto14Action (qto14Projection (fun x => D x ∨ E x ∨ F x)) := by
  classical
  apply Finsupp.lhom_ext
  intro x z
  by_cases hd : D x <;> by_cases he : E x <;> by_cases hf : F x <;>
    simp_all

/-- **Both projection laws for quantum tri under the actual shape-preservation tests.** -/
theorem qto14Tri_biDefinite {A B C : qto14Op} {DA RA DB RB DC RC : Tree → Prop}
    (ha : qto14BiDefinite A DA RA) (hb : qto14BiDefinite B DB RB) (hc : qto14BiDefinite C DC RC)
    (ca : qto14Comp (qto14ShapeProjection 0) A = qto14Comp A (qto14ShapeProjection 0))
    (cb : qto14Comp (qto14ShapeProjection 1) B = qto14Comp B (qto14ShapeProjection 1))
    (cc : qto14Comp (qto14ShapeProjection 2) C = qto14Comp C (qto14ShapeProjection 2)) :
    qto14BiDefinite (qto14Tri A B C)
      (fun x => (qto14Shape x = some 0 ∧ DA x) ∨
        (qto14Shape x = some 1 ∧ DB x) ∨ (qto14Shape x = some 2 ∧ DC x))
      (fun x => (qto14Shape x = some 0 ∧ RA x) ∨
        (qto14Shape x = some 1 ∧ RB x) ∨ (qto14Shape x = some 2 ∧ RC x)) := by
  have hga := qto14Guard_biDefinite 0 ha ca
  have hgb := qto14Guard_biDefinite 1 hb cb
  have hgc := qto14Guard_biDefinite 2 hc cc
  simp only [qto14BiDefinite, qto14Definite] at hga hgb hgc
  have hs (D E F : Tree → Prop) :
      qto14Action (qto14Projection (fun x => qto14Shape x = some 0 ∧ D x)) +
        (qto14Action (qto14Projection (fun x => qto14Shape x = some 1 ∧ E x)) +
          qto14Action (qto14Projection (fun x => qto14Shape x = some 2 ∧ F x))) =
      qto14Action (qto14Projection (fun x => (qto14Shape x = some 0 ∧ D x) ∨
        (qto14Shape x = some 1 ∧ E x) ∨ (qto14Shape x = some 2 ∧ F x))) := by
    apply qto14Projection_union3 <;>
      intro x h <;> have he := h.1.1.symm.trans h.2.1 <;> cases he
  constructor
  · change qto14Action (qto14Dagger (qto14Tri A B C)) * qto14Action (qto14Tri A B C) = _
    simp only [qto14Tri, qto14Dagger_add, qto14Action_add, add_mul, mul_add]
    rw [qto14Guard_cross 0 1 (by decide), qto14Guard_cross 0 2 (by decide),
      qto14Guard_cross 1 0 (by decide), qto14Guard_cross 1 2 (by decide),
      qto14Guard_cross 2 0 (by decide), qto14Guard_cross 2 1 (by decide)]
    rw [hga.1, hgb.1, hgc.1]
    simpa using hs DA DB DC
  · simp only [qto14Tri, qto14Dagger_add, qto14Action_add, add_mul, mul_add]
    rw [qto14Guard_cross_range 0 1 (by decide), qto14Guard_cross_range 0 2 (by decide),
      qto14Guard_cross_range 1 0 (by decide), qto14Guard_cross_range 1 2 (by decide),
      qto14Guard_cross_range 2 0 (by decide), qto14Guard_cross_range 2 1 (by decide)]
    rw [hga.2, hgb.2, hgc.2]
    simpa using hs RA RB RC

end Gat
end TreeCalculus
