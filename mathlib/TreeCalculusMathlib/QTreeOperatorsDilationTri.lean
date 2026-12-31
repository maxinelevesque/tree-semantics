/-
# Guarded tri dilation with distinct entry, arm and exit failures

**`qto14Tri_as_entry_arms_exit`** factors the actual raw tree tri operator
into its partial entry classifier, three tagged arms and partial exit test.
**`qto14Tri_dilation`** builds a compositional isometry channel whose failure
type is `Tree ⊕ ((FA ⊕ (FB ⊕ FC)) ⊕ Arms Tree)`: malformed entry values,
the three distinct internal arm labels, and tagged failed exit values.
Its successful projection is the original guarded tri, even for contracting
quantum arms; no bi-definiteness hypothesis is imposed on that success part.

Not proved here. This construction does not erase failure labels or assert
that the successful tri part alone is an isometry or a partial isometry.
-/
import TreeCalculusMathlib.QTreeOperatorsDilationCore

namespace TreeCalculus
namespace Gat

def qto14ClassifyPartial {α ι : Type} [DecidableEq ι] (s : α → Option ι) :
    qto14Partial α (ι × α) where
  forward := fun x => (s x).map (fun i => (i, x))
  backward := fun p => if s p.2 = some p.1 then some p.2 else none
  inverse := by
    intro x ⟨i, y⟩
    constructor
    · intro h
      obtain ⟨j, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he
      simp [hj]
    · intro h
      by_cases hy : s y = some i
      · simp only [if_pos hy, Option.some.injEq] at h
        subst x
        simp [hy]
      · simp [hy] at h

abbrev qto14Arms (α : Type) := α ⊕ (α ⊕ α)

def qto14PackArms (α : Type) : (Fin 3 × α) ≃ qto14Arms α where
  toFun := fun p => if p.1 = 0 then .inl p.2
    else if p.1 = 1 then .inr (.inl p.2) else .inr (.inr p.2)
  invFun := fun p => match p with
    | .inl x => (0, x)
    | .inr (.inl x) => (1, x)
    | .inr (.inr x) => (2, x)
  left_inv := by intro ⟨i, x⟩; fin_cases i <;> rfl
  right_inv := by intro x; rcases x with x | (x | x) <;> rfl

/-- The entry classifier tags the actual left-of-fork class and rejects other shapes. -/
def qto14TriEntryPartial : qto14Partial Tree (qto14Arms Tree) :=
  qto14Partial_comp (qto14Partial_equiv (qto14PackArms Tree))
    (qto14ClassifyPartial qto14Shape)

noncomputable def qto14TriEntry : qto14Kernel Tree (qto14Arms Tree) :=
  qto14PartialKernel qto14TriEntryPartial

noncomputable def qto14ArmVec (i : Fin 3) (v : qto14Vec Tree) : qto14Vec (qto14Arms Tree) :=
  if i = 0 then Finsupp.sumElim v 0
  else if i = 1 then Finsupp.sumElim 0 (Finsupp.sumElim v 0)
  else Finsupp.sumElim 0 (Finsupp.sumElim 0 v)

@[simp] theorem qto14ArmVec_zero (i : Fin 3) : qto14ArmVec i 0 = 0 := by
  fin_cases i <;> simp [qto14ArmVec]

theorem qto14ArmVec_add (i : Fin 3) (v w : qto14Vec Tree) :
    qto14ArmVec i (v + w) = qto14ArmVec i v + qto14ArmVec i w := by
  fin_cases i <;> simp [qto14ArmVec, ← Finsupp.sumElim_add]

@[simp] theorem qto14ArmVec_single (i : Fin 3) (x : Tree) (z : ℂ) :
    qto14ArmVec i (Finsupp.single x z) = Finsupp.single (qto14PackArms Tree (i, x)) z := by
  fin_cases i <;> simp [qto14ArmVec, qto14PackArms]

theorem qto14TriEntry_column (x : Tree) :
    qto14TriEntry.column x = match qto14Shape x with
      | none => 0
      | some i => qto14ArmVec i (Finsupp.single x 1) := by
  cases hx : qto14Shape x <;>
    simp [qto14TriEntry, qto14PartialKernel, qto14PartialColumn, qto14TriEntryPartial,
      qto14Partial_comp, qto14Partial_equiv, qto14ClassifyPartial, hx]

/-- The exit row enforces the same class recorded by entry. -/
theorem qto14TriEntry_row (i : Fin 3) (x : Tree) :
    qto14TriEntry.row (qto14PackArms Tree (i, x)) =
      (qto14ShapeProjection i).column x := by
  classical
  by_cases hx : qto14Shape x = some i <;> fin_cases i <;>
    simp [qto14TriEntry, qto14PartialKernel, qto14PartialColumn, qto14TriEntryPartial,
      qto14Partial_comp, qto14Partial_equiv, qto14ClassifyPartial, qto14PackArms,
      qto14ShapeProjection, hx]
  all_goals split_ifs <;> rfl

theorem qto14TriEntry_dagger_arm (i : Fin 3) (v : qto14Vec Tree) :
    qto14Action (qto14Dagger qto14TriEntry) (qto14ArmVec i v) =
      qto14Action (qto14ShapeProjection i) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [qto14ArmVec_add, map_add, hv, hw, map_add]
  | single x z =>
    simp only [qto14ArmVec_single, qto14Action_single]
    change z • qto14TriEntry.row (qto14PackArms Tree (i, x)) =
      z • (qto14ShapeProjection i).column x
    rw [qto14TriEntry_row]

theorem qto14Tagged_arms_apply (A B C : qto14Op) (i : Fin 3) (v : qto14Vec Tree) :
    qto14Action (qto14Block A (qto14Block B C)) (qto14ArmVec i v) =
      qto14ArmVec i (qto14Action (qto14Three A B C i) v) := by
  fin_cases i <;>
    simp [qto14ArmVec, qto14Three, qto14Block_inl, qto14Block_inr]

theorem qto14Tri_column (A B C : qto14Op) (x : Tree) :
    (qto14Tri A B C).column x = match qto14Shape x with
      | none => 0
      | some i => qto14Action (qto14ShapeProjection i) ((qto14Three A B C i).column x) := by
  classical
  cases hx : qto14Shape x with
  | none => simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection, hx]
  | some i =>
    fin_cases i <;>
      simp [qto14Tri, qto14Add, qto14Guard, qto14Comp, qto14ShapeProjection, hx, qto14Three]

/-- **Raw tri is exactly the shape-checking entry/arm/exit circuit.** -/
theorem qto14Tri_as_entry_arms_exit (A B C : qto14Op) :
    qto14Tri A B C = qto14Comp (qto14Dagger qto14TriEntry)
      (qto14Comp (qto14Block A (qto14Block B C)) qto14TriEntry) := by
  apply qto14Kernel_ext
  intro x
  rw [qto14Tri_column]
  change _ = qto14Action (qto14Dagger qto14TriEntry)
    (qto14Action (qto14Block A (qto14Block B C)) (qto14TriEntry.column x))
  rw [qto14TriEntry_column]
  cases hx : qto14Shape x with
  | none => simp
  | some i =>
    rw [qto14Tagged_arms_apply, qto14TriEntry_dagger_arm]
    simp

/-- **All entry, internal-arm and tagged exit failures survive composition separately.** -/
noncomputable def qto14Tri_dilation {FA FB FC : Type} {A B C : qto14Op}
    (a : qto14Dilation A FA) (b : qto14Dilation B FB) (c : qto14Dilation C FC) :
    qto14Dilation (qto14Tri A B C)
      (Tree ⊕ ((FA ⊕ (FB ⊕ FC)) ⊕ qto14Arms Tree)) := by
  have entry := qto14Partial_dilation qto14TriEntryPartial
  have arms := qto14Dilation_block a (qto14Dilation_block b c)
  have exit := qto14Partial_dilation (qto14Partial_reverse qto14TriEntryPartial)
  have d := qto14Dilation_seq entry (qto14Dilation_seq arms exit)
  rw [qto14Tri_as_entry_arms_exit]
  simpa only [qto14PartialKernel_reverse, qto14Comp_assoc, qto14TriEntry] using d

end Gat
end TreeCalculus
