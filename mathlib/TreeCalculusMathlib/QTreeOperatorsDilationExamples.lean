/-
# Concrete labelled channels whose successful part can be a contraction

**`qto14RootTri_channel_isometry`** instantiates all three arms with the
actual tree root and proves its full labelled channel is an isometry.
**`qto14RootTri_success_gram`** simultaneously identifies its successful
projection's Gram operator with `(1/2) P_Q`, so the dilation does not assert
a false partial-isometry theorem for raw tri. **`qto14S_dilation`** supplies
a second concrete compositional source channel with distinct phase-step
failures inside the controlled S arm. **`qto14RootTriExit_injective`** keeps
the exit arm and output value separately observable in its failure labels.

Not proved here. No failure sites are identified with one common flag;
the displayed channel's successful part alone is not an isometry.
-/
import TreeCalculusMathlib.QTreeOperatorsDilationTri
import TreeCalculusMathlib.QTreeOperatorsDilationPrimitives
import TreeCalculusMathlib.QTreeOperatorsCounterexamples
import TreeCalculusMathlib.QTreeOperatorsZeroCounterexample
import TreeCalculusMathlib.QTreeOperatorsSourceGates
import TreeCalculusMathlib.QTreeOperatorsRotExamples

namespace TreeCalculus
namespace Gat

abbrev qto14RootTriFailure := Tree ⊕ ((Tree ⊕ (Tree ⊕ Tree)) ⊕ qto14Arms Tree)

noncomputable def qto14RootTri_dilation :
    qto14Dilation (qto14Denote qto14TriRootProg) qto14RootTriFailure :=
  qto14Tri_dilation qto14Root_dilation qto14Root_dilation qto14Root_dilation

/-- **A concrete source root-tri has a full labelled isometry channel.** -/
theorem qto14RootTri_channel_isometry :
    (qto14Action (qto14Dagger (qto14Dilation_channel qto14RootTri_dilation))).comp
      (qto14Action (qto14Dilation_channel qto14RootTri_dilation)) = 1 :=
  qto14Dilation_channel_isometry qto14RootTri_dilation

theorem qto14RootTri_success :
    qto14Comp (qto14TakeSuccess Tree qto14RootTriFailure)
      (qto14Dilation_channel qto14RootTri_dilation) = qto14Denote qto14TriRootProg :=
  qto14Dilation_success qto14RootTri_dilation

/-- **Its successful component is still the exact half-norm Gram contraction.** -/
theorem qto14RootTri_success_gram :
    qto14Action (qto14Dagger (qto14Denote qto14TriRootProg)) *
      qto14Action (qto14Denote qto14TriRootProg) =
      (1 / 2 : ℂ) • qto14Action (qto14Projection qto14Q) := qto14TriRoot_gram

theorem qto14RootTri_success_not_definite :
    ¬ ∃ D, qto14Definite (qto14Denote qto14TriRootProg) D := qto14TriRoot_not_definite

def qto14RootTriEntryLabel (x : Tree) : qto14RootTriFailure := .inl x
def qto14RootTriArm0Label (x : Tree) : qto14RootTriFailure := .inr (.inl (.inl x))
def qto14RootTriArm1Label (x : Tree) : qto14RootTriFailure := .inr (.inl (.inr (.inl x)))
def qto14RootTriArm2Label (x : Tree) : qto14RootTriFailure := .inr (.inl (.inr (.inr x)))
def qto14RootTriExitLabel (i : Fin 3) (x : Tree) : qto14RootTriFailure :=
  .inr (.inr (qto14PackArms Tree (i, x)))

theorem qto14RootTriExit_injective {i j : Fin 3} {x y : Tree}
    (h : qto14RootTriExitLabel i x = qto14RootTriExitLabel j y) : i = j ∧ x = y := by
  have he := (qto14PackArms Tree).injective (Sum.inr.inj (Sum.inr.inj h))
  exact Prod.mk.inj he

theorem qto14RootTri_labels_distinct (i : Fin 3) (x y : Tree) :
    qto14RootTriEntryLabel x ≠ qto14RootTriExitLabel i y ∧
      qto14RootTriArm0Label x ≠ qto14RootTriArm1Label y ∧
      qto14RootTriArm1Label x ≠ qto14RootTriArm2Label y ∧
      qto14RootTriArm2Label x ≠ qto14RootTriExitLabel i y := by
  simp [qto14RootTriEntryLabel, qto14RootTriExitLabel, qto14RootTriArm0Label,
    qto14RootTriArm1Label, qto14RootTriArm2Label]

abbrev qto14SFailure := Tree ⊕ ((Tree ⊕ ((Tree ⊕ Tree) ⊕ Tree)) ⊕ qto14Arms Tree)

/-- A fully instantiated compositional source-controlled-S channel. -/
noncomputable def qto14S_dilation : qto14Dilation (qto14Denote qto14SProg) qto14SFailure :=
  qto14Tri_dilation (qto14Classical_dilation qto14IdProg qto14IdProg_classical)
    (qto14Dilation_seq qto14Phase_dilation qto14Phase_dilation)
    (qto14Classical_dilation qto14IdProg qto14IdProg_classical)

end Gat
end TreeCalculus
