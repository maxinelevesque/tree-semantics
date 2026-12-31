/-
# The actual controlled quantum step advances rather than squaring to identity

**qtm14QuantumStep_two** follows two real ordinary transitions of stem;stem
in the complete finite quantum register. **qtm14QuantumStep_notInvolutive**
proves Ustep^2 is not the identity matrix, using those distinct configurations.
This witnesses advancement for the actual controlled matrix, as well as
the separately established classical parked permutation.

Not proved here. This two-step witness is not a whole-program denotation
or an unbounded halting-probability theorem. It does not use a completion
which replaces each machine edge by a two-cycle.
-/
import TreeCalculusMathlib.QTreeMachineTypedActual

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

def qtm14TStemSeq : qtm14TimedProg := qtm14TimedSeq qtm14TStem qtm14TStem

def qtm14AdvStart : qtm14QState := qtm14QCall false qtm14TStemSeq (.done qtm14TStemSeq) .leaf

def qtm14AdvMiddle : qtm14QState :=
  qtm14QCall false qtm14TStem (.seqA false qtm14TStem qtm14TStem (.done qtm14TStemSeq)) .leaf

def qtm14AdvSecond : qtm14QState :=
  qtm14QDone false qtm14TStem (.seqA false qtm14TStem qtm14TStem (.done qtm14TStemSeq)) (.stem .leaf)

theorem qtm14AdvStart_bound : qtm14QBound 256 (qtm14QState_cfg qtm14AdvStart) := by decide
theorem qtm14AdvMiddle_bound : qtm14QBound 256 (qtm14QState_cfg qtm14AdvMiddle) := by decide
theorem qtm14AdvSecond_bound : qtm14QBound 256 (qtm14QState_cfg qtm14AdvSecond) := by decide

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14AdvancingIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14AdvStartPoint := qtm14QState_point 256 3 qtm14AdvStart qtm14AdvStart_bound
def qtm14AdvMiddlePoint := qtm14QState_point 256 3 qtm14AdvMiddle qtm14AdvMiddle_bound
def qtm14AdvSecondPoint := qtm14QState_point 256 3 qtm14AdvSecond qtm14AdvSecond_bound

theorem qtm14Adv_distinct : qtm14AdvSecondPoint ≠ qtm14AdvStartPoint := by
  intro h
  cases h

theorem qtm14QuantumStep_two :
    ((qtm14QuantumStep 256 3 (by decide)) ^ 2).mulVec (Pi.single qtm14AdvStartPoint 1) =
      Pi.single qtm14AdvSecondPoint 1 := by
  have h0 : (qtm14QuantumStep 256 3 (by decide)).mulVec (Pi.single qtm14AdvStartPoint 1) =
      Pi.single qtm14AdvMiddlePoint 1 := qtm14QEdgePlain_matrix 256 3 (by decide)
    (qtm14QEdge.seqF qtm14TStem qtm14TStem .leaf (.done qtm14TStemSeq)) (by qtm14_plain)
    qtm14AdvStart_bound qtm14AdvMiddle_bound
  have h1 : (qtm14QuantumStep 256 3 (by decide)).mulVec (Pi.single qtm14AdvMiddlePoint 1) =
      Pi.single qtm14AdvSecondPoint 1 := qtm14QEdgePlain_matrix 256 3 (by decide)
    (qtm14QEdge.stemF (.seqA false qtm14TStem qtm14TStem (.done qtm14TStemSeq)) .leaf) (by qtm14_plain)
    qtm14AdvMiddle_bound qtm14AdvSecond_bound
  simp only [qtm14AdvStartPoint, qtm14AdvMiddlePoint, qtm14AdvSecondPoint,
    qtm14AdvStart, qtm14AdvMiddle, qtm14AdvSecond, qtm14TStemSeq] at h0 h1 ⊢
  rw [pow_two, ← Matrix.mulVec_mulVec, h0, h1]

theorem qtm14QuantumStep_notInvolutive : (qtm14QuantumStep 256 3 (by decide)) ^ 2 ≠ 1 := by
  intro h
  have hv := congrArg (fun A => A.mulVec (Pi.single qtm14AdvStartPoint (1 : ℂ))) h
  rw [qtm14QuantumStep_two, Matrix.one_mulVec] at hv
  have hc := congrArg (fun v => v qtm14AdvSecondPoint) hv
  simp [Pi.single_apply, qtm14Adv_distinct, Ne.symm qtm14Adv_distinct] at hc

end

end Gat
end TreeCalculus
