/-
# Every ordinary typed edge preserves its independent source residual

**qtm14QOutcome_call**, **qtm14QOutcome_done** expose the remaining source
action at the two physical control modes. **qtm14QEdgePlain_residual**
proves conservation across all ordinary lossless control and Bw edges,
using actual source operator equations and both tri exit filters.

Not proved here. The two-branch root conservation, phase conservation,
undefined-edge failures and full synchronized matrix induction are separate.
-/
import TreeCalculusMathlib.QTreeMachineTypedActual
import TreeCalculusMathlib.QTreeMachineSourceBasis

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

@[simp] theorem qtm14QOutcome_call (b : Bool) (p : qtm14TimedProg)
    (k : qtm14QContext b p) (v : Tree) :
    qtm14QState_outcome (qtm14QCall b p k v) =
      qto14Action (qtm14QContext_kernel k) ((qtm14ExecDenote b p.prog).column v) := by
  simp [qtm14QState_outcome, qtm14QCall, qtm14Residual, qto14Comp]

@[simp] theorem qtm14QOutcome_done (b : Bool) (p : qtm14TimedProg)
    (k : qtm14QContext b p) (v : Tree) :
    qtm14QState_outcome (qtm14QDone b p k v) = (qtm14QContext_kernel k).column v := by
  cases b <;> rfl

@[simp] theorem qtm14Comp_column (K L : qto14Op) (x : Tree) :
    (qto14Comp K L).column x = qto14Action K (L.column x) := rfl

@[simp] theorem qtm14Identity_column (x : Tree) :
    (qto14Identity Tree).column x = Finsupp.single x 1 := rfl

@[simp] theorem qtm14Partial_column (f : qto14Partial Tree Tree) (x : Tree) :
    (qto14PartialKernel f).column x = qto14PartialColumn f.forward x := rfl

set_option maxHeartbeats 600000 in
theorem qtm14QEdgePlain_residual {s t : qtm14QState} {a : ℂ}
    (h : qtm14QEdge s t a) (hp : qtm14QEdgePlain h) :
    qtm14QState_outcome s = qtm14QState_outcome t := by
  cases h
  all_goals try (simp only [qtm14QEdgePlain_root, qtm14QEdgePlain_phase] at hp)
  all_goals try (cases ‹Bool›)
  all_goals simp only [qtm14QOutcome_call, qtm14QOutcome_done]
  all_goals simp [
    qtm14QContext_kernel, qtm14ExecDenote,
    qtm14TimedBody, qtm14TimedBack, qtm14TimedRot, qtm14TimedSeq, qtm14TimedTri,
    qtm14TStem, qtm14TPush, qto14RotProg, qto14SeqProg, qto14TriProg,
    qto14Denote, qto14BodyDenote, qto14Dagger_comp, qtm14Tri_dagger,
    qtm14Rot_column, qtm14Rot_reverse_column,
    qtm14Tri_leaf_column, qtm14Tri_stem_column, qtm14Tri_fork_column,
    qtm14Comp_column, qtm14Identity_column, qtm14Partial_column,
    qto14Action_comp, LinearMap.comp_apply, qto14Identity_action,
    ← qto14PartialKernel_reverse,
    qto14PartialColumn, qto14Partial_reverse,
    qto14StemPartial, qto14PushPartial,
    qtm14RotRestore_forward,
    qto14ShapeProjection, qto14Projection_column, qto14Shape]

end Gat
end TreeCalculus
