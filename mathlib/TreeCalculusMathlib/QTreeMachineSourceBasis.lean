/-
# Local source operator equations for lossless machine frames

**qtm14Push_action** identifies fixed-left fork routing on arbitrary finite
vectors. **qtm14Rot_column**, **qtm14Rot_reverse_column** expose the retained
rot component in both directions. **qtm14Tri_dagger** and the three shape
column equations retain both entry and exit tests.

Not proved here. These independent source equations do not establish the
actual machine's whole-run denotation agreement.
-/
import TreeCalculusMathlib.QTreeMachineResidual
import TreeCalculusMathlib.QTreeOperatorsClassicalKernel
import TreeCalculusMathlib.QTreeOperatorsClosure
import TreeCalculusMathlib.QTreeOperatorsDilationTri

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

theorem qtm14Push_action (w : Tree) (v : qto14Vec Tree) :
    qto14Action (qto14PartialKernel (qto14PushPartial w)) v = v.mapDomain (Tree.fork w) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.mapDomain_add]
  | single x z => simp [qto14PartialKernel, qto14PartialColumn, qto14PushPartial]

theorem qtm14Rot_column (K : qto14Op) (u v w : Tree) :
    (qto14Rot K).column (.fork u (.fork v w)) =
      qto14Action (qto14PartialKernel (qto14PushPartial w)) (K.column (.fork u v)) := by
  change qto14Action (qto14Second K) (Finsupp.single (.fork w (.fork u v)) 1) = _
  rw [qto14Second_basis, qtm14Push_action]

theorem qtm14Rot_reverse_column (K : qto14Op) (w y : Tree) :
    (qto14Dagger (qto14Rot K)).column (.fork w y) =
      qto14Action (qto14PartialKernel (qtm14RotRestore w)) ((qto14Dagger K).column y) := by
  rw [qto14Rot, qto14Dagger_comp, qto14Second_dagger]
  change qto14Action (qto14Dagger (qto14PartialKernel qto14RotPartial))
    (((qto14Dagger K).column y).mapDomain (Tree.fork w)) = _
  rw [qtm14RotRestore, qto14PartialKernel_comp, qto14PartialKernel_reverse,
    qto14Action_comp, LinearMap.comp_apply, qtm14Push_action]

theorem qtm14Tri_dagger (A B C : qto14Op) :
    qto14Dagger (qto14Tri A B C) =
      qto14Tri (qto14Dagger A) (qto14Dagger B) (qto14Dagger C) := by
  simp only [qto14Tri, qto14Dagger_add, qto14Guard_dagger]

theorem qtm14Tri_leaf_column (A B C : qto14Op) (r : Tree) :
    (qto14Tri A B C).column (.fork .leaf r) =
      qto14Action (qto14ShapeProjection 0) (A.column (.fork .leaf r)) := by
  rw [qto14Tri_column]
  rfl

theorem qtm14Tri_stem_column (A B C : qto14Op) (t r : Tree) :
    (qto14Tri A B C).column (.fork (.stem t) r) =
      qto14Action (qto14ShapeProjection 1) (B.column (.fork (.stem t) r)) := by
  rw [qto14Tri_column]
  rfl

theorem qtm14Tri_fork_column (A B C : qto14Op) (t u r : Tree) :
    (qto14Tri A B C).column (.fork (.fork t u) r) =
      qto14Action (qto14ShapeProjection 2) (C.column (.fork (.fork t u) r)) := by
  rw [qto14Tri_column]
  rfl

end Gat
end TreeCalculus
