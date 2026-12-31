/-
# Finite complete-register bounds extracted from locally checked executions

**qtm14RunTree_bound_mono** turns the tree's syntactic maximum into a bound
on its actual source configuration. **qtm14RunTree_return_bound** retains
the actual returned configuration as well as the internal return boundary.

Not proved here. These bounds contain complete configurations and finite
branching; they do not assume source-word equality or a matrix-power result.
The synchronized matrix induction is a separate theorem.
-/
import TreeCalculusMathlib.QTreeMachineRunTree

namespace TreeCalculus
namespace Gat

theorem qtm14RunTree_bound_mono {s : qtm14QState} {T n : Nat}
    (r : qtm14RunTree s T) (h : qtm14RunTree_bound r ≤ n) : qtm14QBound n (qtm14QState_cfg s) :=
  Nat.le_trans (qtm14RunTree_bound_source r) h

theorem qtm14RunTree_return_bound (p : qtm14TimedProg) (x : TreeCalculus.Tree) (n : Nat)
    (h : qtm14RunTree_bound (.returned p x) ≤ n) :
    qtm14QBound n (.ret (qtm14Rev (qto14Code p.prog)) x) := by
  exact Nat.le_trans (Nat.le_max_right _ _) h

end Gat
end TreeCalculus
