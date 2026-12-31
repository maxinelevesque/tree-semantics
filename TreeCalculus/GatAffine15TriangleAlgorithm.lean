/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# The triangle reconstruction is an actual bounded traversal

The displayed two-edge spanning tree supplies paths of lengths 0, 1, 2.
The instrumented traversal therefore visits exactly three tree edges in total;
the full check makes exactly three edge comparisons. These charges remain
separate from allocation, array access, input/output encoding and tree runtime.
-/
import TreeCalculus.GatAffine15Algorithm
import TreeCalculus.GatAffine15Examples

namespace TreeCalculus
namespace Gat

/-- The spanning tree consists of edges AB and BC; CA is checked afterward. -/
def r15AffineTrianglePaths (v : Fin 3) : r15AffineWalk r15AffineTriangle 0 v :=
  if h0 : v = 0 then by
    subst v
    exact .nil 0
  else if h1 : v = 1 then by
    subst v
    exact .forward 0 (.nil 1)
  else by
    have h2 : v = 2 := by
      rcases r15AffineFin3Cases v with h | h | h
      · exact False.elim (h0 h)
      · exact False.elim (h1 h)
      · exact h
    subst v
    exact .forward 0 (.forward 1 (.nil 2))

theorem r15AffineTrianglePaths_bound (v : Fin 3) :
    r15AffineWalkLength (r15AffineTrianglePaths v) ≤ 2 := by
  rcases r15AffineFin3Cases v with rfl | rfl | rfl <;> decide

theorem r15AffineTrianglePaths_exact :
    r15AffineTraversalWork r15AffineTrianglePaths = ⟨3, 3, 3⟩ := by
  decide

theorem r15AffineTrianglePaths_reconstruct (b : r15AffineOffset 3) (seed : Bool) :
    r15AffineReconstruct r15AffineTrianglePaths b seed =
      r15AffineTriangleReconstruct b seed := by
  funext v
  rcases r15AffineFin3Cases v with rfl | rfl | rfl
  · exact r15AffineXor_false seed
  · change r15AffineXor seed (r15AffineXor (b 0) false) = r15AffineXor seed (b 0)
    rw [r15AffineXor_false]
  · change r15AffineXor seed (r15AffineXor (b 0) (r15AffineXor (b 1) false)) =
      r15AffineXor (r15AffineXor seed (b 0)) (b 1)
    simpa only [r15AffineXor_false] using (r15AffineXor_assoc seed (b 0) (b 1)).symm

/-- Measured algorithms on both the positive and adversarial input instances. -/
theorem r15AffineTriangleTraversal_examples :
    r15AffineReconstructTable r15AffineTrianglePaths r15AffineEven false =
      #[false, true, false] ∧
    r15AffineCheck r15AffineTriangle r15AffineEven
      (r15AffineReconstruct r15AffineTrianglePaths r15AffineEven false) = (true, 3) ∧
    r15AffineCheck r15AffineTriangle r15AffineOdd
      (r15AffineReconstruct r15AffineTrianglePaths r15AffineOdd false) = (false, 3) ∧
    ((r15AffineTraverse r15AffineTrianglePaths r15AffineEven false).map Prod.snd).sum = 3 := by
  decide +kernel

end Gat
end TreeCalculus
