/-
UNCOMPILED continuation controls. Root discovery handles loops, parallel edges
and disconnected components. The empty control explicitly uses the existing
total solver; no new empty-graph component wrapper is claimed.
-/
import TreeCalculus.GatAffine15DecisionConnected
import TreeCalculus.GatAffine15Examples

namespace TreeCalculus
namespace Gat

def r15AffineForestDisconnected : r15AffineGraph 4 2 where
  src := fun e => if e.val = 0 then 0 else 2
  dst := fun e => if e.val = 0 then 1 else 2

def r15AffineForestVisited {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) : Array Bool :=
  Array.ofFn fun v => ((r15AffineForestRoot G root).1 v).isSome

theorem r15AffineForestDisconnected_examples :
    r15AffineForestVisited r15AffineForestDisconnected 0 = #[true, true, false, false] ∧
    r15AffineForestVisited r15AffineForestDisconnected 2 = #[false, false, true, false] ∧
    r15AffineForestVisited r15AffineForestDisconnected 3 = #[false, false, false, true] := by
  decide +kernel

def r15AffineForestParallel : r15AffineGraph 2 2 where
  src := fun _ => 0
  dst := fun _ => 1

theorem r15AffineForestParallel_example :
    r15AffineForestVisited r15AffineForestParallel 0 = #[true, true] ∧
      (r15AffineForestRoot r15AffineForestParallel 0).2 = 1 := by decide +kernel

theorem r15AffineForestLoop_example :
    r15AffineForestVisited r15AffineLoop 0 = #[true] ∧
      (r15AffineForestRoot r15AffineLoop 0).2 = 0 := by decide +kernel

def r15AffineForestEmpty : r15AffineGraph 0 0 where
  src := Fin.elim0
  dst := Fin.elim0

theorem r15AffineForestEmpty_fallback :
    (r15AffineSolve r15AffineForestEmpty (r15AffineZero 0)).map (fun x => Array.ofFn x) =
      some #[] := by decide +kernel

theorem r15AffineForestTriangle_connected (v : Fin 3) :
    Nonempty (r15AffineWalk r15AffineTriangle 0 v) := by
  apply (r15AffineForestRoot_reachable r15AffineTriangle 0 v).1
  have h : ∀ v : Fin 3, ((r15AffineForestRoot r15AffineTriangle 0).1 v).isSome = true := by
    decide +kernel
  exact h v

def r15AffineDecisionTag {n m : Nat} {G : r15AffineGraph n m} :
    r15AffineDecisionResult G → Bool
  | .assignment _ => true
  | .oddCycle _ _ => false

theorem r15AffineDecisionTriangle_examples :
    r15AffineDecisionTag (r15AffineDecisionConnected r15AffineTriangle 0
      r15AffineForestTriangle_connected r15AffineEven) = true ∧
    r15AffineDecisionTag (r15AffineDecisionConnected r15AffineTriangle 0
      r15AffineForestTriangle_connected r15AffineOdd) = false := by decide +kernel

end Gat
end TreeCalculus
