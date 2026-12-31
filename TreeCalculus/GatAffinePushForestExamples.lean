/-
# Controls for the all-component forest decision

Every control runs the one total function `r15AffinePushSolveRaw`; nothing is
special-cased. The mixed graph has a triangle, a self-loop, an edge and an
isolated vertex. Changing only the loop offset turns the nonconstant table
answer into an actual odd walk around the loop, while the triangle, edge and
isolated vertex are unchanged: the same graph and ambient quotient contain
both instance classes. The empty graph, isolated vertices, conflicting
parallel edges and the accepted triangle fixtures are included. Malformed or
wrong raw answers are rejected by the independent checker.

Exact outputs are kernel evaluations of the actual functions. They do not
charge functional-table probes or any encoded execution.
-/
import TreeCalculus.GatAffinePushForest
import TreeCalculus.GatAffine15Examples

namespace TreeCalculus
namespace Gat

/-- Triangle 0→1→2→0, loop 3→3, edge 4→5, isolated vertex 6. -/
def r15AffinePushMixed : r15AffineGraph 7 5 where
  src := fun e => if e.val = 0 then 0 else if e.val = 1 then 1 else
    if e.val = 2 then 2 else if e.val = 3 then 3 else 4
  dst := fun e => if e.val = 0 then 1 else if e.val = 1 then 2 else
    if e.val = 2 then 0 else if e.val = 3 then 3 else 5

def r15AffinePushOffset5 (a b c d e : Bool) : r15AffineOffset 5 :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else
    if i.val = 2 then c else if i.val = 3 then d else e

/-- Even triangle, even loop, odd edge: compatible and nonconstant. -/
def r15AffinePushMixedEven : r15AffineOffset 5 := r15AffinePushOffset5 true true false false true

/-- Only the loop offset differs: one obstructed component. -/
def r15AffinePushMixedOdd : r15AffineOffset 5 := r15AffinePushOffset5 true true false true true

theorem r15AffinePushMixed_labels :
    Array.ofFn (r15AffinePushLabel r15AffinePushMixed) = #[0, 0, 0, 3, 4, 4, 6] := by
  decide +kernel

theorem r15AffinePushMixed_even :
    r15AffinePushSolveRaw r15AffinePushMixed r15AffinePushMixedEven =
      .table #[false, true, false, false, false, true, false] := by
  decide +kernel

theorem r15AffinePushMixed_odd :
    r15AffinePushSolveRaw r15AffinePushMixed r15AffinePushMixedOdd = .oddWalk 3 [(3, true)] := by
  decide +kernel

theorem r15AffinePushMixed_classes :
    r15AffineClass r15AffinePushMixed r15AffinePushMixedEven =
        r15AffineClass r15AffinePushMixed (r15AffineZero 5) ∧
      r15AffineClass r15AffinePushMixed r15AffinePushMixedOdd ≠
        r15AffineClass r15AffinePushMixed (r15AffineZero 5) := by
  constructor
  · apply (r15AffinePushSolveRaw_tag_iff _ _).1
    simp only [r15AffinePushMixed_even, r15AffinePushRawTag]
  · intro h
    have ht := (r15AffinePushSolveRaw_tag_iff _ _).2 h
    simp [r15AffinePushMixed_odd, r15AffinePushRawTag] at ht

/-- Wrong or malformed raw answers are refused by the same checker. -/
theorem r15AffinePushMixed_rejections :
    r15AffinePushCheckRaw r15AffinePushMixed r15AffinePushMixedOdd
        (.table #[false, true, false, false, false, true, false]) = false ∧
      r15AffinePushCheckRaw r15AffinePushMixed r15AffinePushMixedEven
        (.table #[false, true]) = false ∧
      r15AffinePushCheckRaw r15AffinePushMixed r15AffinePushMixedOdd (.oddWalk 3 []) = false ∧
      r15AffinePushCheckRaw r15AffinePushMixed r15AffinePushMixedOdd
        (.oddWalk 0 [(3, true)]) = false ∧
      r15AffinePushCheckRaw r15AffinePushMixed r15AffinePushMixedEven
        (.oddWalk 3 [(3, true)]) = false := by
  decide +kernel

/-- Two parallel edges with different offsets: the walk uses both, once reversed. -/
def r15AffinePushParallel : r15AffineGraph 2 2 where
  src := fun _ => 0
  dst := fun _ => 1

def r15AffinePushParallelOffset : r15AffineOffset 2 := fun e => decide (e.val = 1)

theorem r15AffinePushParallel_odd :
    r15AffinePushSolveRaw r15AffinePushParallel r15AffinePushParallelOffset =
      .oddWalk 0 [(1, true), (0, false)] := by
  decide +kernel

def r15AffinePushEmptyGraph : r15AffineGraph 0 0 where
  src := Fin.elim0
  dst := Fin.elim0

/-- The empty graph is decided by the same function, without a fallback. -/
theorem r15AffinePushEmpty_example :
    r15AffinePushSolveRaw r15AffinePushEmptyGraph (r15AffineZero 0) = .table #[] := by
  decide +kernel

def r15AffinePushIsolated : r15AffineGraph 3 0 where
  src := Fin.elim0
  dst := Fin.elim0

theorem r15AffinePushIsolated_example :
    Array.ofFn (r15AffinePushLabel r15AffinePushIsolated) = #[0, 1, 2] ∧
      r15AffinePushSolveRaw r15AffinePushIsolated (r15AffineZero 0) =
        .table #[false, false, false] := by
  decide +kernel

/-- The accepted triangle fixtures: a nonconstant assignment and the odd triangle walk. -/
theorem r15AffinePushTriangle_examples :
    r15AffinePushSolveRaw r15AffineTriangle r15AffineEven = .table #[false, true, false] ∧
      r15AffinePushSolveRaw r15AffineTriangle r15AffineOdd =
        .oddWalk 0 [(0, true), (1, true), (2, true)] := by
  decide +kernel

end Gat
end TreeCalculus
