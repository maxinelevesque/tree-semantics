/-
UNCOMPILED N2 continuation. The current connected-component checkpoint.

The algorithm consumes graph data, a root and offsets. Its additional proof
parameter is connectivity, not supplied paths or compatibility. Computed
saturation paths instantiate the original reconstruction/defect dichotomy.
The result stores an assignment OR a concrete closed walk, with correctness
proved separately. No target correctness field implements the algorithm.

Not proved here: a wrapper choosing all components for arbitrary graphs, an
empty-graph decision wrapper, or a total cost theorem charging functional-table
lookup, path copying, encoding, allocation and storage. The root scan theorem
counts actual edge inspections only, not a constant-time table implementation.
-/
import TreeCalculus.GatAffine15ForestRoot

namespace TreeCalculus
namespace Gat

inductive r15AffineDecisionResult {n m : Nat} (G : r15AffineGraph n m) where
  | assignment (x : r15AffineAssignment n)
  | oddCycle (root : Fin n) (walk : r15AffineWalk G root root)

def r15AffineDecisionCorrect {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) : r15AffineDecisionResult G → Prop
  | .assignment x => r15AffineCompatible G b x
  | .oddCycle _ p => r15AffineWalkParity b p = true

def r15AffineDecisionConnected {n m : Nat} (G : r15AffineGraph n m) (root : Fin n)
    (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) (b : r15AffineOffset m) :
    r15AffineDecisionResult G :=
  let paths := r15AffineForestConnectedPaths G root hconn
  match r15AffineFindDefect paths b with
  | none => .assignment (r15AffineReconstruct paths b false)
  | some e => .oddCycle root (r15AffineFundamentalCycle paths e)

theorem r15AffineDecisionConnected_correct {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) (b : r15AffineOffset m) :
    r15AffineDecisionCorrect b (r15AffineDecisionConnected G root hconn b) := by
  cases hd : r15AffineFindDefect (r15AffineForestConnectedPaths G root hconn) b with
  | none =>
    have hc := (r15AffineFindDefect_none_iff _ _).1 hd
    simpa [r15AffineDecisionConnected, hd, r15AffineDecisionCorrect] using
      (r15AffineReconstruct_iff _ b false).2 hc
  | some e =>
    simpa [r15AffineDecisionConnected, hd, r15AffineDecisionCorrect] using
      (r15AffineFindDefect_sound _ _ e hd).1

theorem r15AffineDecisionOdd_impossible {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) (root : Fin n) (p : r15AffineWalk G root root)
    (hp : r15AffineWalkParity b p = true) : ¬ ∃ x, r15AffineCompatible G b x := by
  rintro ⟨x, hx⟩
  have h := r15AffineWalkParity_of_compatible hx p
  rw [r15AffineXor_self, hp] at h
  cases h

theorem r15AffineDecisionConnected_class_iff {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) (b : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔
      ∃ x, r15AffineDecisionConnected G root hconn b = .assignment x := by
  have hc := r15AffineDecisionConnected_correct G root hconn b
  rw [r15AffineClass_zero_iff]
  cases hd : r15AffineDecisionConnected G root hconn b with
  | assignment x =>
    have hx : r15AffineCompatible G b x := by simpa [hd, r15AffineDecisionCorrect] using hc
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨x, hx⟩⟩
  | oddCycle r p =>
    have hp : r15AffineWalkParity b p = true := by
      simpa [hd, r15AffineDecisionCorrect] using hc
    constructor
    · intro hx
      exact False.elim (r15AffineDecisionOdd_impossible b r p hp hx)
    · rintro ⟨x, h⟩
      cases h

theorem r15AffineDecisionConnected_defect_bound {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) (e : Fin m) :
    r15AffineWalkLength
      (r15AffineFundamentalCycle (r15AffineForestConnectedPaths G root hconn) e) ≤
        2 * (n - 1) + 1 :=
  r15AffineFundamentalCycle_bound _ _ (r15AffineForestConnectedPaths_bound G root hconn) e

end Gat
end TreeCalculus
