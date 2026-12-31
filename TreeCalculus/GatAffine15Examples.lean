/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# Hollow triangle, local feasibility, gauge invariance and one-edge repair

The triangle has three edges and no face. Every offset is classified by its
loop parity; even instances have exactly two assignments computed from a seed.
The odd closing-edge fixture is locally feasible but has no global witness.
Every vertex gauge preserves its obstruction, whereas toggling one actual edge
repairs it. The same ambient quotient therefore contains positive and negative
instances. A self-loop is an additional adversarial control.

Not proved here. Toggling an edge is a change of the allowed protocol, not a
coordinate relabeling or a proof of permission/payment for a capability update.
-/
import TreeCalculus.GatAffine15Traversal
import TreeCalculus.GatAffine15Search

namespace TreeCalculus
namespace Gat

theorem r15AffineFin3Cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
  rcases hv with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

def r15AffineTriangle : r15AffineGraph 3 3 where
  src := fun e => e
  dst := fun e => if e.val = 0 then 1 else if e.val = 1 then 2 else 0

def r15AffineTriple (a b c : Bool) : Fin 3 → Bool :=
  fun v => if v.val = 0 then a else if v.val = 1 then b else c

theorem r15AffineTriple_eta (x : Fin 3 → Bool) :
    r15AffineTriple (x 0) (x 1) (x 2) = x := by
  funext v
  rcases r15AffineFin3Cases v with rfl | rfl | rfl <;> rfl

def r15AffineTriangleParity (b : r15AffineOffset 3) : Bool :=
  r15AffineXor (r15AffineXor (b 0) (b 1)) (b 2)

def r15AffineTriangleReconstruct (b : r15AffineOffset 3) (seed : Bool) :
    r15AffineAssignment 3 :=
  r15AffineTriple seed (r15AffineXor seed (b 0))
    (r15AffineXor (r15AffineXor seed (b 0)) (b 1))

theorem r15AffineTriangleCompatible_iff (b : r15AffineOffset 3)
    (x : r15AffineAssignment 3) :
    r15AffineCompatible r15AffineTriangle b x ↔
      r15AffineXor (x 0) (x 1) = b 0 ∧
      r15AffineXor (x 1) (x 2) = b 1 ∧
      r15AffineXor (x 2) (x 0) = b 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h0, h1, h2⟩ e
    rcases r15AffineFin3Cases e with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

theorem r15AffineTriangleParity_of_compatible (b : r15AffineOffset 3)
    (x : r15AffineAssignment 3) (hx : r15AffineCompatible r15AffineTriangle b x) :
    r15AffineTriangleParity b = false := by
  obtain ⟨h0, h1, h2⟩ := (r15AffineTriangleCompatible_iff b x).1 hx
  unfold r15AffineTriangleParity
  rw [← h0, ← h1, ← h2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

theorem r15AffineTriangleReconstruct_iff (b : r15AffineOffset 3) (seed : Bool) :
    r15AffineCompatible r15AffineTriangle b (r15AffineTriangleReconstruct b seed) ↔
      r15AffineTriangleParity b = false := by
  rw [r15AffineTriangleCompatible_iff]
  simp only [r15AffineTriangleReconstruct, r15AffineTriple, r15AffineTriangleParity]
  cases seed <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

theorem r15AffineTriangle_exists_iff (b : r15AffineOffset 3) :
    (∃ x, r15AffineCompatible r15AffineTriangle b x) ↔
      r15AffineTriangleParity b = false := by
  constructor
  · rintro ⟨x, hx⟩
    exact r15AffineTriangleParity_of_compatible b x hx
  · intro h
    exact ⟨r15AffineTriangleReconstruct b false,
      (r15AffineTriangleReconstruct_iff b false).2 h⟩

theorem r15AffineTriangle_class_iff (b : r15AffineOffset 3) :
    r15AffineClass r15AffineTriangle b =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) ↔
      r15AffineTriangleParity b = false := by
  rw [r15AffineClass_zero_iff, r15AffineTriangle_exists_iff]

theorem r15AffineTriangleParity_add (b c : r15AffineOffset 3) :
    r15AffineTriangleParity (r15AffineAdd b c) =
      r15AffineXor (r15AffineTriangleParity b) (r15AffineTriangleParity c) := by
  simp only [r15AffineTriangleParity, r15AffineAdd]
  cases b 0 <;> cases b 1 <;> cases b 2 <;>
    cases c 0 <;> cases c 1 <;> cases c 2 <;> rfl

/-- Parity completely classifies the actual quotient classes on this graph. -/
theorem r15AffineTriangle_class_eq_iff (b c : r15AffineOffset 3) :
    r15AffineClass r15AffineTriangle b = r15AffineClass r15AffineTriangle c ↔
      r15AffineTriangleParity b = r15AffineTriangleParity c := by
  rw [r15AffineClass_eq_iff, r15AffineTriangle_exists_iff,
    r15AffineTriangleParity_add, r15AffineXor_eq_false]

theorem r15AffineTriangleReconstruct_complete (b : r15AffineOffset 3)
    (x : r15AffineAssignment 3) (hx : r15AffineCompatible r15AffineTriangle b x) :
    x = r15AffineTriangleReconstruct b (x 0) := by
  obtain ⟨h0, h1, _⟩ := (r15AffineTriangleCompatible_iff b x).1 hx
  funext v
  rcases r15AffineFin3Cases v with rfl | rfl | rfl
  · rfl
  · change x 1 = r15AffineXor (x 0) (b 0)
    rw [← h0]
    cases x 0 <;> cases x 1 <;> rfl
  · change x 2 = r15AffineXor (r15AffineXor (x 0) (b 0)) (b 1)
    rw [← h0, ← h1]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Every even-offset instance has precisely the two seeded assignments. -/
theorem r15AffineTriangle_two_solutions (b : r15AffineOffset 3)
    (hb : r15AffineTriangleParity b = false) (x : r15AffineAssignment 3) :
    r15AffineCompatible r15AffineTriangle b x ↔
      x = r15AffineTriangleReconstruct b false ∨
        x = r15AffineTriangleReconstruct b true := by
  constructor
  · intro hx
    have he := r15AffineTriangleReconstruct_complete b x hx
    cases hs : x 0 with
    | false => exact Or.inl (by simpa only [hs] using he)
    | true => exact Or.inr (by simpa only [hs] using he)
  · rintro (rfl | rfl)
    · exact (r15AffineTriangleReconstruct_iff b false).2 hb
    · exact (r15AffineTriangleReconstruct_iff b true).2 hb

theorem r15AffineTriangle_seeds_distinct (b : r15AffineOffset 3) :
    r15AffineTriangleReconstruct b false ≠ r15AffineTriangleReconstruct b true := by
  intro h
  have := congrFun h 0
  cases this

def r15AffineOdd : r15AffineOffset 3 := r15AffineTriple false false true
def r15AffineEven : r15AffineOffset 3 := r15AffineTriple true true false

theorem r15AffineOdd_no_global : ¬ ∃ x, r15AffineCompatible r15AffineTriangle r15AffineOdd x := by
  rw [r15AffineTriangle_exists_iff]
  decide

theorem r15AffineOdd_nonzero :
    r15AffineClass r15AffineTriangle r15AffineOdd ≠
      r15AffineClass r15AffineTriangle (r15AffineZero 3) := by
  intro h
  exact r15AffineOdd_no_global ((r15AffineClass_zero_iff _ _).1 h)

theorem r15AffineEven_witness (seed : Bool) :
    r15AffineCompatible r15AffineTriangle r15AffineEven
      (r15AffineTriangleReconstruct r15AffineEven seed) :=
  (r15AffineTriangleReconstruct_iff r15AffineEven seed).2 (by decide)

theorem r15AffineEven_zero :
    r15AffineClass r15AffineTriangle r15AffineEven =
      r15AffineClass r15AffineTriangle (r15AffineZero 3) :=
  (r15AffineClass_zero_iff _ _).2 ⟨_, r15AffineEven_witness false⟩

theorem r15AffineOdd_all_local_fibers (e : Fin 3) (bit : Bool) :
    (∃ t, r15AffineXor bit t = r15AffineOdd e) ∧
      (∃ s, r15AffineXor s bit = r15AffineOdd e) :=
  r15AffineLocalFibers _ _

theorem r15AffineTriangleParity_gauge (a : r15AffineAssignment 3)
    (b : r15AffineOffset 3) :
    r15AffineTriangleParity (r15AffineGauge r15AffineTriangle a b) =
      r15AffineTriangleParity b := by
  change r15AffineXor
    (r15AffineXor
      (r15AffineXor (b 0) (r15AffineXor (a 0) (a 1)))
      (r15AffineXor (b 1) (r15AffineXor (a 1) (a 2))))
    (r15AffineXor (b 2) (r15AffineXor (a 2) (a 0))) =
      r15AffineXor (r15AffineXor (b 0) (b 1)) (b 2)
  cases a 0 <;> cases a 1 <;> cases a 2 <;>
    cases b 0 <;> cases b 1 <;> cases b 2 <;> rfl

theorem r15AffineOdd_gauge_no_repair (a : r15AffineAssignment 3) :
    ¬ ∃ x, r15AffineCompatible r15AffineTriangle
      (r15AffineGauge r15AffineTriangle a r15AffineOdd) x := by
  rw [r15AffineTriangle_exists_iff, r15AffineTriangleParity_gauge]
  decide

def r15AffineToggleEdge {m : Nat} (b : r15AffineOffset m) (e : Fin m) :
    r15AffineOffset m := fun f => if f = e then !(b f) else b f

theorem r15AffineToggleEdge_other {m : Nat} (b : r15AffineOffset m)
    (e f : Fin m) (h : f ≠ e) : r15AffineToggleEdge b e f = b f := by
  simp [r15AffineToggleEdge, h]

theorem r15AffineTriangleParity_toggle (b : r15AffineOffset 3) (e : Fin 3) :
    r15AffineTriangleParity (r15AffineToggleEdge b e) = !(r15AffineTriangleParity b) := by
  rcases r15AffineFin3Cases e with rfl | rfl | rfl <;>
    simp only [r15AffineTriangleParity, r15AffineToggleEdge] <;>
    cases b 0 <;> cases b 1 <;> cases b 2 <;> decide

/-- Any one edge can repair odd triangle parity; all other edges are retained. -/
theorem r15AffineOdd_one_edge_repair (e : Fin 3) (seed : Bool) :
    r15AffineCompatible r15AffineTriangle (r15AffineToggleEdge r15AffineOdd e)
      (r15AffineTriangleReconstruct (r15AffineToggleEdge r15AffineOdd e) seed) := by
  apply (r15AffineTriangleReconstruct_iff _ _).2
  rw [r15AffineTriangleParity_toggle]
  decide

/-- Actual finite solver outputs, with function outputs tabulated for comparison. -/
theorem r15AffineSolver_examples :
    r15AffineSolve r15AffineTriangle r15AffineOdd = none ∧
      (r15AffineSolve r15AffineTriangle r15AffineEven).map (fun x => Array.ofFn x) =
        some #[false, true, false] := by
  constructor
  · exact (r15AffineSolve_none_iff _ _).2 r15AffineOdd_no_global
  · decide +kernel

def r15AffineLoop : r15AffineGraph 1 1 where
  src := fun _ => 0
  dst := fun _ => 0

/-- Local endpoint occurrences cannot be identified for a flipped self-loop. -/
theorem r15AffineLoop_obstructed :
    ¬ ∃ x, r15AffineCompatible r15AffineLoop (fun _ => true) x := by
  rintro ⟨x, hx⟩
  have h := hx 0
  change r15AffineXor (x 0) (x 0) = true at h
  simp at h

end Gat
end TreeCalculus
