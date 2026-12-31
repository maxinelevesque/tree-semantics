/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# Reconstruction and cycle parity for a finite affine network

Root paths are concrete walk data, not assumed solutions. Given them, the
algorithm x(v) = seed xor parity(path(v)) constructs a candidate and checks
every edge. Its correctness is equivalent to vanishing parity on every closed
walk. A spanning tree can supply the paths, but this theorem does not assume
a tree-construction algorithm or acyclicity of the supplied paths.

The work record counts walk-edge visits, edge comparisons and assignment xor
operations separately. These are native combinatorial charges, not tree-code
steps, allocation, live memory, peak storage, or expanded output cost.

Not proved here. A spanning forest is not computed from an arbitrary graph.
The separate exhaustive solver covers graphs without supplied root paths.
-/
import TreeCalculus.GatAffine15Core

namespace TreeCalculus
namespace Gat

inductive r15AffineWalk {n m : Nat} (G : r15AffineGraph n m) :
    Fin n → Fin n → Type where
  | nil (v : Fin n) : r15AffineWalk G v v
  | forward (e : Fin m) {v : Fin n} (tail : r15AffineWalk G (G.dst e) v) :
      r15AffineWalk G (G.src e) v
  | backward (e : Fin m) {v : Fin n} (tail : r15AffineWalk G (G.src e) v) :
      r15AffineWalk G (G.dst e) v

def r15AffineWalkLength {n m : Nat} {G : r15AffineGraph n m} {u v : Fin n} :
    r15AffineWalk G u v → Nat
  | .nil _ => 0
  | .forward _ p => 1 + r15AffineWalkLength p
  | .backward _ p => 1 + r15AffineWalkLength p

def r15AffineWalkParity {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u v : Fin n} : r15AffineWalk G u v → Bool
  | .nil _ => false
  | .forward e p => r15AffineXor (b e) (r15AffineWalkParity b p)
  | .backward e p => r15AffineXor (b e) (r15AffineWalkParity b p)

def r15AffineWalkAppend {n m : Nat} {G : r15AffineGraph n m}
    {u v w : Fin n} (p : r15AffineWalk G u v) (q : r15AffineWalk G v w) :
    r15AffineWalk G u w :=
  match p with
  | .nil _ => q
  | .forward e p => .forward e (r15AffineWalkAppend p q)
  | .backward e p => .backward e (r15AffineWalkAppend p q)

theorem r15AffineWalkParity_append {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u v w : Fin n}
    (p : r15AffineWalk G u v) (q : r15AffineWalk G v w) :
    r15AffineWalkParity b (r15AffineWalkAppend p q) =
      r15AffineXor (r15AffineWalkParity b p) (r15AffineWalkParity b q) := by
  induction p with
  | nil v => simp [r15AffineWalkAppend, r15AffineWalkParity]
  | forward e p ih =>
    simp only [r15AffineWalkAppend, r15AffineWalkParity, ih]
    exact (r15AffineXor_assoc _ _ _).symm
  | backward e p ih =>
    simp only [r15AffineWalkAppend, r15AffineWalkParity, ih]
    exact (r15AffineXor_assoc _ _ _).symm

def r15AffineWalkReverse {n m : Nat} {G : r15AffineGraph n m}
    {u v : Fin n} (p : r15AffineWalk G u v) : r15AffineWalk G v u :=
  match p with
  | .nil v => .nil v
  | .forward e p => r15AffineWalkAppend (r15AffineWalkReverse p) (.backward e (.nil _))
  | .backward e p => r15AffineWalkAppend (r15AffineWalkReverse p) (.forward e (.nil _))

theorem r15AffineWalkParity_reverse {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u v : Fin n} (p : r15AffineWalk G u v) :
    r15AffineWalkParity b (r15AffineWalkReverse p) = r15AffineWalkParity b p := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    simp only [r15AffineWalkReverse, r15AffineWalkParity_append, ih,
      r15AffineWalkParity, r15AffineXor_false]
    exact r15AffineXor_comm _ _
  | backward e p ih =>
    simp only [r15AffineWalkReverse, r15AffineWalkParity_append, ih,
      r15AffineWalkParity, r15AffineXor_false]
    exact r15AffineXor_comm _ _

/-- Every compatible assignment telescopes along *undirected* walks. -/
theorem r15AffineWalkParity_of_compatible {n m : Nat} {G : r15AffineGraph n m}
    {b : r15AffineOffset m} {x : r15AffineAssignment n}
    (hx : r15AffineCompatible G b x) {u v : Fin n} (p : r15AffineWalk G u v) :
    r15AffineWalkParity b p = r15AffineXor (x u) (x v) := by
  induction p with
  | nil v => exact (r15AffineXor_self _).symm
  | @forward e v p ih =>
    change r15AffineXor (b e) (r15AffineWalkParity b p) = _
    rw [ih, ← hx e]
    cases x (G.src e) <;> cases x (G.dst e) <;> cases x v <;> rfl
  | @backward e v p ih =>
    change r15AffineXor (b e) (r15AffineWalkParity b p) = _
    rw [ih, ← hx e]
    cases x (G.src e) <;> cases x (G.dst e) <;> cases x v <;> rfl

def r15AffineReconstruct {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) : r15AffineAssignment n :=
  fun v => r15AffineXor seed (r15AffineWalkParity b (paths v))

/-- Materialize each path parity once; endpoint reads use this returned array. -/
def r15AffineReconstructTable {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) : Array Bool :=
  Array.ofFn (r15AffineReconstruct paths b seed)

theorem r15AffineReconstructTable_size {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    (r15AffineReconstructTable paths b seed).size = n := by
  simp [r15AffineReconstructTable]

theorem r15AffineReconstructTable_get {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) (v : Fin n) :
    (r15AffineReconstructTable paths b seed)[v.val]'(by
      simpa only [r15AffineReconstructTable_size] using v.isLt) =
        r15AffineReconstruct paths b seed v := by
  simp [r15AffineReconstructTable]

/-- A finite, directly decidable test of the path-produced candidate. -/
def r15AffinePathCriterion {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (b : r15AffineOffset m) : Prop :=
  ∀ e, r15AffineXor (r15AffineWalkParity b (paths (G.src e)))
      (r15AffineWalkParity b (paths (G.dst e))) = b e

theorem r15AffineReconstruct_iff {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (b : r15AffineOffset m) (seed : Bool) :
    r15AffineCompatible G b (r15AffineReconstruct paths b seed) ↔
      r15AffinePathCriterion paths b := by
  have hcancel (s a c : Bool) :
      r15AffineXor (r15AffineXor s a) (r15AffineXor s c) = r15AffineXor a c := by
    cases s <;> cases a <;> cases c <;> rfl
  simp only [r15AffineCompatible, r15AffineReconstruct, r15AffinePathCriterion, hcancel]

/-- Vanishing on cycles is sufficient because the root paths produce a witness. -/
theorem r15AffinePathCriterion_of_cycles {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m)
    (h : ∀ v (p : r15AffineWalk G v v), r15AffineWalkParity b p = false) :
    r15AffinePathCriterion paths b := by
  intro e
  have hc := h root (r15AffineWalkAppend (paths (G.src e))
    (.forward e (r15AffineWalkReverse (paths (G.dst e)))))
  simp only [r15AffineWalkParity_append, r15AffineWalkParity,
    r15AffineWalkParity_reverse] at hc
  have he := (r15AffineXor_eq_false _ _).1 hc
  rw [he]
  exact r15AffineXor_cancel _ _

theorem r15AffineCycles_iff {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (b : r15AffineOffset m) :
    (∃ x, r15AffineCompatible G b x) ↔
      ∀ v (p : r15AffineWalk G v v), r15AffineWalkParity b p = false := by
  constructor
  · rintro ⟨x, hx⟩ v p
    rw [r15AffineWalkParity_of_compatible hx p, r15AffineXor_self]
  · intro h
    exact ⟨r15AffineReconstruct paths b false,
      (r15AffineReconstruct_iff paths b false).2
        (r15AffinePathCriterion_of_cycles paths b h)⟩

/-- Quotient vanishing, the finite path check, and the computed witness agree. -/
theorem r15AffineClass_zero_iff_reconstruct {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔
      r15AffineCompatible G b (r15AffineReconstruct paths b seed) := by
  rw [r15AffineClass_zero_iff]
  constructor
  · intro hx
    exact (r15AffineReconstruct_iff paths b seed).2
      (r15AffinePathCriterion_of_cycles paths b ((r15AffineCycles_iff paths b).1 hx))
  · intro hx
    exact ⟨_, hx⟩

/-- Counts separate operations in the tabulated reconstruction/check algorithm. -/
structure r15AffineTraversalCharges where
  walkEdgeVisits : Nat
  edgeComparisons : Nat
  assignmentXors : Nat
  deriving Repr, DecidableEq

def r15AffineTraversalWork {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) : r15AffineTraversalCharges where
  walkEdgeVisits := (List.ofFn fun v => r15AffineWalkLength (paths v)).sum
  edgeComparisons := m
  assignmentXors := n

theorem r15AffineSum_bound (xs : List Nat) (L : Nat) (h : ∀ a ∈ xs, a ≤ L) :
    xs.sum ≤ xs.length * L := by
  induction xs generalizing L with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih L (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem r15AffineTraversal_bound {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (L : Nat)
    (hL : ∀ v, r15AffineWalkLength (paths v) ≤ L) :
    (r15AffineTraversalWork paths).walkEdgeVisits ≤ n * L ∧
      (r15AffineTraversalWork paths).edgeComparisons = m ∧
      (r15AffineTraversalWork paths).assignmentXors = n := by
  refine ⟨?_, rfl, rfl⟩
  change (List.ofFn fun v => r15AffineWalkLength (paths v)).sum ≤ n * L
  have h := r15AffineSum_bound (List.ofFn fun v => r15AffineWalkLength (paths v)) L (by
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 ha
    exact hL v)
  simpa only [List.length_ofFn] using h

end Gat
end TreeCalculus
