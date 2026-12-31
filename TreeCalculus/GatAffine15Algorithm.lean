/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# Instrumented finite traversal and checking

The evaluator returns its walk-edge visit count by structural recursion. The
checker returns the number of edge comparisons by structural recursion. Its
full edge scan is deliberate, so the charge is exactly `m`, including a failed
check. Materializing all reconstructed vertex values yields an array of size
`n`. The visit total is bounded by `n*L` for supplied paths of length at most L.

Not proved here. These counts exclude graph/path input encoding, array access,
allocation, live/peak storage and tree-calculus compilation/runtime. They are
not interchangeable with those resource measures.
-/
import TreeCalculus.GatAffine15Traversal

namespace TreeCalculus
namespace Gat

def r15AffineWalkRun {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u v : Fin n} : r15AffineWalk G u v → Bool × Nat
  | .nil _ => (false, 0)
  | .forward e p =>
      let r := r15AffineWalkRun b p
      (r15AffineXor (b e) r.1, 1 + r.2)
  | .backward e p =>
      let r := r15AffineWalkRun b p
      (r15AffineXor (b e) r.1, 1 + r.2)

theorem r15AffineWalkRun_exact {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u v : Fin n} (p : r15AffineWalk G u v) :
    r15AffineWalkRun b p = (r15AffineWalkParity b p, r15AffineWalkLength p) := by
  induction p with
  | nil v => rfl
  | forward e p ih => simp only [r15AffineWalkRun, ih, r15AffineWalkParity, r15AffineWalkLength]
  | backward e p ih => simp only [r15AffineWalkRun, ih, r15AffineWalkParity, r15AffineWalkLength]

def r15AffineTraverse {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) : List (Bool × Nat) :=
  List.ofFn fun v =>
    let r := r15AffineWalkRun b (paths v)
    (r15AffineXor seed r.1, r.2)

theorem r15AffineTraverse_values {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    ((r15AffineTraverse paths b seed).map Prod.fst).toArray =
      r15AffineReconstructTable paths b seed := by
  simp [r15AffineTraverse, r15AffineWalkRun_exact, r15AffineReconstructTable,
    Function.comp_def]
  rfl

theorem r15AffineTraverse_visits {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    ((r15AffineTraverse paths b seed).map Prod.snd).sum =
      (r15AffineTraversalWork paths).walkEdgeVisits := by
  simp [r15AffineTraverse, r15AffineWalkRun_exact, r15AffineTraversalWork, Function.comp_def]

/-- Read a materialized array. The proof is only a representation invariant. -/
def r15AffineTableAssignment {n : Nat} (table : Array Bool) (hsize : table.size = n) :
    r15AffineAssignment n :=
  fun v => table[v.val]'(by simpa only [hsize] using v.isLt)

def r15AffineReconstructedTableAssignment {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) : r15AffineAssignment n :=
  let table := r15AffineReconstructTable paths b seed
  r15AffineTableAssignment table (r15AffineReconstructTable_size paths b seed)

theorem r15AffineReconstructedTableAssignment_eq {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    r15AffineReconstructedTableAssignment paths b seed = r15AffineReconstruct paths b seed := by
  funext v
  exact r15AffineReconstructTable_get paths b seed v

/-- Full scan; the second result is incremented at each actual edge predicate. -/
def r15AffineCheckEdges {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) : List (Fin m) → Bool × Nat
  | [] => (true, 0)
  | e :: es =>
      let r := r15AffineCheckEdges G b x es
      (decide (r15AffineXor (x (G.src e)) (x (G.dst e)) = b e) && r.1, 1 + r.2)

theorem r15AffineCheckEdges_spec {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) (es : List (Fin m)) :
    ((r15AffineCheckEdges G b x es).1 = true ↔
      ∀ e ∈ es, r15AffineXor (x (G.src e)) (x (G.dst e)) = b e) ∧
      (r15AffineCheckEdges G b x es).2 = es.length := by
  induction es with
  | nil => simp [r15AffineCheckEdges]
  | cons e es ih => simp [r15AffineCheckEdges, ih.1, ih.2, Nat.add_comm]

def r15AffineCheck {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) : Bool × Nat :=
  r15AffineCheckEdges G b x (List.ofFn (fun e : Fin m => e))

theorem r15AffineCheck_exact {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) :
    ((r15AffineCheck G b x).1 = true ↔ r15AffineCompatible G b x) ∧
      (r15AffineCheck G b x).2 = m := by
  have h := r15AffineCheckEdges_spec G b x (List.ofFn (fun e : Fin m => e))
  simpa [r15AffineCheck, r15AffineCompatible] using h

theorem r15AffineTraverse_bound {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) (L : Nat)
    (hL : ∀ v, r15AffineWalkLength (paths v) ≤ L) :
    ((r15AffineTraverse paths b seed).map Prod.snd).sum ≤ n * L ∧
      (r15AffineCheck G b (r15AffineReconstructedTableAssignment paths b seed)).2 = m ∧
      (r15AffineReconstructTable paths b seed).size = n := by
  rw [r15AffineTraverse_visits]
  exact ⟨(r15AffineTraversal_bound paths L hL).1,
    (r15AffineCheck_exact _ _ _).2, r15AffineReconstructTable_size _ _ _⟩

/-- The checker's executable Boolean answer decides vanishing of this class. -/
theorem r15AffineTraverse_class_iff {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    (r15AffineCheck G b (r15AffineReconstructedTableAssignment paths b seed)).1 = true ↔
      r15AffineClass G b = r15AffineClass G (r15AffineZero m) := by
  rw [r15AffineReconstructedTableAssignment_eq, (r15AffineCheck_exact _ _ _).1,
    r15AffineClass_zero_iff_reconstruct paths b seed]

end Gat
end TreeCalculus
