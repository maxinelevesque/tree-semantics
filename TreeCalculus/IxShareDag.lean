/-
# A shared binary input and its explicit heap scans

`wide n` is a full binary tree of depth n+1. `dagStore n` stores it with
n+4 cells, alongside the common copying function. **`dag_value`** identifies
its root n+3 with that expanded input, and **`wide_size`** computes its size
as 2^(n+2)-1. `dag_read_low` and `dag_find_absent` compute actual linear
address reads and descriptor scans for this family, retaining their charges.

Not proved here. These are preencoded inputs; constructing or serializing
them is not free in the round-15 model. A full copying application and its
charged evaluator counts are established separately. No claim is made about
the physical layout or elapsed runtime of Lean's list implementation.
-/
import TreeCalculus.IxShareFamilies

namespace TreeCalculus.Ix.Share

/-- The exponentially expanded binary value represented by the shared root. -/
def wide : Nat → Tree
  | 0 => .fork .leaf .leaf
  | n + 1 => .fork (wide n) (wide n)

/-- Three cells for S leaf leaf, then one shared fork at every binary level. -/
def dagStore : Nat → Tree.r15HeapStore
  | 0 => [.fork 0 0, .fork 1 0, .stem 0, .leaf]
  | n + 1 => .fork (n + 3) (n + 3) :: dagStore n

theorem dag_length (n : Nat) : (dagStore n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [dagStore, ih]

theorem wide_size (n : Nat) : (wide n).size + 1 = 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [wide, Tree.size]
    rw [Nat.pow_succ]
    omega

/-- Expansion of the shared input is exponential, without changing the source program. -/
theorem dag_value (n : Nat) : Tree.r15HeapExpand (dagStore n) (n + 3) = some (wide n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dagStore]
    have h := Tree.r15HeapExpand_new (dagStore n) (.fork (n + 3) (n + 3))
    rw [dag_length] at h
    simpa [Tree.r15HeapCell_value, wide, ih] using h

/-- The copying function stays at address two under every extension. -/
theorem dag_function (n : Nat) : Tree.r15HeapExpand (dagStore n) 2 = some copyFunction := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (Tree.r15HeapExpand_old (dagStore n) _ (by rw [dag_length]; omega)).trans ih

/-- Triangular cost accumulator, kept integral without division. -/
def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n

theorem tri_double (n : Nat) : 2 * tri n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tri, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega

/-- Reading a low fixed address pays for every intervening list row. -/
theorem dag_read_low (n a : Nat) (ha : a < 3) :
    Tree.r15HeapRead (dagStore n) a =
      ((Tree.r15HeapRead (dagStore 0) a).1,
        tri n + n * (a + 7) + (Tree.r15HeapRead (dagStore 0) a).2) := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    have hn : a ≠ (dagStore n).length := by rw [dag_length]; omega
    have hc : Tree.r15HeapRead (dagStore (n + 1)) a =
        if a = (dagStore n).length then
          (some (.fork (n + 3) (n + 3)), (dagStore n).length + a + 3)
        else ((Tree.r15HeapRead (dagStore n) a).1,
          (dagStore n).length + a + 3 + (Tree.r15HeapRead (dagStore n) a).2) := rfl
    rw [hc, ite_eq_right hn, ih, dag_length]
    simp only [tri]
    simp only [Nat.add_mul, Nat.one_mul]
    congr 1
    omega

/-- The current wide root is at the head of the store. -/
theorem dag_read_root (n : Nat) :
    (Tree.r15HeapRead (dagStore n) (n + 3)).2 = 2 * n + 9 := by
  cases n with
  | zero => rfl
  | succ n => simp [dagStore, Tree.r15HeapRead, dag_length] <;> omega

/-- Exact cost of scanning this store when the descriptor is absent. -/
def dagScan (n words : Nat) : Nat :=
  (n + 4) * (words + 3) + n * n + 12 * n + 17 + tri n

/-- A descriptor excluded from all cells of this particular family. -/
def DagAbsent (c : Tree.r15HeapCell) : Prop :=
  c ≠ .leaf ∧ c ≠ .stem 0 ∧ c ≠ .fork 1 0 ∧ c ≠ .fork 0 0 ∧
    ∀ k, c ≠ .fork (k + 3) (k + 3)

/-- The scan formula is derived from the allocator's actual descriptor comparisons. -/
theorem dag_find_absent (n : Nat) (c : Tree.r15HeapCell) (hc : DagAbsent c) :
    Tree.r15HeapFindCell (dagStore n) c = (none, dagScan n (Tree.r15HeapCell_words c)) := by
  induction n with
  | zero =>
    simp [dagStore, Tree.r15HeapFindCell, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
      Tree.r15HeapCell_words, dagScan, tri]
    omega
  | succ n ih =>
    simp only [dagStore, Tree.r15HeapFindCell, ite_eq_right (hc.2.2.2.2 n),
      ih, dag_length, Tree.r15HeapCell_words]
    congr 1
    simp only [dagScan, tri, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

end TreeCalculus.Ix.Share
