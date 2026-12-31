/-
# Primitive equations and trace events for the shared-input execution

`heapState` exposes all four actual machine fields. `heapReadEvent`,
`heapPushEvent`, `heapMemoEvent`, `heapRecordEvent`, and `heapReturnEvent`
are the events emitted by the existing charged routines. **`dag_intern_stem`**
and **`dag_intern_fork`** compute the actual fresh allocator results.
The read lemmas retain the full linear traversal charges.

Not proved here. Primitive equations are not a complete application run or
an end-to-end resource bound; the next modules compose them into that run.
-/
import TreeCalculus.IxShareDag

namespace TreeCalculus.Ix.Share

/-- A machine with its incoming memo, ghost trace, and dispatch count visible. -/
def heapState (H : Tree.r15HeapStore) (M : Tree.r15HeapMemo)
    (tr : Tree.r15HeapTrace) (d : Nat) : Tree.r15HeapMachine :=
  { store := H, memo := M, traceRev := tr, dispatches := d }

def heapReadEvent (H : Tree.r15HeapStore) (a : Nat) (c : Tree.r15HeapCell) : Tree.r15HeapEvent :=
  { steps := (Tree.r15HeapRead H a).2, workspace := a + Tree.r15HeapCell_words c + 2 }

def heapPushEvent (a b : Nat) : Tree.r15HeapEvent :=
  { steps := Tree.r15HeapFrame_words a b, allocated := Tree.r15HeapFrame_words a b,
    retained := Tree.r15HeapFrame_words a b }

def heapMemoEvent (M : Tree.r15HeapMemo) (a b : Nat) : Tree.r15HeapEvent :=
  { steps := (Tree.r15HeapMemoRead M ⟨a, b⟩).2, workspace := Tree.r15HeapKey_words ⟨a, b⟩ + 2 }

def heapRecordEvent (a b r d : Nat) : Tree.r15HeapEvent :=
  let words := Tree.r15HeapKey_words ⟨a, b⟩ + r + 2
  { steps := words + d, allocated := words, retained := words, workspace := words + 2 }

def heapReturnEvent (a b r : Nat) : Tree.r15HeapEvent :=
  { steps := Tree.r15HeapFrame_words a b + r + 1, released := Tree.r15HeapFrame_words a b }

def heapHoldEvent (a : Nat) : Tree.r15HeapEvent :=
  { steps := a + 2, allocated := a + 1, retained := a + 1 }

def heapDropEvent (a : Nat) : Tree.r15HeapEvent :=
  { steps := a + 2, released := a + 1 }

theorem heap_map_result {α β : Type} (f : α → β) (m : Tree.r15HeapM α)
    (S : Tree.r15HeapMachine) :
    (f <$> m) S = (m S).map (fun q => (f q.1, q.2)) := by
  change (m S).bind (fun q => some (f q.1, q.2)) =
    (m S).map (fun q => (f q.1, q.2))
  cases m S <;> rfl

theorem dag_read_zero (n : Nat) :
    Tree.r15HeapRead (dagStore n) 0 = (some .leaf, tri n + 7 * n + 18) := by
  have h := dag_read_low n 0 (by decide)
  change Tree.r15HeapRead (dagStore n) 0 = (some .leaf, tri n + n * 7 + 18) at h
  simpa only [Nat.mul_comm] using h

theorem dag_read_one (n : Nat) :
    Tree.r15HeapRead (dagStore n) 1 = (some (.stem 0), tri n + 8 * n + 18) := by
  have h := dag_read_low n 1 (by decide)
  change Tree.r15HeapRead (dagStore n) 1 = (some (.stem 0), tri n + n * 8 + 18) at h
  simpa only [Nat.mul_comm] using h

theorem dag_read_two (n : Nat) :
    Tree.r15HeapRead (dagStore n) 2 = (some (.fork 1 0), tri n + 9 * n + 15) := by
  have h := dag_read_low n 2 (by decide)
  change Tree.r15HeapRead (dagStore n) 2 = (some (.fork 1 0), tri n + n * 9 + 15) at h
  simpa only [Nat.mul_comm] using h

def dagHead : Nat → Tree.r15HeapCell
  | 0 => .fork 0 0
  | n + 1 => .fork (n + 3) (n + 3)

theorem dag_read_top (n : Nat) :
    Tree.r15HeapRead (dagStore n) (n + 3) = (some (dagHead n), 2 * n + 9) := by
  cases n with
  | zero => rfl
  | succ n => simp [dagStore, Tree.r15HeapRead, dag_length, dagHead] <;> omega

def dagStemStore (n : Nat) : Tree.r15HeapStore := .stem (n + 3) :: dagStore n
def dagResultStore (n : Nat) : Tree.r15HeapStore := .fork (n + 3) (n + 4) :: dagStemStore n

theorem dag_stem_length (n : Nat) : (dagStemStore n).length = n + 5 := by
  simp [dagStemStore, dag_length, Nat.add_assoc]

theorem dag_stem_zero (n : Nat) :
    Tree.r15HeapRead (dagStemStore n) 0 = (some .leaf, tri n + 8 * n + 25) := by
  have he : 0 ≠ (dagStore n).length := by rw [dag_length]; omega
  change (if 0 = (dagStore n).length then _ else _) = _
  rw [ite_eq_right he, dag_read_zero, dag_length]
  dsimp only
  congr 1
  omega

theorem dag_stem_top (n : Nat) :
    Tree.r15HeapRead (dagStemStore n) (n + 3) = (some (dagHead n), 4 * n + 19) := by
  have he : n + 3 ≠ (dagStore n).length := by rw [dag_length]; omega
  change (if n + 3 = (dagStore n).length then _ else _) = _
  rw [ite_eq_right he, dag_read_top, dag_length]
  dsimp only
  congr 1
  omega

theorem dag_stem_new (n : Nat) :
    Tree.r15HeapRead (dagStemStore n) (n + 4) = (some (.stem (n + 3)), 2 * n + 11) := by
  have he : n + 4 = (dagStore n).length := by rw [dag_length]
  change (if n + 4 = (dagStore n).length then _ else _) = _
  rw [ite_eq_left he, dag_length]
  congr 1
  omega

def dagStemCost (n : Nat) : Nat :=
  (n + 4) + 2 * (n + 3 + 2) + 4 + dagScan n (n + 3 + 2)

def dagForkCost (n : Nat) : Nat :=
  (n + 5) + 2 * (n + 3 + (n + 4) + 3) + 4 +
    ((n + 3 + (n + 4) + 3) + (n + 3 + 2) + (n + 4) + 3 +
      dagScan n (n + 3 + (n + 4) + 3))

def dagStemEvent (n : Nat) : Tree.r15HeapEvent :=
  { steps := dagStemCost n, allocated := n + 3 + 2, retained := n + 3 + 2,
    workspace := (n + 4) + (n + 3 + 2) + 3 }

def dagForkEvent (n : Nat) : Tree.r15HeapEvent :=
  { steps := dagForkCost n, allocated := n + 3 + (n + 4) + 3,
    retained := n + 3 + (n + 4) + 3,
    workspace := (n + 5) + (n + 3 + (n + 4) + 3) + 3 }

private theorem find_cons (d c : Tree.r15HeapCell) (H : Tree.r15HeapStore) :
    Tree.r15HeapFindCell (d :: H) c =
      if c = d then (some H.length,
        Tree.r15HeapCell_words c + Tree.r15HeapCell_words d + H.length + 3)
      else ((Tree.r15HeapFindCell H c).1,
        Tree.r15HeapCell_words c + Tree.r15HeapCell_words d + H.length + 3 +
          (Tree.r15HeapFindCell H c).2) := rfl

/-- Exact fresh constructor allocation, rather than an assumed unit-cost copy. -/
theorem dag_intern_stem (n : Nat) : Tree.r15HeapIntern (dagStore n) (.stem (n + 3)) =
    some ⟨n + 4, dagStemStore n, dagStemCost n, 1⟩ := by
  have ha : DagAbsent (.stem (n + 3)) := by simp [DagAbsent]
  have hv : n + 3 < n + 4 := by omega
  simp [Tree.r15HeapIntern, Tree.r15HeapCell_valid, dag_length, hv,
    dag_find_absent n _ ha, Tree.r15HeapCell_words, dagStemStore, dagStemCost]

/-- The final fork descriptor is fresh because its two children differ. -/
theorem dag_intern_fork (n : Nat) : Tree.r15HeapIntern (dagStemStore n)
    (.fork (n + 3) (n + 4)) = some ⟨n + 5, dagResultStore n, dagForkCost n, 1⟩ := by
  have ha : DagAbsent (.fork (n + 3) (n + 4)) := by
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · intro h; have he : n + 3 = 1 ∧ n + 4 = 0 := Tree.r15HeapCell.fork.inj h; omega
    · intro h; have he : n + 3 = 0 ∧ n + 4 = 0 := Tree.r15HeapCell.fork.inj h; omega
    · intro k h; have he : n + 3 = k + 3 ∧ n + 4 = k + 3 := Tree.r15HeapCell.fork.inj h; omega
  have hv : n + 3 < n + 5 := by omega
  have hw : n + 4 < n + 5 := by omega
  have hf : Tree.r15HeapFindCell (dagStemStore n) (.fork (n + 3) (n + 4)) =
      (none, (n + 3 + (n + 4) + 3) + (n + 3 + 2) + (n + 4) + 3 +
        dagScan n (n + 3 + (n + 4) + 3)) := by
    have he : Tree.r15HeapCell.fork (n + 3) (n + 4) ≠ .stem (n + 3) := by simp
    change Tree.r15HeapFindCell (.stem (n + 3) :: dagStore n) _ = _
    simp only [find_cons, ite_eq_right he, dag_find_absent n _ ha, dag_length,
      Tree.r15HeapCell_words]
  have hl : (dagStemStore n).length = n + 5 := by
    simp [dagStemStore, dag_length, Nat.add_assoc]
  have hvalid : Tree.r15HeapCell_valid (dagStemStore n).length
      (.fork (n + 3) (n + 4)) = true := by
    simp [Tree.r15HeapCell_valid, hl, hv, hw]
  unfold Tree.r15HeapIntern
  rw [ite_eq_left hvalid, hf]
  simp only [hl, Tree.r15HeapCell_words, dagResultStore, dagForkCost]

end TreeCalculus.Ix.Share
