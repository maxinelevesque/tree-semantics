/-
# Valid canonical heaps for the shared-input family

**`dag_model`** proves the actual round-15 invariant for `dagStore n` with
empty memo. Canonicality is derived from the allocator's fresh-descriptor
theorem, rather than assumed for a raw store. **`dag_final_value`** expands
the two newly allocated result cells to the common strict result.

Not proved here. Preencoding is not priced; the invariant alone is no cost
bound or evaluation theorem. Charges of the actual successful run are proved
in the separate execution module.
-/
import TreeCalculus.IxShareDag

namespace TreeCalculus.Ix.Share

/-- A diagonal descriptor beyond every previously allocated diagonal is fresh. -/
theorem dag_find_future (n r : Nat) (hr : n + 3 ≤ r) :
    (Tree.r15HeapFindCell (dagStore n) (.fork r r)).1 = none := by
  induction n with
  | zero =>
    have h0 : r ≠ 0 := by omega
    have h1 : r ≠ 1 := by omega
    simp [dagStore, Tree.r15HeapFindCell, h0, h1]
  | succ n ih =>
    have he : Tree.r15HeapCell.fork r r ≠ .fork (n + 3) (n + 3) := by
      intro h
      have h' : r = n + 3 ∧ r = n + 3 := Tree.r15HeapCell.fork.inj h
      omega
    change ((if Tree.r15HeapCell.fork r r = Tree.r15HeapCell.fork (n + 3) (n + 3)
      then _ else _) : Option Nat × Nat).1 = none
    rw [ite_eq_right he]
    exact ih (by omega)

/-- Every descriptor points to strictly older addresses. -/
theorem dag_ok (n : Nat) : Tree.r15HeapOK (dagStore n) := by
  induction n with
  | zero => simp [dagStore, Tree.r15HeapOK, Tree.r15HeapCell_valid]
  | succ n ih =>
    change Tree.r15HeapOK (dagStore n) ∧
      Tree.r15HeapCell_valid (dagStore n).length (.fork (n + 3) (n + 3)) = true
    refine ⟨ih, ?_⟩
    have hp : n + 3 < (dagStore n).length := by rw [dag_length]; omega
    simp [Tree.r15HeapCell_valid, hp]

private theorem function_store_model :
    Tree.r15HeapOK [.fork 1 0, .stem 0, .leaf] ∧
      Tree.r15HeapCanonical [.fork 1 0, .stem 0, .leaf] := by
  obtain ⟨a, S, he, ho, hc, _, _⟩ := Tree.r15HeapEncode_empty copyFunction
  have hstore : (Tree.r15HeapEncode copyFunction {}).map (fun q => q.2.store) =
      some [.fork 1 0, .stem 0, .leaf] := by decide +kernel
  rw [he] at hstore
  have eq : S.store = [.fork 1 0, .stem 0, .leaf] := Option.some.inj hstore
  exact eq ▸ ⟨ho, hc⟩

/-- Equal expanded values have equal addresses in every input store. -/
theorem dag_canonical (n : Nat) : Tree.r15HeapCanonical (dagStore n) := by
  induction n with
  | zero =>
    exact Tree.r15HeapCanonical_fresh function_store_model.1 function_store_model.2
      (show (Tree.r15HeapFindCell [.fork 1 0, .stem 0, .leaf] (.fork 0 0)).1 = none by decide)
  | succ n ih =>
    exact Tree.r15HeapCanonical_fresh (dag_ok n) ih
      (dag_find_future n (n + 3) (Nat.le_refl _))

/-- The heap's required semantic invariant is proved, with an empty memo. -/
theorem dag_model (n : Nat) :
    Tree.r15HeapModel { store := dagStore n } [] :=
  ⟨dag_ok n, dag_canonical n, rfl, Tree.MemoOK.nil⟩

/-- The returned shared graph denotes exactly fork z (stem z). -/
theorem dag_final_value (n : Nat) :
    Tree.r15HeapExpand (.fork (n + 3) (n + 4) :: .stem (n + 3) :: dagStore n) (n + 5) =
      some (copyValue (wide n)) := by
  let J := Tree.r15HeapCell.stem (n + 3) :: dagStore n
  have hj : J.length = n + 5 := by simp [J, dag_length, Nat.add_assoc]
  have hb : Tree.r15HeapExpand J (n + 3) = some (wide n) :=
    (Tree.r15HeapExpand_old (dagStore n) _ (by rw [dag_length]; omega)).trans (dag_value n)
  have hs : Tree.r15HeapExpand J (n + 4) = some (.stem (wide n)) := by
    have h := Tree.r15HeapExpand_new (dagStore n) (.stem (n + 3))
    rw [dag_length] at h
    simpa [Tree.r15HeapCell_value, dag_value] using h
  have h := Tree.r15HeapExpand_new J (.fork (n + 3) (n + 4))
  rw [hj] at h
  simpa [J, Tree.r15HeapCell_value, hb, hs, copyValue] using h

end TreeCalculus.Ix.Share
