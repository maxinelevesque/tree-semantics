/-
# Total permutations from finite rule-isomorphism witnesses

`FinitePerm n` records mutually inverse natural-number maps which preserve
the initial segment below n. **`finitePermOfList`** extends a permutation
list of `[0,...,n-1]` by the identity outside that segment. Its forward map
is exactly `index`, the map used by the finite body-isomorphism check.

Not proved here. Realization of an entire body-isomorphism witness is
established in `IxRevBodyRealize`.
-/
import TreeCalculus.IxRevClash

namespace TreeCalculus.Ix.Rev

/-- A finite permutation extended to all natural numbers. -/
structure FinitePerm (n : Nat) where
  forward : Nat → Nat
  backward : Nat → Nat
  left_inv : ∀ i, backward (forward i) = i
  right_inv : ∀ i, forward (backward i) = i
  forward_lt : ∀ i, i < n → forward i < n
  backward_lt : ∀ i, i < n → backward i < n

def FinitePerm.refl (n : Nat) : FinitePerm n :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h⟩

theorem FinitePerm.injective {n : Nat} (p : FinitePerm n) {i j : Nat}
    (h : p.forward i = p.forward j) : i = j := by
  have e := congrArg p.backward h
  simpa only [p.left_inv] using e

private theorem perm_length {p : List Nat} {n : Nat} (h : p.Perm (List.range n)) : p.length = n :=
  h.length_eq.trans (List.length_range (n := n))

theorem index_of_lt {p : List Nat} {n i : Nat} (h : p.Perm (List.range n)) (hi : i < n) :
    index p i = p[i]'(by rw [perm_length h]; exact hi) := by
  simp [index, List.getElem?_eq_getElem (show i < p.length by rw [perm_length h]; exact hi)]

theorem index_of_ge {p : List Nat} {n i : Nat} (h : p.Perm (List.range n)) (hi : n ≤ i) :
    index p i = i := by
  simp [index, List.getElem?_eq_none (show p.length ≤ i by rw [perm_length h]; exact hi)]

theorem index_lt {p : List Nat} {n i : Nat} (h : p.Perm (List.range n)) (hi : i < n) :
    index p i < n := by
  rw [index_of_lt h hi]
  exact List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))

/-- The list's checked permutation has a total inverse, fixing unused indices. -/
def finitePermOfList {p : List Nat} {n : Nat} (h : p.Perm (List.range n)) : FinitePerm n where
  forward := index p
  backward := fun i => if i < n then p.idxOf i else i
  left_inv i := by
    by_cases hi : i < n
    · rw [ite_eq_left (index_lt h hi), index_of_lt h hi]
      exact (h.nodup_iff.mpr List.nodup_range).idxOf_getElem i (by rw [perm_length h]; exact hi)
    · rw [index_of_ge h (by omega), ite_eq_right hi]
  right_inv i := by
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      have mem : i ∈ p := h.mem_iff.mpr (List.mem_range.mpr hi)
      have bound : p.idxOf i < n := by
        rw [← perm_length h]
        exact List.idxOf_lt_length_of_mem mem
      rw [index_of_lt h bound]
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
    · rw [ite_eq_right hi, index_of_ge h (by omega)]
  forward_lt _ hi := index_lt h hi
  backward_lt i hi := by
    rw [ite_eq_left hi, ← perm_length h]
    exact List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr hi))

end TreeCalculus.Ix.Rev
