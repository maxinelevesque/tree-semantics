/-
# Canonical tree register cells

A preorder stream uses one two-bit cell per tree node: `00` for a leaf,
`10` for a stem, and `11` for a fork. The absent cell `01` pads the
register. The bounded register reads the two bits in each cell in order.

* **`qtcCells_length`**: the cell count is exactly `Tree.size t`.
* **`qtcRead_cells`**: a sufficiently fuelled decoder reads a tree and leaves
  an arbitrary suffix untouched.
* **`qtcPadded_injective`**: the `n`-cell padded preorder representation is
  injective on trees of size at most `n`.
* **`qtcEnc`**: a tree of size at most `n` gives `Fin (2*n) → Bool`,
  with absent cells padded by `01`.
* **`qtcEnc_injective`**: equal finite registers encode equal bounded trees.

Not proved here. The use of this register by gates is not established here.
-/
import TreeCalculus.Algebra

namespace TreeCalculus
namespace Gat

/-- Preorder cell stream: leaf `00`, stem `10`, fork `11`. -/
def qtcCells : Tree → List (Bool × Bool)
  | .leaf => [(false, false)]
  | .stem t => (true, false) :: qtcCells t
  | .fork l r => (true, true) :: (qtcCells l ++ qtcCells r)

theorem qtcCells_length (t : Tree) : (qtcCells t).length = t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp [qtcCells, Tree.size, ih, Nat.add_comm]
  | fork l r ihl ihr => simp [qtcCells, Tree.size, ihl, ihr, Nat.add_comm]

/-- Fuelled prefix decoder; `01` is not a node. -/
def qtcRead : Nat → List (Bool × Bool) → Option (Tree × List (Bool × Bool))
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, (false, false) :: xs => some (.leaf, xs)
  | n + 1, (true, false) :: xs => do
      let (t, rest) ← qtcRead n xs
      some (.stem t, rest)
  | n + 1, (true, true) :: xs => do
      let (l, rest) ← qtcRead n xs
      let (r, rest') ← qtcRead n rest
      some (.fork l r, rest')
  | _ + 1, (false, true) :: _ => none

theorem qtcRead_cells (t : Tree) : ∀ fuel, t.size ≤ fuel →
    ∀ rest, qtcRead fuel (qtcCells t ++ rest) = some (t, rest) := by
  induction t with
  | leaf =>
    intro fuel h rest
    cases fuel with
    | zero => simp [Tree.size] at h
    | succ n => simp [qtcCells, qtcRead]
  | stem t ih =>
    intro fuel h rest
    cases fuel with
    | zero => simp [Tree.size] at h
    | succ n =>
      have ht : t.size ≤ n := by simp [Tree.size] at h; omega
      simp [qtcCells, qtcRead, ih n ht rest]
  | fork l r ihl ihr =>
    intro fuel h rest
    cases fuel with
    | zero => simp [Tree.size] at h
    | succ n =>
      have hl : l.size ≤ n := by simp [Tree.size] at h; omega
      have hr : r.size ≤ n := by simp [Tree.size] at h; omega
      simp [qtcCells, qtcRead, List.append_assoc, ihl n hl, ihr n hr]

theorem qtcCells_injective {t u : Tree} (h : qtcCells t = qtcCells u) : t = u := by
  have ht := qtcRead_cells t (t.size + u.size) (by omega) []
  have hu := qtcRead_cells u (t.size + u.size) (by omega) []
  rw [h] at ht
  rw [hu] at ht
  exact (Prod.mk.inj (Option.some.inj ht)).1.symm

/-- The fixed-length cell representation uses the reserved padding symbol. -/
def qtcPadded (n : Nat) (t : {t : Tree // t.size ≤ n}) : List (Bool × Bool) :=
  qtcCells t.1 ++ List.replicate (n - t.1.size) (false, true)

theorem qtcPadded_length (n : Nat) (t : {t : Tree // t.size ≤ n}) :
    (qtcPadded n t).length = n := by
  simp [qtcPadded, qtcCells_length, Nat.add_sub_of_le t.2]

theorem qtcPadded_injective (n : Nat) (t u : {t : Tree // t.size ≤ n})
    (h : qtcPadded n t = qtcPadded n u) : t = u := by
  apply Subtype.ext
  have ht := qtcRead_cells t.1 n t.2 (List.replicate (n - t.1.size) (false, true))
  have hu := qtcRead_cells u.1 n u.2 (List.replicate (n - u.1.size) (false, true))
  change qtcRead n (qtcPadded n t) = _ at ht
  change qtcRead n (qtcPadded n u) = _ at hu
  rw [h] at ht
  have eq := ht.symm.trans hu
  exact (Prod.mk.inj (Option.some.inj eq)).1

/-- Two bits per node, padded by the unused `01` cell. -/
def qtcEnc (n : Nat) (t : {t : Tree // t.size ≤ n}) (i : Fin (2 * n)) : Bool :=
  let cell := (qtcPadded n t)[i.1 / 2]?.getD (false, true)
  if i.1 % 2 = 0 then cell.1 else cell.2

theorem qtcEnc_injective (n : Nat) (t u : {t : Tree // t.size ≤ n})
    (h : qtcEnc n t = qtcEnc n u) : t = u := by
  apply qtcPadded_injective n t u
  apply List.ext_getElem
  · simp [qtcPadded_length]
  · intro j hjt hju
    have hj : j < n := by simpa [qtcPadded_length] using hjt
    have h0 := congrFun h ⟨2 * j, by omega⟩
    have h1 := congrFun h ⟨2 * j + 1, by omega⟩
    have ht : j < (qtcPadded n t).length := hjt
    have hu : j < (qtcPadded n u).length := hju
    have hdiv : (2 * j + 1) / 2 = j := by omega
    apply Prod.ext
    · simpa [qtcEnc, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hu] using h0
    · simpa [qtcEnc, hdiv, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hu] using h1

end Gat
end TreeCalculus
