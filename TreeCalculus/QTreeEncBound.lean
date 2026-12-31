/-
# Bounded application and the flag-bit permutation

For any predicate on program/value pairs, restrict the symmetric application
graph to the subtype, complete it by identity, and exchange the two flag
sides along that involution. The construction applies in particular to a size
bound. A successful application whose output remains in the subtype is
preserved exactly.

* **`qtcBoundStep_involutive`**: the completion squares to the identity.
* **`qtcBoundStep_edge`**: an application between members of the subtype sends
  the input on the false side to the output on the true side.

Not proved here. This concerns the existing classical `RtcApply` relation on
pairs, not the individual transitions of the proposed quantum machine. No
finite permutation matrix or executable decision procedure is constructed.
-/
import TreeCalculus.QTreeEncPerm
import TreeCalculus.QTreeEncApply

namespace TreeCalculus
namespace Gat

/-- Identity completion of the application graph inside a subtype. -/
noncomputable def qtcBoundApply (S : Tree × Tree → Prop) (x : {a // S a}) : {a // S a} :=
  qtcSelect (qtcRestricted qtcApply S) x

theorem qtcBoundApply_involutive (S : Tree × Tree → Prop) (x : {a // S a}) :
    qtcBoundApply S (qtcBoundApply S x) = x :=
  qtcSelect_involutive (qtcRestricted_unique qtcApply_unique)
    (qtcRestricted_symm qtcApply_symm) x

theorem qtcBoundApply_edge (S : Tree × Tree → Prop) {x y : {a // S a}}
    (h : qtcApply x.1 y.1) : qtcBoundApply S x = y :=
  qtcSelect_edge (qtcRestricted_unique qtcApply_unique) h

/-- The total involution viewed as a partial bijection; both maps are total. -/
noncomputable def qtcBoundPartial (S : Tree × Tree → Prop) : qtcPartial {a // S a} where
  forward x := some (qtcBoundApply S x)
  backward x := some (qtcBoundApply S x)
  forward_back := by
    intro x y h
    have hy : qtcBoundApply S x = y := Option.some.inj h
    subst y
    simp [qtcBoundApply_involutive]
  backward_forward := by
    intro x y h
    have hx : qtcBoundApply S y = x := Option.some.inj h
    subst x
    simp [qtcBoundApply_involutive]

noncomputable def qtcBoundStep (S : Tree × Tree → Prop) :
    ({a // S a} × Bool) → ({a // S a} × Bool) := qtcComplete (qtcBoundPartial S)

theorem qtcBoundStep_involutive (S : Tree × Tree → Prop) (x : {a // S a} × Bool) :
    qtcBoundStep S (qtcBoundStep S x) = x := qtcComplete_involutive _ _

theorem qtcBoundStep_edge (S : Tree × Tree → Prop) {x y : {a // S a}}
    (h : qtcApply x.1 y.1) : qtcBoundStep S (x, false) = (y, true) := by
  apply qtcComplete_forward
  simp [qtcBoundPartial, qtcBoundApply_edge S h]

/-- Pairs whose two components individually fit the given node bound. -/
def qtcPairBound (n : Nat) (p : Tree × Tree) : Prop :=
  p.1.size ≤ n ∧ p.2.size ≤ n

end Gat
end TreeCalculus
