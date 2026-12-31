/-
# Identity completion of reversible application

A symmetric, single-valued relation has a canonical identity completion,
including on any subtype closed under its successful edges. The completion is
an involution and agrees with every edge. This applies to `RtcApply` on pairs
of trees, using its determinism and contract.

* **`qtcSelect_edge`**: `R x y` implies `qtcSelect R x = y`.
* **`qtcSelect_involutive`**: the identity completion squares to the identity.
* **`qtcApply_symm`** and **`qtcApply_unique`**: the application graph on
  pairs is symmetric and single-valued.

Not proved here. Finiteness, permutation matrices, and quantum operators are
not established here; no computable decision procedure for application is
asserted.
-/
import TreeCalculus.RevTCCore

namespace TreeCalculus
namespace Gat

/-- Identity completion of a relation, using choice when it has an edge. -/
noncomputable def qtcSelect {α : Type} (R : α → α → Prop) (x : α) : α := by
  classical
  exact if h : ∃ y, R x y then Classical.choose h else x

theorem qtcSelect_edge {α : Type} {R : α → α → Prop}
    (unique : ∀ x y z, R x y → R x z → y = z) {x y : α} (h : R x y) :
    qtcSelect R x = y := by
  classical
  have ex : ∃ z, R x z := ⟨y, h⟩
  rw [qtcSelect, dite_eq_left ex]
  exact unique x _ y (Classical.choose_spec ex) h

theorem qtcSelect_involutive {α : Type} {R : α → α → Prop}
    (unique : ∀ x y z, R x y → R x z → y = z)
    (symmetric : ∀ x y, R x y → R y x) (x : α) :
    qtcSelect R (qtcSelect R x) = x := by
  classical
  by_cases h : ∃ y, R x y
  · obtain ⟨y, hy⟩ := h
    rw [qtcSelect_edge unique hy, qtcSelect_edge unique (symmetric x y hy)]
  · have hx : qtcSelect R x = x := by simp [qtcSelect, h]
    calc
      qtcSelect R (qtcSelect R x) = qtcSelect R x := congrArg (qtcSelect R) hx
      _ = x := hx

/-- The graph of reversible application on a pair of program and value. -/
def qtcApply (x y : Tree × Tree) : Prop :=
  RevTC.RtcApply x.1 x.2 y.1 y.2

theorem qtcApply_symm (x y : Tree × Tree) (h : qtcApply x y) : qtcApply y x :=
  (RevTC.rtc_contract h).2.1

theorem qtcApply_unique (x y z : Tree × Tree) (h : qtcApply x y)
    (h' : qtcApply x z) : y = z := by
  have hh := RevTC.rtcApply_det h h'
  exact Prod.ext hh.1 hh.2

/-- Restriction retains only edges whose two endpoints lie in the subtype. -/
def qtcRestricted {α : Type} (R : α → α → Prop) (S : α → Prop)
    (x y : {a // S a}) : Prop := R x.1 y.1

theorem qtcRestricted_unique {α : Type} {R : α → α → Prop} {S : α → Prop}
    (unique : ∀ x y z, R x y → R x z → y = z)
    (x y z : {a // S a}) (h : qtcRestricted R S x y)
    (h' : qtcRestricted R S x z) : y = z :=
  Subtype.ext (unique _ _ _ h h')

theorem qtcRestricted_symm {α : Type} {R : α → α → Prop} {S : α → Prop}
    (symm : ∀ x y, R x y → R y x) (x y : {a // S a})
    (h : qtcRestricted R S x y) : qtcRestricted R S y x := symm _ _ h

end Gat
end TreeCalculus
