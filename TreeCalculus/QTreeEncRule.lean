/-
# Partial rule graphs on bounded trees

A relation with unique outputs and unique inputs yields mutually inverse
partial maps by classical choice. Their flag-bit completion is an involution.
Applied to `RtcRun p`, this handles any fixed classical program `p`, including
the classical rules, restricted to input and output trees of size at most `n`.

* **`qtcRuleStep_edge`**: a bounded successful run sends `(x,false)` to
  `(y,true)`.
* **`qtcRuleStep_involutive`**: the completion is its own inverse.

Not proved here. The maps use classical choice, not an executable interpreter.
Runs whose outputs exceed the bound are omitted. No quantum rule or advancing
machine-step semantics is constructed.
-/
import TreeCalculus.QTreeEncPerm

namespace TreeCalculus
namespace Gat

noncomputable def qtcChoose {α : Type} (R : α → α → Prop) (x : α) : Option α := by
  classical
  exact if h : ∃ y, R x y then some (Classical.choose h) else none

theorem qtcChoose_sound {α : Type} {R : α → α → Prop} {x y : α}
    (h : qtcChoose R x = some y) : R x y := by
  classical
  by_cases ex : ∃ z, R x z
  · have he : Classical.choose ex = y := by simpa [qtcChoose, ex] using h
    rw [← he]
    exact Classical.choose_spec ex
  · simp [qtcChoose, ex] at h

theorem qtcChoose_edge {α : Type} {R : α → α → Prop}
    (uniq : ∀ x y z, R x y → R x z → y = z) {x y : α} (h : R x y) :
    qtcChoose R x = some y := by
  classical
  have ex : ∃ z, R x z := ⟨y, h⟩
  have he : Classical.choose ex = y := uniq x _ y (Classical.choose_spec ex) h
  simp [qtcChoose, ex, he]

noncomputable def qtcRelationPartial {α : Type} (R : α → α → Prop)
    (right : ∀ x y z, R x y → R x z → y = z)
    (left : ∀ x y z, R y x → R z x → y = z) : qtcPartial α where
  forward := qtcChoose R
  backward := qtcChoose (fun y x => R x y)
  forward_back := by
    intro x y h
    exact qtcChoose_edge left (qtcChoose_sound h)
  backward_forward := by
    intro x y h
    have hh : R x y := qtcChoose_sound (R := fun a b => R b a) h
    exact qtcChoose_edge right hh

/-- Successful runs with both trees represented by the bounded subtype. -/
def qtcRuleRel (p : Tree) {n : Nat} (x y : {t : Tree // t.size ≤ n}) : Prop :=
  RevTC.RtcRun p x.1 y.1

theorem qtcRuleRel_right (p : Tree) (n : Nat) (x y z : {t : Tree // t.size ≤ n})
    (h : qtcRuleRel p x y) (h' : qtcRuleRel p x z) : y = z := by
  apply Subtype.ext
  exact (RevTC.rtcRun_det h h').symm

theorem qtcRuleRel_left (p : Tree) (n : Nat) (x y z : {t : Tree // t.size ≤ n})
    (h : qtcRuleRel p y x) (h' : qtcRuleRel p z x) : y = z := by
  apply Subtype.ext
  exact (RevTC.rtcRun_inj h h').symm

noncomputable def qtcRulePartial (p : Tree) (n : Nat) : qtcPartial {t : Tree // t.size ≤ n} :=
  qtcRelationPartial (qtcRuleRel p) (qtcRuleRel_right p n) (qtcRuleRel_left p n)

noncomputable def qtcRuleStep (p : Tree) (n : Nat) :
    ({t : Tree // t.size ≤ n} × Bool) → ({t : Tree // t.size ≤ n} × Bool) :=
  qtcComplete (qtcRulePartial p n)

theorem qtcRuleStep_involutive (p : Tree) (n : Nat) (z : {t : Tree // t.size ≤ n} × Bool) :
    qtcRuleStep p n (qtcRuleStep p n z) = z := qtcComplete_involutive _ _

theorem qtcRuleStep_edge (p : Tree) (n : Nat) {x y : {t : Tree // t.size ≤ n}}
    (h : RevTC.RtcRun p x.1 y.1) : qtcRuleStep p n (x, false) = (y, true) := by
  apply qtcComplete_forward
  exact qtcChoose_edge (qtcRuleRel_right p n) h

end Gat
end TreeCalculus
