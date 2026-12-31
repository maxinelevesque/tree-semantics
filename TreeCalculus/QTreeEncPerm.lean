/-
# Flagged completion of a partial injection

A partial injection equipped with its inverse extends to an involution on a
carrier with one Boolean flag. The forward edge crosses from false to true;
its inverse crosses back, and missing edges are fixed. This construction does
not require finiteness and applies to bounded trees once their rule and inverse
have been supplied with the stated laws.

* **`qtcComplete_involutive`**: applying the completion twice returns its input.
* **`qtcComplete_forward`**: a successful edge `f x = some y` sends
  `(x, false)` to `(y, true)`.
* **`qtcComplete_bijective`**: the completion is injective and surjective.

Not proved here. The bounded-tree encoding, the construction of individual
rule maps, a progressing machine step, and any quantum operator semantics are
not supplied by this abstract completion. Iterating this involution undoes a
successful step; it is not the parked machine completion.
-/
import TreeCalculus.RevTCCore

namespace TreeCalculus
namespace Gat

/-- A pair of partial maps which undo exactly the successful edges. -/
structure qtcPartial (α : Type) where
  forward : α → Option α
  backward : α → Option α
  forward_back : ∀ {x y}, forward x = some y → backward y = some x
  backward_forward : ∀ {x y}, backward y = some x → forward x = some y

/-- Swap the two flagged copies along each edge, fixing missing edges. -/
def qtcComplete {α : Type} (f : qtcPartial α) : α × Bool → α × Bool
  | (x, false) => match f.forward x with
    | some y => (y, true)
    | none => (x, false)
  | (y, true) => match f.backward y with
    | some x => (x, false)
    | none => (y, true)

theorem qtcComplete_forward {α : Type} (f : qtcPartial α) {x y : α}
    (h : f.forward x = some y) : qtcComplete f (x, false) = (y, true) := by
  simp [qtcComplete, h]

theorem qtcComplete_backward {α : Type} (f : qtcPartial α) {x y : α}
    (h : f.backward y = some x) : qtcComplete f (y, true) = (x, false) := by
  simp [qtcComplete, h]

theorem qtcComplete_involutive {α : Type} (f : qtcPartial α) (z : α × Bool) :
    qtcComplete f (qtcComplete f z) = z := by
  rcases z with ⟨x, b⟩
  cases b with
  | false =>
    cases h : f.forward x with
    | none => simp [qtcComplete, h]
    | some y => simp [qtcComplete, h, f.forward_back h]
  | true =>
    cases h : f.backward x with
    | none => simp [qtcComplete, h]
    | some y => simp [qtcComplete, h, f.backward_forward h]

theorem qtcComplete_bijective {α : Type} (f : qtcPartial α) :
    (∀ x y, qtcComplete f x = qtcComplete f y → x = y) ∧
      ∀ y, ∃ x, qtcComplete f x = y := by
  constructor
  · intro x y h
    calc
      x = qtcComplete f (qtcComplete f x) := (qtcComplete_involutive f x).symm
      _ = qtcComplete f (qtcComplete f y) := congrArg (qtcComplete f) h
      _ = y := qtcComplete_involutive f y
  · intro y
    exact ⟨qtcComplete f y, qtcComplete_involutive f y⟩

end Gat
end TreeCalculus
