/-
# Both-endpoint finite restriction of the quantum wire machine

**qtm14RestrictPartial** retains exactly the partial-injection edges whose
two endpoints satisfy a decidable predicate. **qtm14QBoundPartial** applies
it to the actual quantum wire machine and the complete-register node bound.

Not proved here. Finiteness, parking and complex controlled rotations are
packaged separately. Overflowing edges remain undefined bounded steps.
-/
import TreeCalculus.QTreeMachineQuantum
import TreeCalculus.QTreeMachineQBound

namespace TreeCalculus
namespace Gat

def qtm14RestrictForward {X : Type} (f : qtcPartial X) (S : X → Prop) [DecidablePred S]
    (x : {x // S x}) : Option {x // S x} :=
  match f.forward x.val with
  | none => none
  | some y => if hy : S y then some ⟨y, hy⟩ else none

def qtm14RestrictBackward {X : Type} (f : qtcPartial X) (S : X → Prop) [DecidablePred S]
    (x : {x // S x}) : Option {x // S x} :=
  match f.backward x.val with
  | none => none
  | some y => if hy : S y then some ⟨y, hy⟩ else none

theorem qtm14Restrict_forward_back {X : Type} (f : qtcPartial X) (S : X → Prop) [DecidablePred S]
    {x y : {x // S x}} (h : qtm14RestrictForward f S x = some y) :
    qtm14RestrictBackward f S y = some x := by
  cases hs : f.forward x.val with
  | none => simp [qtm14RestrictForward, hs] at h
  | some z =>
    by_cases hz : S z
    · simp only [qtm14RestrictForward, hs, dite_eq_left hz] at h
      cases h
      simp [qtm14RestrictBackward, f.forward_back hs, x.property]
    · simp [qtm14RestrictForward, hs, hz] at h

theorem qtm14Restrict_backward_forward {X : Type} (f : qtcPartial X) (S : X → Prop) [DecidablePred S]
    {x y : {x // S x}} (h : qtm14RestrictBackward f S y = some x) :
    qtm14RestrictForward f S x = some y := by
  cases hs : f.backward y.val with
  | none => simp [qtm14RestrictBackward, hs] at h
  | some z =>
    by_cases hz : S z
    · simp only [qtm14RestrictBackward, hs, dite_eq_left hz] at h
      cases h
      simp [qtm14RestrictForward, f.backward_forward hs, y.property]
    · simp [qtm14RestrictBackward, hs, hz] at h

def qtm14RestrictPartial {X : Type} (f : qtcPartial X) (S : X → Prop) [DecidablePred S] :
    qtcPartial {x // S x} where
  forward := qtm14RestrictForward f S
  backward := qtm14RestrictBackward f S
  forward_back := qtm14Restrict_forward_back f S
  backward_forward := qtm14Restrict_backward_forward f S

def qtm14QBoundPartial (n : Nat) : qtcPartial {c // qtm14QBound n c} :=
  qtm14RestrictPartial qtm14QPartial (qtm14QBound n)

end Gat
end TreeCalculus
