/-
# Both-endpoint restriction of the actual advancing machine

**qtm14BoundPartial** restricts the executable step and inverse to a
decidable configuration predicate, checking the target endpoint in both
directions. **qtm14BoundStep_none** separates an undefined source step from
an overflowing target. **qtm14StopKindOf** retains returned/stuck/overflow
classification together with the complete terminal configuration.

Not proved here. Finiteness of a chosen bound and the parked permutation
are subsequent constructions. An overflow is not a successful source run.
-/
import TreeCalculus.QTreeMachineInverse
import TreeCalculus.QTreeEncPerm

namespace TreeCalculus
namespace Gat

def qtm14BoundStep (S : qtm14Cfg → Prop) [DecidablePred S]
    (x : {c // S c}) : Option {c // S c} :=
  match qtm14Step x.val with
  | none => none
  | some y => if hy : S y then some ⟨y, hy⟩ else none

def qtm14BoundUnstep (S : qtm14Cfg → Prop) [DecidablePred S]
    (x : {c // S c}) : Option {c // S c} :=
  match qtm14Unstep x.val with
  | none => none
  | some y => if hy : S y then some ⟨y, hy⟩ else none

theorem qtm14BoundStep_unstep (S : qtm14Cfg → Prop) [DecidablePred S]
    {x y : {c // S c}} (h : qtm14BoundStep S x = some y) :
    qtm14BoundUnstep S y = some x := by
  cases hs : qtm14Step x.val with
  | none => simp [qtm14BoundStep, hs] at h
  | some z =>
    by_cases hz : S z
    · simp only [qtm14BoundStep, hs, dite_eq_left hz] at h
      cases h
      simp [qtm14BoundUnstep, qtm14Step_unstep hs, x.property]
    · simp [qtm14BoundStep, hs, hz] at h

theorem qtm14BoundUnstep_step (S : qtm14Cfg → Prop) [DecidablePred S]
    {x y : {c // S c}} (h : qtm14BoundUnstep S y = some x) :
    qtm14BoundStep S x = some y := by
  cases hs : qtm14Unstep y.val with
  | none => simp [qtm14BoundUnstep, hs] at h
  | some z =>
    by_cases hz : S z
    · simp only [qtm14BoundUnstep, hs, dite_eq_left hz] at h
      cases h
      simp [qtm14BoundStep, qtm14Unstep_step hs, y.property]
    · simp [qtm14BoundUnstep, hs, hz] at h

def qtm14BoundPartial (S : qtm14Cfg → Prop) [DecidablePred S] : qtcPartial {c // S c} where
  forward := qtm14BoundStep S
  backward := qtm14BoundUnstep S
  forward_back := qtm14BoundStep_unstep S
  backward_forward := qtm14BoundUnstep_step S

theorem qtm14BoundStep_none (S : qtm14Cfg → Prop) [DecidablePred S]
    (x : {c // S c}) :
    qtm14BoundStep S x = none ↔ qtm14Step x.val = none ∨
      ∃ y, qtm14Step x.val = some y ∧ ¬ S y := by
  cases hs : qtm14Step x.val with
  | none => simp [qtm14BoundStep, hs]
  | some y =>
    by_cases hy : S y <;> simp [qtm14BoundStep, hs, hy]

inductive qtm14StopKind where
  | returned | stuck | overflow
  deriving DecidableEq

def qtm14StopKindOf (S : qtm14Cfg → Prop) [DecidablePred S]
    (x : {c // S c}) (_ : qtm14BoundStep S x = none) : qtm14StopKind :=
  match x.val with
  | .ret _ _ => .returned
  | _ => match qtm14Step x.val with
      | none => .stuck
      | some _ => .overflow

end Gat
end TreeCalculus
