/-
# Quantum terminal configurations retain return, stuck and overflow labels

**qtm14QBound_none** characterizes an undefined bounded quantum edge as
either an actual undefined QStep or an actual edge leaving the complete
register bound. **qtm14QStopKindOf** distinguishes returned configurations,
stuck configurations and overflow while retaining the entire terminal state.

Not proved here. A label is not a successful source output or a monotone
halting probability. The synchronized theorem separately excludes overflow
on its finite execution tree and suppresses parked failures for T<M.
-/
import TreeCalculus.QTreeMachineRestrict
import TreeCalculus.QTreeMachinePark

namespace TreeCalculus
namespace Gat

theorem qtm14QBound_none (n : Nat) (x : {c // qtm14QBound n c}) :
    (qtm14QBoundPartial n).forward x = none ↔ qtm14QStep x.val = none ∨
      ∃ y, qtm14QStep x.val = some y ∧ ¬ qtm14QBound n y := by
  change qtm14RestrictForward qtm14QPartial (qtm14QBound n) x = none ↔ _
  cases hs : qtm14QStep x.val with
  | none => simp [qtm14RestrictForward, qtm14QPartial, hs]
  | some y =>
    by_cases hy : qtm14QBound n y <;> simp [qtm14RestrictForward, qtm14QPartial, hs, hy]

def qtm14QStopKindOf (n : Nat) (x : qtm14Terminal (qtm14QBoundPartial n)) : qtm14StopKind :=
  match x.val.val with
  | .ret _ _ => .returned
  | _ => match qtm14QStep x.val.val with
      | none => .stuck
      | some _ => .overflow

theorem qtm14QTerminal_overflow (n : Nat) (x : qtm14Terminal (qtm14QBoundPartial n))
    {y : qtm14Cfg} (hy : qtm14QStep x.val.val = some y) : ¬ qtm14QBound n y := by
  have ht := (qtm14QBound_none n x.val).mp x.property
  rcases ht with ht | ⟨z, hz, hn⟩
  · rw [hy] at ht
    cases ht
  · have he : z = y := Option.some.inj (hz.symm.trans hy)
    cases he
    exact hn

end Gat
end TreeCalculus
