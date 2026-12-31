/-
# A mode-padded bound closes every quantum wire at both endpoints

**qtm14QBound** charges both physical modes the larger leave-mode register
size without changing the actual state. **qtm14QBound_actual** still bounds
the complete injective actual register. **qtm14QBound_wire** makes target
membership equivalent to membership of its intended wire predecessor.
**qtm14RawReverse_boundary** records the counterexample to the old raw bound:
a reverse root target fits in 19 nodes while its predecessor needs 20.

Not proved here. This corrected size measure is not a global execution bound;
ordinary transitions must still check both endpoints. It does not erase or
identify actual enter/leave states, and no quantum amplitude theorem follows
from this bound alone.
-/
import TreeCalculus.QTreeMachineCode
import TreeCalculus.QTreeMachineWire

namespace TreeCalculus
namespace Gat

open Tree

def qtm14QCanon : qtm14Cfg → qtm14Cfg
  | .run b s => .run b {s with mode := .leave}
  | c => c

def qtm14QBound (n : Nat) (c : qtm14Cfg) : Prop := qtm14CfgBound n (qtm14QCanon c)

instance (n : Nat) : DecidablePred (qtm14QBound n) := fun c =>
  inferInstanceAs (Decidable (qtm14CfgBound n (qtm14QCanon c)))

theorem qtm14QCanon_size (c : qtm14Cfg) :
    (qtm14CfgCode c).size ≤ (qtm14CfgCode (qtm14QCanon c)).size := by
  cases c with
  | entry _ _ => exact Nat.le_refl _
  | ret _ _ => exact Nat.le_refl _
  | run b s =>
    rcases s with ⟨m, p, v, fs⟩
    cases m <;> simp [qtm14QCanon, qtm14CfgCode, qtm14ModeCode, Tree.size] <;> omega

theorem qtm14QBound_actual {n : Nat} {c : qtm14Cfg} (h : qtm14QBound n c) :
    qtm14CfgBound n c := Nat.le_trans (qtm14QCanon_size c) h

theorem qtm14Wire_canon {c d : qtm14Cfg} (h : qtm14WireNext c = some d) :
    qtm14QCanon c = qtm14QCanon d := by
  unfold qtm14WireNext at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals rfl

theorem qtm14QBound_wire {c d : qtm14Cfg} (h : qtm14WireNext c = some d) (n : Nat) :
    qtm14QBound n c ↔ qtm14QBound n d := by
  change qtm14CfgBound n (qtm14QCanon c) ↔ qtm14CfgBound n (qtm14QCanon d)
  rw [qtm14Wire_canon h]

theorem qtm14RawReverse_boundary :
    qtm14CfgBound 19 (.run true ⟨.enter, qtm14Root, qtm14RootValue false .leaf, []⟩) ∧
      ¬ qtm14CfgBound 19 (.run true ⟨.leave, qtm14Root, qtm14RootValue false .leaf, []⟩) := by decide

end Gat
end TreeCalculus
