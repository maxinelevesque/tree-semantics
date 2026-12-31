/-
# Actual disjoint postwire quantum controls

**qtm14PhasePort** records the phase's forward/reverse postwire polarity.
**qtm14RootFlip_disjoint** and **qtm14PhasePort_rootFlip** prove the two root
controls and the phase control act on separate machine configurations.
**qtm14Root_wire**, **qtm14Phase_wire** give their exact wire predecessors.

Not proved here. These source-level port facts do not prove finite matrix
unitarity or synchronized agreement with the source denotation.
-/
import TreeCalculus.QTreeMachineFlip
import TreeCalculus.QTreeMachineQuantum

namespace TreeCalculus
namespace Gat

open Tree

def qtm14PhasePort : qtm14Cfg → Option Bool
  | .run false ⟨.leave, .fork (.stem (.stem .leaf)) (.stem .leaf), _, _⟩ => some false
  | .run true ⟨.enter, .fork (.stem (.stem .leaf)) (.stem .leaf), _, _⟩ => some true
  | _ => none

theorem qtm14RootFlip_disjoint (c : qtm14Cfg) :
    (qtm14RootFlipF c ≠ c → qtm14RootFlipR c = c) ∧
      (qtm14RootFlipR c ≠ c → qtm14RootFlipF c = c) := by
  constructor
  · intro h
    unfold qtm14RootFlipF at h
    repeat first | split at h
    all_goals first | exact False.elim (h rfl) | rfl
  · intro h
    unfold qtm14RootFlipR at h
    repeat first | split at h
    all_goals first | exact False.elim (h rfl) | rfl

theorem qtm14PhasePort_rootFlip (c : qtm14Cfg) :
    qtm14PhasePort (qtm14RootFlipF c) = qtm14PhasePort c ∧
      qtm14PhasePort (qtm14RootFlipR c) = qtm14PhasePort c := by
  constructor
  · unfold qtm14RootFlipF
    repeat first | split
    all_goals rfl
  · unfold qtm14RootFlipR
    repeat first | split
    all_goals rfl

theorem qtm14Root_phase_disjoint (c : qtm14Cfg) :
    (qtm14RootFlipF c ≠ c → qtm14PhasePort c = none) ∧
      (qtm14RootFlipR c ≠ c → qtm14PhasePort c = none) := by
  constructor
  · intro h
    unfold qtm14RootFlipF at h
    repeat first | split at h
    all_goals first | exact False.elim (h rfl) | rfl
  · intro h
    unfold qtm14RootFlipR at h
    repeat first | split at h
    all_goals first | exact False.elim (h rfl) | rfl

theorem qtm14Wire_noClassicalEntry {c d e : qtm14Cfg}
    (hw : qtm14WireNext c = some d) (he : qtm14Step e = some d) : False := by
  have hn := (qtm14Wire_disjoint hw).2
  have hi := qtm14Step_unstep he
  rw [hn] at hi
  cases hi

theorem qtm14Root_wire (b i : Bool) (r : Tree) (fs : List qtm14Frame) :
    qtm14WireNext (.run b ⟨if b then .leave else .enter, qtm14Root, qtm14RootValue i r, fs⟩) =
      some (.run b ⟨if b then .enter else .leave, qtm14Root, qtm14RootValue i r, fs⟩) := by
  cases b <;> simp [qtm14WireNext, qtm14GateAt_root]

theorem qtm14Phase_wire (b : Bool) (v : Tree) (fs : List qtm14Frame) :
    qtm14WireNext (.run b ⟨if b then .leave else .enter, qtm14Phase, v, fs⟩) =
      some (.run b ⟨if b then .enter else .leave, qtm14Phase, v, fs⟩) := by
  cases b <;> rfl

end Gat
end TreeCalculus
