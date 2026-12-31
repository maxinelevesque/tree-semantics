/-
# Classical transitions cannot enter any active quantum control block

**qtm14ClassicalTarget_quiet** proves every successful original classical
transition, including eval and both Bw boundaries, arrives outside both
root flips and the phase support. The proof uses the actual wire inverse
and the missing classical predecessor at every active control port.

Not proved here. This support exclusion does not alone prove a finite matrix
column or a whole-run quantum/source denotation equation; both endpoint
bounds and the actual advancing permutation remain explicit there.
-/
import TreeCalculus.QTreeMachineActive

namespace TreeCalculus
namespace Gat

theorem qtm14ClassicalTarget_quiet {c d : qtm14Cfg} (h : qtm14Step c = some d) :
    qtm14RootFlipF d = d ∧ qtm14RootFlipR d = d ∧ qtm14PhasePort d = none := by
  have hn : ¬ qtm14ActivePort d := by
    intro ha
    exact qtm14Wire_noClassicalEntry (qtm14ActivePort_wire ha) h
  constructor
  · by_cases hf : qtm14RootFlipF d = d
    · exact hf
    · exact False.elim (hn (.inl hf))
  · constructor
    · by_cases hr : qtm14RootFlipR d = d
      · exact hr
      · exact False.elim (hn (.inr (.inl hr)))
    · by_cases hp : qtm14PhasePort d = none
      · exact hp
      · exact False.elim (hn (.inr (.inr hp)))

end Gat
end TreeCalculus
