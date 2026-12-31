/-
# Every active control port has its own retained wire predecessor

**qtm14ActivePort_wire** identifies an actual wire predecessor for every
configuration on which a root or phase control can act. **qtm14ActivePort_bound**
proves that predecessor fits exactly the same padded register bound.

Not proved here. The finite permutation exclusion of parked predecessors is
a separate consequence of these facts and permutation injectivity. These
lemmas do not assume a synchronized source-denotation equation.
-/
import TreeCalculus.QTreeMachinePorts
import TreeCalculus.QTreeMachineQBound

namespace TreeCalculus
namespace Gat

def qtm14ActivePort (d : qtm14Cfg) : Prop :=
  qtm14RootFlipF d ≠ d ∨ qtm14RootFlipR d ≠ d ∨ qtm14PhasePort d ≠ none

def qtm14WireSource : qtm14Cfg → qtm14Cfg
  | .run b ⟨_, p, v, fs⟩ => .run b ⟨if b then .leave else .enter, p, v, fs⟩
  | d => d

theorem qtm14ActivePort_wire {d : qtm14Cfg} (h : qtm14ActivePort d) :
    qtm14WireNext (qtm14WireSource d) = some d := by
  rcases h with hf | hr | hp
  · unfold qtm14RootFlipF at hf
    repeat first | split at hf
    all_goals first | exact False.elim (hf rfl) | rfl
  · unfold qtm14RootFlipR at hr
    repeat first | split at hr
    all_goals first | exact False.elim (hr rfl) | rfl
  · unfold qtm14PhasePort at hp
    repeat first | split at hp
    all_goals first | exact False.elim (hp rfl) | rfl

theorem qtm14ActivePort_bound {d : qtm14Cfg} (h : qtm14ActivePort d) (n : Nat) :
    qtm14QBound n (qtm14WireSource d) ↔ qtm14QBound n d :=
  qtm14QBound_wire (qtm14ActivePort_wire h) n

end Gat
end TreeCalculus
