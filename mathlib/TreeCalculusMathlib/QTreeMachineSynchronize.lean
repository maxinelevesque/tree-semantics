/-
# Uniform finite denotation agreement for independently clocked tree sources

**qtm14SourceExecution** constructs the finite execution certificate for
every chosen structurally clocked source and input. **qtm14SourceBound**
selects a finite complete-register execution bound noncomputably from the
proved execution-tree existence. **qtm14Synchronized_denote** identifies
the actual success projection of Ustep^(clock+2) with the source denotation,
uniformly above that bound and for every parking budget larger than the
observation time. The structural tri clock requires equal actual arm times.

Not proved here. This finite theorem is not an unbounded halting probability
construction. No padding transitions are inferred from a maximum arm time;
sources without the independently checked structural clock are not covered.
The selected bound is not asserted to be a computable source-size function;
explicit finite witnesses such as root;root have separate computed bounds.
The theorem also applies to contracting raw sources, and hence does not
require assuming a whole-power equation or source bi-definiteness.
-/
import TreeCalculusMathlib.QTreeMachineRunExists
import TreeCalculusMathlib.QTreeMachineEntryPower

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14SynchronizeIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14SourceExecution (p : qtm14TimedProg) (x : Tree) :
    qtm14RunTree (qtm14QCall false p (.done p) x) (p.ticks + 1) :=
  Classical.choice (qtm14SourceRunTree_exists p x)

def qtm14SourceBound (p : qtm14TimedProg) (x : Tree) : Nat :=
  max (qtm14RunTree_bound (qtm14SourceExecution p x))
    (qtm14CfgCode (.entry (qto14Code p.prog) x)).size

theorem qtm14SourceBound_entry (p : qtm14TimedProg) (x : Tree) (n : Nat)
    (hn : qtm14SourceBound p x ≤ n) : qtm14QBound n (.entry (qto14Code p.prog) x) :=
  Nat.le_trans (Nat.le_max_right _ _) hn

def qtm14SourceEntry (n M : Nat) (p : qtm14TimedProg) (x : Tree)
    (hn : qtm14SourceBound p x ≤ n) : qtm14Parked (qtm14QBoundPartial n) M :=
  .run ⟨.entry (qto14Code p.prog) x, qtm14SourceBound_entry p x n hn⟩

theorem qtm14Synchronized_denote (p : qtm14TimedProg) (x : Tree) (n M : Nat)
    (hn : qtm14SourceBound p x ≤ n) (hM : 0 < M) (hT : p.ticks + 2 < M) :
    qtm14ReturnProjection n M (qtm14Rev (qto14Code p.prog))
      (((qtm14QuantumStep n M hM) ^ (p.ticks + 2)).mulVec
        (Pi.single (qtm14SourceEntry n M p x hn) 1)) = (qto14Denote p.prog).column x := by
  have hr : qtm14RunTree_bound (qtm14SourceExecution p x) ≤ n :=
    Nat.le_trans (Nat.le_max_left _ _) hn
  have he := qtm14SourceBound_entry p x n hn
  simpa only [qtm14SourceEntry] using
    qtm14EntryRun_power p x (p.ticks + 1) (qtm14SourceExecution p x)
      n M hr he hM hT

end

end Gat
end TreeCalculus
