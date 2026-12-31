/-
# The outer entry transition composes with the actual synchronized matrix run

**qtm14EntryRun_power** adds the actual entry step to any locally checked
source execution tree. Its premises are local control certificates and a
syntactic complete-register bound; the resulting equation is the actual
finite Ustep power and source denotation.

Not proved here. This composition does not by itself construct every source
execution tree or establish an unbounded halting-probability theorem.
-/
import TreeCalculusMathlib.QTreeMachineRunPower

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14EntryPowerIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14EntryRun_power (p : qtm14TimedProg) (x : Tree) (T : Nat)
    (r : qtm14RunTree (qtm14QCall false p (.done p) x) T) (n M : Nat)
    (hr : qtm14RunTree_bound r ≤ n) (he : qtm14QBound n (.entry (qto14Code p.prog) x))
    (hM : 0 < M) (hT : T + 1 < M) :
    qtm14ReturnProjection n M (qtm14Rev (qto14Code p.prog))
      (((qtm14QuantumStep n M hM) ^ (T + 1)).mulVec
        (Pi.single (.run ⟨.entry (qto14Code p.prog) x, he⟩) 1)) = (qto14Denote p.prog).column x := by
  have hs := qtm14RunTree_bound_mono r hr
  have hedge : qtm14Step (.entry (qto14Code p.prog) x) =
      some (qtm14QState_cfg (qtm14QCall false p (.done p) x)) := rfl
  have hm := qtm14ClassicalStep_matrix n M hM hedge he hs
  rw [pow_succ, ← Matrix.mulVec_mulVec, hm]
  have hsmall : T < M := by omega
  exact (qtm14RunTree_power r n M hM hr hs hsmall).trans (qtm14Residual_source p x)

end

end Gat
end TreeCalculus
