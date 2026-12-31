/-
# A coherent qubit superposition under the actual seven-step machine

**qtm14RootRoot_superposition** executes two genuine quantum roots on an
arbitrary complex superposition of the original FLL/SSL bit ports. With
the explicit register bound 64 and parking budget 8, the actual Ustep^7
success projection swaps the two amplitudes, as the source X gate does.
The coefficients need not be normalized for this linear equation.

Not proved here. No unequal-time tri padding or unbounded halting probability is
asserted; the program is the explicit root;root sequence.
-/
import TreeCalculusMathlib.QTreeMachineRootRun

namespace TreeCalculus
namespace Gat

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14RootSuperpositionIndexDecEq (n M : Nat) :
    DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14RootRoot_superposition (a b : ℂ) :
    qtm14ReturnProjection 64 8 (qtm14Rev (qto14Code qtm14TRootRoot.prog))
      (((qtm14QuantumStep 64 8 (by decide)) ^ 7).mulVec
        (a • Pi.single (.run ⟨.entry (qto14Code qtm14TRootRoot.prog) (qtm14RootValue false .leaf),
          qtm14RootRoot_entry_bound false⟩) 1 +
         b • Pi.single (.run ⟨.entry (qto14Code qtm14TRootRoot.prog) (qtm14RootValue true .leaf),
          qtm14RootRoot_entry_bound true⟩) 1)) =
        a • Finsupp.single (qtm14RootValue true .leaf) 1 +
        b • Finsupp.single (qtm14RootValue false .leaf) 1 := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul, qtm14RootRoot_seven,
    Bool.not_false, Bool.not_true]

end

end Gat
end TreeCalculus
