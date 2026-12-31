/-
# Coherent finite-input denotation agreement for the actual matrix power

**qtm14FiniteInput** is an arbitrary coherent finite tree superposition.
**qtm14FiniteEntry** embeds its complete entry configurations into the
actual finite register. **qtm14EntryFamily_power** proves success-projected
agreement with the source linear action for every finite family of actual
local execution certificates with a common time and retained register bound.

Not proved here. A common time is not inferred from a maximum of unequal
arm times. Existence of the finite certificates for every independently
clocked source is supplied separately. No unbounded computation or
halting-probability theorem is asserted.
-/
import TreeCalculusMathlib.QTreeMachineEntryPower

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14FinitePowerIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14FiniteInput (S : Finset Tree) (a : S → ℂ) : qto14Vec Tree :=
  ∑ x : S, a x • Finsupp.single x.val 1

def qtm14FiniteEntry (n M : Nat) (p : qtm14TimedProg) (S : Finset Tree) (a : S → ℂ)
    (he : ∀ x : S, qtm14QBound n (.entry (qto14Code p.prog) x.val)) :
    qtm14Parked (qtm14QBoundPartial n) M → ℂ :=
  ∑ x : S, a x • Pi.single (.run ⟨.entry (qto14Code p.prog) x.val, he x⟩) 1

theorem qtm14EntryFamily_power (p : qtm14TimedProg) (T : Nat) (S : Finset Tree) (a : S → ℂ)
    (r : ∀ x : S, qtm14RunTree (qtm14QCall false p (.done p) x.val) T) (n M : Nat)
    (hr : ∀ x : S, qtm14RunTree_bound (r x) ≤ n)
    (he : ∀ x : S, qtm14QBound n (.entry (qto14Code p.prog) x.val))
    (hM : 0 < M) (hT : T + 1 < M) :
    qtm14ReturnProjection n M (qtm14Rev (qto14Code p.prog))
      (((qtm14QuantumStep n M hM) ^ (T + 1)).mulVec (qtm14FiniteEntry n M p S a he)) =
        qto14Action (qto14Denote p.prog) (qtm14FiniteInput S a) := by
  classical
  simp only [qtm14FiniteEntry, qtm14FiniteInput, Matrix.mulVec_sum, Matrix.mulVec_smul,
    map_sum, map_smul, qto14Action_single, one_smul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [qtm14EntryRun_power p x.val T (r x) n M (hr x) (he x) hM hT]

end

end Gat
end TreeCalculus
