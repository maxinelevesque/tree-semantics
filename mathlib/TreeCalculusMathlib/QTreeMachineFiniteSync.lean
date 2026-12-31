/-
# Uniform synchronized source agreement on arbitrary coherent finite supports

**qtm14Synchronized_finite** lifts the structurally clocked source theorem
to every finite input support and arbitrary complex coefficients. Its bound
hypotheses retain each actual complete entry and execution register, and
its conclusion is the actual Ustep^(clock+2) success projection equalling
the independently defined source linear action.
**qtm14FiniteSourceBound_exists** supplies one finite threshold for every
chosen finite input support, uniformly in all complex coefficients.

Not proved here. The source bound is selected noncomputably from finite
execution certificates, rather than asserted to be a computable source-size
formula. No unequal-arm timing padding or unbounded halting probability is
claimed. Concrete root;root has a separate explicit node bound.
-/
import TreeCalculusMathlib.QTreeMachineSynchronize
import TreeCalculusMathlib.QTreeMachineFinitePower

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14FiniteSyncIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14FiniteSourceBound_exists (p : qtm14TimedProg) (S : Finset Tree) :
    ∃ n, ∀ x : S, qtm14SourceBound p x.val ≤ n := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_⟩
    intro x
    exact False.elim ((Finset.notMem_empty x.val) x.property)
  | @insert a S ha ih =>
    rcases ih with ⟨n, hn⟩
    refine ⟨max (qtm14SourceBound p a) n, ?_⟩
    intro x
    rcases Finset.mem_insert.mp x.property with hx | hx
    · rw [hx]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (hn ⟨x.val, hx⟩) (Nat.le_max_right _ _)

theorem qtm14Synchronized_finite (p : qtm14TimedProg) (S : Finset Tree) (a : S → ℂ) (n M : Nat)
    (hn : ∀ x : S, qtm14SourceBound p x.val ≤ n) (hM : 0 < M) (hT : p.ticks + 2 < M) :
    qtm14ReturnProjection n M (qtm14Rev (qto14Code p.prog))
      (((qtm14QuantumStep n M hM) ^ (p.ticks + 2)).mulVec
        (qtm14FiniteEntry n M p S a (fun x => qtm14SourceBound_entry p x.val n (hn x)))) =
          qto14Action (qto14Denote p.prog) (qtm14FiniteInput S a) := by
  exact qtm14EntryFamily_power p (p.ticks + 1) S a (fun x => qtm14SourceExecution p x.val)
    n M (fun x => Nat.le_trans (Nat.le_max_left _ _) (hn x))
      (fun x => qtm14SourceBound_entry p x.val n (hn x)) hM hT

end

end Gat
end TreeCalculus
