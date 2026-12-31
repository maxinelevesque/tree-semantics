/-
# The retimed two-register source under the actual advancing qtm14 matrix

The actual interpreter receives the recursively retimed existing tree source.
Its independently proved clock and global denotation equality discharge the
old synchronization theorem on arbitrary coherent register amplitudes.
For the nested example, 225 internal control ticks give observation at the
actual 227th matrix power; the separate schedule uses six ticks.

Not proved here. This is SUCCESS-PROJECTED interpreter agreement. Complete
register bounds are still the old existence-selected qtm14SourceBound and
are explicit hypotheses. No computable intermediate stack/mode bound, full
interpreter cleanup, interpreter failure-label bridge, eval or loops is
claimed. The schedule's full-vector theorem remains a distinct contract.
-/
import TreeCalculusMathlib.QTreeSyncPushRetime
import TreeCalculusMathlib.QTreeSyncPushExample
import TreeCalculusMathlib.QTreeMachineSynchronize

namespace TreeCalculus
namespace Gat

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qspMachineIndexDecEq (B M : Nat) :
    DecidableEq (qtm14Parked (qtm14QBoundPartial B) M) := Classical.decEq _

def qspMachineEntry {n : Nat} (p : qspSource n) (r : Tree) (v : qspBits n → ℂ)
    (B M : Nat)
    (hB : ∀ x : qspBits n, qtm14SourceBound (qspMachineProgram p) (qspEncode n x r) ≤ B) :
    qtm14Parked (qtm14QBoundPartial B) M → ℂ :=
  ∑ x, v x • Pi.single (qtm14SourceEntry B M (qspMachineProgram p) (qspEncode n x r) (hB x)) 1

theorem qspMachine_power {n : Nat} (p : qspSource n) (r : Tree) (v : qspBits n → ℂ)
    (B M : Nat)
    (hB : ∀ x : qspBits n, qtm14SourceBound (qspMachineProgram p) (qspEncode n x r) ≤ B)
    (hM : 0 < M) (hT : qspMachineObservation p < M) :
    qtm14ReturnProjection B M (qtm14Rev (qto14Code (qspMachineProgram p).prog))
      (((qtm14QuantumStep B M hM) ^ qspMachineObservation p).mulVec
        (qspMachineEntry p r v B M hB)) = qspTreeVector n r ((qspDenote p).mulVec v) := by
  rw [← qspTreeSource_vector p r v]
  simp only [qspMachineEntry, qspTreeVector, Matrix.mulVec_sum, Matrix.mulVec_smul,
    map_sum, map_smul, qto14Action_single, one_smul]
  apply Finset.sum_congr rfl
  intro x _
  rw [qspMachineObservation, qtm14Synchronized_denote (qspMachineProgram p) (qspEncode n x r) B M (hB x) hM hT,
    qspMachineProgram_denote]

theorem qspMachineBound_exists {n : Nat} (p : qspSource n) (r : Tree) :
    ∃ B, ∀ x : qspBits n, qtm14SourceBound (qspMachineProgram p) (qspEncode n x r) ≤ B := by
  have h : ∀ S : Finset (qspBits n), ∃ B, ∀ x ∈ S,
      qtm14SourceBound (qspMachineProgram p) (qspEncode n x r) ≤ B := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a S ha ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max (qtm14SourceBound (qspMachineProgram p) (qspEncode n a r)) B, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with he | he
      · subst x; exact Nat.le_max_left _ _
      · exact Nat.le_trans (hB x he) (Nat.le_max_right _ _)
  obtain ⟨B, hB⟩ := h Finset.univ
  exact ⟨B, fun x => hB x (Finset.mem_univ _)⟩

theorem qspMachineExample_interference (r : Tree) (B M : Nat)
    (hB : ∀ x : qspBits 2,
      qtm14SourceBound (qspMachineProgram qspExample) (qspEncode 2 x r) ≤ B)
    (hM : 0 < M) (hT : 227 < M) :
    qtm14ReturnProjection B M (qtm14Rev (qto14Code (qspMachineProgram qspExample).prog))
      (((qtm14QuantumStep B M hM) ^ 227).mulVec
        (qspMachineEntry qspExample r (qspFour 1 0 0 (-1)) B M hB)) =
      qspTreeVector 2 r (qspFour 0 (-Complex.I) (-Complex.I) 0) := by
  have h := qspMachine_power qspExample r (qspFour 1 0 0 (-1)) B M hB hM hT
  rw [qspExample_interference] at h
  exact h

end
end Gat
end TreeCalculus
