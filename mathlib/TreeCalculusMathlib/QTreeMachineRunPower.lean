/-
# Actual advancing quantum powers agree with locally checked source executions

**qtm14RunTree_power** proves the finite success-projection equation for
every locally constructed execution tree. It uses the actual bounded
Ustep=C*P, both ordinary endpoint checks, both root branches, global phase,
complete-register maxima, and labelled parking with T<M.

Not proved here. This theorem is not an unbounded halting-probability result.
Existence of the execution trees for all structurally clocked source inputs
and the outer entry transition are stated and composed separately.
-/
import TreeCalculusMathlib.QTreeMachineRunBound
import TreeCalculusMathlib.QTreeMachineTypedQuantum
import TreeCalculusMathlib.QTreeMachineSourceQuantum
import TreeCalculusMathlib.QTreeMachineParkPower

namespace TreeCalculus
namespace Gat

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14RunPowerIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14RunTree_power {s : qtm14QState} {T : Nat} (r : qtm14RunTree s T) :
    ∀ (n M : Nat) (hM : 0 < M) (_hn : qtm14RunTree_bound r ≤ n)
      (hs : qtm14QBound n (qtm14QState_cfg s)) (_hT : T < M),
      qtm14ReturnProjection n M (qtm14QContext_out s.context)
        (((qtm14QuantumStep n M hM) ^ T).mulVec (Pi.single (qtm14QState_point n M s hs) 1)) =
          qtm14QState_outcome s := by
  induction r with
  | returned p x =>
    intro n M hM hn hs hT
    have ht := qtm14RunTree_return_bound p x n hn
    have he : qtm14Step (qtm14QState_cfg (qtm14QDone false p (.done p) x)) =
        some (.ret (qtm14Rev (qto14Code p.prog)) x) := rfl
    have hm := qtm14ClassicalStep_matrix n M hM he hs ht
    simp only [pow_one, qtm14QState_point]
    rw [hm]
    change qtm14ReturnProjection n M (qtm14Rev (qto14Code p.prog))
      (Pi.single (.run ⟨.ret (qtm14Rev (qto14Code p.prog)) x, ht⟩) 1) = Finsupp.single x 1
    exact qtm14ReturnProjection_return n M _ x ht
  | failed s T hf hz =>
    intro n M hM hn hs hT
    rw [qtm14Failed_observe n M hM _ s hs hf T hT, hz]
  | @plain s t h hp T child ih =>
    intro n M hM hn hs hT
    have hchild : qtm14RunTree_bound child ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have ht := qtm14RunTree_bound_mono child hchild
    have hb : T < M := by omega
    rw [pow_succ, ← Matrix.mulVec_mulVec, qtm14QEdgePlain_matrix n M hM h hp hs ht]
    rw [qtm14QEdge_output h, ih n M hM hchild ht hb]
    exact (qtm14QEdgePlain_residual h hp).symm
  | @root b i r k T left right ih0 ih1 =>
    intro n M hM hn hs hT
    have hboth : max (qtm14RunTree_bound left) (qtm14RunTree_bound right) ≤ n :=
      Nat.le_trans (Nat.le_max_right _ _) hn
    have hleft : qtm14RunTree_bound left ≤ n := Nat.le_trans (Nat.le_max_left _ _) hboth
    have hright : qtm14RunTree_bound right ≤ n := Nat.le_trans (Nat.le_max_right _ _) hboth
    have h0 := qtm14RunTree_bound_mono left hleft
    have h1 := qtm14RunTree_bound_mono right hright
    have hb : T < M := by omega
    rw [pow_succ, ← Matrix.mulVec_mulVec, qtm14QRoot_matrix n M hM b i r k hs h0 h1]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul]
    let a0 : ℂ := ((if b then qto14V.conjTranspose else qto14V) : Matrix Bool Bool ℂ) false i
    let a1 : ℂ := ((if b then qto14V.conjTranspose else qto14V) : Matrix Bool Bool ℂ) true i
    exact (congrArg₂ (fun (v w : qto14Vec TreeCalculus.Tree) => a0 • v + a1 • w)
      (ih0 n M hM hleft h0 hb) (ih1 n M hM hright h1 hb)).trans
        (qtm14Root_residual b i r k).symm
  | @phase b v k T child ih =>
    intro n M hM hn hs hT
    have hchild : qtm14RunTree_bound child ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have ht := qtm14RunTree_bound_mono child hchild
    have hb : T < M := by omega
    rw [pow_succ, ← Matrix.mulVec_mulVec, qtm14QPhase_matrix n M hM b v k hs ht]
    simp only [Matrix.mulVec_smul, map_smul]
    exact (congrArg (fun w : qto14Vec TreeCalculus.Tree =>
      (if b then star qto14Omega else qto14Omega) • w)
        (ih n M hM hchild ht hb)).trans (qtm14Phase_residual b v k).symm

end

end Gat
end TreeCalculus
