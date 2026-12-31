/-
# Labelled failures remain invisible under the actual quantum matrix power

**qtm14QuantumStep_park** advances one labelled parking clock with unit
coefficient. **qtm14QuantumStep_park_power** proves the corresponding actual
matrix-power equation before reentry. **qtm14Failed_observe** proves an
undefined internal configuration contributes zero success amplitude for
every observation time T<M.

Not proved here. Undefined-edge source residuals are established separately;
this argument does not declare an overflowing or malformed source input
successful, and does not assert monotone unbounded halting probabilities.
-/
import TreeCalculusMathlib.QTreeMachineObserve
import TreeCalculusMathlib.QTreeMachineTypedActual
import TreeCalculus.QTreeMachineQFailure

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14ParkPowerIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14QuantumStep_park (n M : Nat) (hM : 0 < M)
    (x : qtm14Terminal (qtm14QBoundPartial n)) (j : Fin M) (hj : j.val + 1 < M) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (.park x j) 1) =
      Pi.single (.park x ⟨j.val + 1, hj⟩) 1 := by
  rw [qtm14QuantumStep, ← Matrix.mulVec_mulVec, qtm14PermMatrix_basis]
  have hp : qtm14QParkPerm n M hM (.park x j) = .park x ⟨j.val + 1, hj⟩ := by
    change (if h : j.val + 1 < M then qtm14Parked.park x ⟨j.val + 1, h⟩
      else .run ((qtm14FiniteComplement (qtm14QBoundPartial n)).toInitial x).val) = _
    rw [dite_eq_left hj]
  rw [hp, qtm14Control_park]

theorem qtm14QuantumStep_park_power (n M : Nat) (hM : 0 < M)
    (x : qtm14Terminal (qtm14QBoundPartial n)) (j : Fin M) :
    ∀ T (hT : j.val + T < M),
      ((qtm14QuantumStep n M hM) ^ T).mulVec (Pi.single (.park x j) 1) =
        Pi.single (.park x ⟨j.val + T, hT⟩) 1 := by
  intro T
  induction T with
  | zero =>
    intro hT
    simp only [pow_zero, Matrix.one_mulVec, Nat.add_zero]
  | succ T ih =>
    intro hT
    have ht : j.val + T < M := by omega
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih ht]
    exact qtm14QuantumStep_park n M hM x ⟨j.val + T, ht⟩ hT

def qtm14QFailedTerminal (n : Nat) (s : qtm14QState)
    (hs : qtm14QBound n (qtm14QState_cfg s)) (hf : qtm14QStep (qtm14QState_cfg s) = none) :
    qtm14Terminal (qtm14QBoundPartial n) :=
  ⟨⟨qtm14QState_cfg s, hs⟩, by
    change qtm14RestrictForward qtm14QPartial (qtm14QBound n) _ = none
    simp [qtm14RestrictForward, qtm14QPartial, hf]⟩

theorem qtm14QuantumStep_failed (n M : Nat) (hM : 0 < M) (s : qtm14QState)
    (hs : qtm14QBound n (qtm14QState_cfg s)) (hf : qtm14QStep (qtm14QState_cfg s) = none) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (qtm14QState_point n M s hs) 1) =
      Pi.single (.park (qtm14QFailedTerminal n s hs hf) ⟨0, hM⟩) 1 := by
  rw [qtm14QuantumStep, ← Matrix.mulVec_mulVec, qtm14PermMatrix_basis]
  have hp : qtm14QParkPerm n M hM (qtm14QState_point n M s hs) =
      .park (qtm14QFailedTerminal n s hs hf) ⟨0, hM⟩ :=
    qtm14ParkNext_run_none (qtm14QBoundPartial n)
      (qtm14FiniteComplement (qtm14QBoundPartial n)) M hM (qtm14QFailedTerminal n s hs hf)
  rw [hp, qtm14Control_park]

theorem qtm14Failed_observe (n M : Nat) (hM : 0 < M) (out : Tree) (s : qtm14QState)
    (hs : qtm14QBound n (qtm14QState_cfg s)) (hf : qtm14QStep (qtm14QState_cfg s) = none)
    (T : Nat) (hT : T < M) :
    qtm14ReturnProjection n M out
      (((qtm14QuantumStep n M hM) ^ T).mulVec (Pi.single (qtm14QState_point n M s hs) 1)) = 0 := by
  cases T with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact qtm14ReturnProjection_internal n M out s.backward
      ⟨s.mode, qto14Code s.prog.prog, s.value, qtm14QContext_frames s.context⟩ hs
  | succ T =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, qtm14QuantumStep_failed n M hM s hs hf,
      qtm14QuantumStep_park_power n M hM _ ⟨0, hM⟩ T (by change 0 + T < M; omega),
      qtm14ReturnProjection_park]

end

end Gat
end TreeCalculus
