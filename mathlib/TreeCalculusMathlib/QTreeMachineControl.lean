/-
# Actual finite controlled root/phase machine step

**qtm14QParkPerm** parks the actual endpoint-guarded quantum wire machine.
**qtm14Control** uses disjoint actual forward/reverse root-output flips and
phase-output polarities. **qtm14Control_unitary** and **qtm14QuantumStep_unitary**
prove both unitary identities, with Ustep=C*P for the advancing permutation P.

Not proved here. Synchronized agreement with loop-free source denotations
requires a separate finite-fragment argument. Finite parking does not define
monotone unbounded halting probability.
-/
import TreeCalculusMathlib.QTreeMachineQBound
import TreeCalculusMathlib.QTreeMachineRoot
import TreeCalculusMathlib.QTreeMachinePhase
import TreeCalculus.QTreeMachineRestrict
import TreeCalculus.QTreeMachineQPorts

namespace TreeCalculus
namespace Gat

open Tree

noncomputable section

local instance (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

attribute [local instance] qtm14QCfgFintype

noncomputable def qtm14QParkPerm (n M : Nat) (hM : 0 < M) :
    qtm14Parked (qtm14QBoundPartial n) M ≃ qtm14Parked (qtm14QBoundPartial n) M :=
  qtm14ParkEquiv (qtm14QBoundPartial n) M hM

@[instance_reducible] noncomputable def qtm14QParkFintype (n M : Nat) :
    Fintype (qtm14Parked (qtm14QBoundPartial n) M) := qtm14ParkedFintype _ M

def qtm14BoundRootF (n : Nat) : {c // qtm14QBound n c} ≃ {c // qtm14QBound n c} where
  toFun := fun c => ⟨qtm14RootFlipF c.val, by
    change (qtm14CfgCode (qtm14QCanon (qtm14RootFlipF c.val))).size ≤ n
    rw [qtm14QRootFlipF_size]
    exact c.property⟩
  invFun := fun c => ⟨qtm14RootFlipF c.val, by
    change (qtm14CfgCode (qtm14QCanon (qtm14RootFlipF c.val))).size ≤ n
    rw [qtm14QRootFlipF_size]
    exact c.property⟩
  left_inv := fun c => Subtype.ext (qtm14RootFlipF_involutive c.val)
  right_inv := fun c => Subtype.ext (qtm14RootFlipF_involutive c.val)

def qtm14BoundRootR (n : Nat) : {c // qtm14QBound n c} ≃ {c // qtm14QBound n c} where
  toFun := fun c => ⟨qtm14RootFlipR c.val, by
    change (qtm14CfgCode (qtm14QCanon (qtm14RootFlipR c.val))).size ≤ n
    rw [qtm14QRootFlipR_size]
    exact c.property⟩
  invFun := fun c => ⟨qtm14RootFlipR c.val, by
    change (qtm14CfgCode (qtm14QCanon (qtm14RootFlipR c.val))).size ≤ n
    rw [qtm14QRootFlipR_size]
    exact c.property⟩
  left_inv := fun c => Subtype.ext (qtm14RootFlipR_involutive c.val)
  right_inv := fun c => Subtype.ext (qtm14RootFlipR_involutive c.val)

def qtm14ParkLift {X : Type} (f : qtcPartial X) (M : Nat) (e : X ≃ X) :
    qtm14Parked f M ≃ qtm14Parked f M where
  toFun := fun c => match c with | .run x => .run (e x) | .park x j => .park x j
  invFun := fun c => match c with | .run x => .run (e.symm x) | .park x j => .park x j
  left_inv := by intro c; cases c <;> simp
  right_inv := by intro c; cases c <;> simp

def qtm14ControlRootF (n M : Nat) : qtm14Parked (qtm14QBoundPartial n) M ≃ qtm14Parked (qtm14QBoundPartial n) M :=
  qtm14ParkLift _ M (qtm14BoundRootF n)

def qtm14ControlRootR (n M : Nat) : qtm14Parked (qtm14QBoundPartial n) M ≃ qtm14Parked (qtm14QBoundPartial n) M :=
  qtm14ParkLift _ M (qtm14BoundRootR n)

theorem qtm14ControlRootF_involutive (n M : Nat) (x : qtm14Parked (qtm14QBoundPartial n) M) :
    qtm14ControlRootF n M (qtm14ControlRootF n M x) = x := by
  cases x with
  | park x j => rfl
  | run x => exact congrArg qtm14Parked.run (Subtype.ext (qtm14RootFlipF_involutive x.val))

theorem qtm14ControlRootR_involutive (n M : Nat) (x : qtm14Parked (qtm14QBoundPartial n) M) :
    qtm14ControlRootR n M (qtm14ControlRootR n M x) = x := by
  cases x with
  | park x j => rfl
  | run x => exact congrArg qtm14Parked.run (Subtype.ext (qtm14RootFlipR_involutive x.val))

noncomputable def qtm14ControlPhase (n M : Nat) : qtm14Parked (qtm14QBoundPartial n) M → ℂ
  | .park _ _ => 1
  | .run c => match qtm14PhasePort c.val with
      | some false => qto14Omega
      | some true => star qto14Omega
      | none => 1

theorem qtm14ControlPhase_norm (n M : Nat) (x : qtm14Parked (qtm14QBoundPartial n) M) :
    star (qtm14ControlPhase n M x) * qtm14ControlPhase n M x = 1 := by
  cases x with
  | park x j => simp [qtm14ControlPhase]
  | run c =>
    cases hp : qtm14PhasePort c.val with
    | none => simp [qtm14ControlPhase, hp]
    | some b =>
      cases b with
      | false =>
        simp only [qtm14ControlPhase, hp]
        change star qto14Omega * qto14Omega = 1
        exact qtm14Omega_norm
      | true =>
        simp only [qtm14ControlPhase, hp]
        change star (star qto14Omega) * star qto14Omega = 1
        rw [star_star, mul_comm]
        exact qtm14Omega_norm

private theorem qtm14Root_norm : star qto14A * qto14A + star qto14B * qto14B = 1 := by
  simpa only [qto14Star_A, qto14Star_B, add_comm] using qto14A_mul_B_add

private theorem qtm14Root_cross : star qto14A * qto14B + star qto14B * qto14A = 0 := by
  simpa only [qto14Star_A, qto14Star_B, add_comm] using qto14A_sq_add_B_sq

attribute [local instance] qtm14QParkFintype

noncomputable def qtm14Control (n M : Nat) :
    Matrix (qtm14Parked (qtm14QBoundPartial n) M) (qtm14Parked (qtm14QBoundPartial n) M) ℂ := by
  classical
  exact qtm14RootControl (qtm14ControlRootR n M) qto14B qto14A *
    qtm14RootControl (qtm14ControlRootF n M) qto14A qto14B *
      Matrix.diagonal (qtm14ControlPhase n M)

theorem qtm14Control_unitary (n M : Nat) :
    (qtm14Control n M).conjTranspose * qtm14Control n M = 1 ∧
      qtm14Control n M * (qtm14Control n M).conjTranspose = 1 := by
  classical
  have hf := qtm14RootControl_unitary (qtm14ControlRootF n M)
    (qtm14ControlRootF_involutive n M) qto14A qto14B qtm14Root_norm qtm14Root_cross
  have hr := qtm14RootControl_unitary (qtm14ControlRootR n M)
    (qtm14ControlRootR_involutive n M) qto14B qto14A
    (by simpa only [add_comm] using qtm14Root_norm)
    (by simpa only [add_comm] using qtm14Root_cross)
  have hrf := qtm14Unitary_product _ _ hr.1 hr.2 hf.1 hf.2
  exact qtm14Unitary_product _ _ hrf.1 hrf.2
    (qtm14Diagonal_left _ (qtm14ControlPhase_norm n M))
    (qtm14Diagonal_right _ (qtm14ControlPhase_norm n M))

noncomputable def qtm14QuantumStep (n M : Nat) (hM : 0 < M) :
    Matrix (qtm14Parked (qtm14QBoundPartial n) M) (qtm14Parked (qtm14QBoundPartial n) M) ℂ :=
  qtm14Control n M * qtm14PermMatrix (qtm14QParkPerm n M hM)

theorem qtm14QuantumStep_unitary (n M : Nat) (hM : 0 < M) :
    (qtm14QuantumStep n M hM).conjTranspose * qtm14QuantumStep n M hM = 1 ∧
      qtm14QuantumStep n M hM * (qtm14QuantumStep n M hM).conjTranspose = 1 := by
  classical
  have hc := qtm14Control_unitary n M
  exact qtm14Unitary_product _ _ hc.1 hc.2
    (qtm14PermMatrix_left (qtm14QParkPerm n M hM))
    (qtm14PermMatrix_right (qtm14QParkPerm n M hM))

end

end Gat
end TreeCalculus
