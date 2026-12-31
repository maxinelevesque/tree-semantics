/-
# Actual controlled quantum gate actions at bounded machine ports

**qtm14Control_rootF**, **qtm14Control_rootR** act by the specified V and
its conjugate transpose at the actual bounded postwire configurations,
uniformly in the retained frame stack and arbitrary rest tree.
**qtm14Control_phase** acts by omega or its conjugate at the phase ports.

Not proved here. These exact one-step gate blocks are ingredients for a
synchronized finite-fragment source-denotation theorem, not that theorem.
-/
import TreeCalculusMathlib.QTreeMachineControl
import Mathlib.Tactic.NormNum

namespace TreeCalculus
namespace Gat

open Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14RootPointCfg (b i : Bool) (fs : List qtm14Frame) (r : Tree) : qtm14Cfg :=
  .run b ⟨if b then .enter else .leave, qtm14Root, qtm14RootValue i r, fs⟩

theorem qtm14RootPoint_size (b i : Bool) (fs : List qtm14Frame) (r : Tree) :
    (qtm14CfgCode (qtm14QCanon (qtm14RootPointCfg b i fs r))).size =
      (qtm14CfgCode (qtm14QCanon (qtm14RootPointCfg b false fs r))).size := by
  cases b <;> cases i <;> rfl

def qtm14RootPoint (n M : Nat) (b i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg b false fs r)) :
    qtm14Parked (qtm14QBoundPartial n) M :=
  .run ⟨qtm14RootPointCfg b i fs r, by
    change (qtm14CfgCode (qtm14QCanon (qtm14RootPointCfg b i fs r))).size ≤ n
    rw [qtm14RootPoint_size]
    exact h⟩

theorem qtm14RootPoint_flipF (n M : Nat) (i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg false false fs r)) :
    qtm14ControlRootF n M (qtm14RootPoint n M false i fs r h) =
      qtm14RootPoint n M false (!i) fs r h := by cases i <;> rfl

theorem qtm14RootPoint_flipR (n M : Nat) (i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg true false fs r)) :
    qtm14ControlRootR n M (qtm14RootPoint n M true i fs r h) =
      qtm14RootPoint n M true (!i) fs r h := by cases i <;> rfl

theorem qtm14RootPoint_distinct (n M : Nat) (b i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg b false fs r)) :
    qtm14RootPoint n M b (!i) fs r h ≠ qtm14RootPoint n M b i fs r h := by
  cases b <;> cases i <;> intro he <;> cases he

private theorem qtm14Root_sum : qto14A + qto14B = -1 := by
  apply Complex.ext <;> norm_num [qto14A, qto14B, Complex.div_re, Complex.div_im]

private theorem qtm14Diagonal_basis {X : Type} [Fintype X] [DecidableEq X] (d : X → ℂ) (x : X) :
    (Matrix.diagonal d).mulVec (Pi.single x 1) = d x • Pi.single x 1 := by
  rw [Matrix.diagonal_mulVec_single]
  funext y
  by_cases h : y = x <;> simp [Pi.single_apply, h]

theorem qtm14Control_rootF (n M : Nat) (i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg false false fs r)) :
    (qtm14Control n M).mulVec (Pi.single (qtm14RootPoint n M false i fs r h) 1) =
      qto14V false i • Pi.single (qtm14RootPoint n M false false fs r h) 1 +
      qto14V true i • Pi.single (qtm14RootPoint n M false true fs r h) 1 := by
  have hf := qtm14RootControl_active (qtm14ControlRootF n M)
    (qtm14ControlRootF_involutive n M) qto14A qto14B qtm14Root_sum
    (qtm14RootPoint n M false i fs r h)
    (by rw [qtm14RootPoint_flipF]; exact qtm14RootPoint_distinct n M false i fs r h)
  rw [qtm14RootPoint_flipF] at hf
  have hr (j : Bool) :
      (qtm14RootControl (qtm14ControlRootR n M) qto14B qto14A).mulVec
        (Pi.single (qtm14RootPoint n M false j fs r h) 1) =
          Pi.single (qtm14RootPoint n M false j fs r h) 1 :=
    qtm14RootControl_fixed _ (qtm14ControlRootR_involutive n M) _ _
      (by simpa only [add_comm] using qtm14Root_sum) _ rfl
  rw [qtm14Control, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qtm14Diagonal_basis]
  have hp : qtm14ControlPhase n M (qtm14RootPoint n M false i fs r h) = 1 := by cases i <;> rfl
  rw [hp, one_smul, hf]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hr]
  cases i <;> simp [qto14V, add_comm]

theorem qtm14Control_rootR (n M : Nat) (i : Bool) (fs : List qtm14Frame) (r : Tree)
    (h : qtm14QBound n (qtm14RootPointCfg true false fs r)) :
    (qtm14Control n M).mulVec (Pi.single (qtm14RootPoint n M true i fs r h) 1) =
      qto14V.conjTranspose false i • Pi.single (qtm14RootPoint n M true false fs r h) 1 +
      qto14V.conjTranspose true i • Pi.single (qtm14RootPoint n M true true fs r h) 1 := by
  have hr := qtm14RootControl_active (qtm14ControlRootR n M)
    (qtm14ControlRootR_involutive n M) qto14B qto14A
    (by simpa only [add_comm] using qtm14Root_sum) (qtm14RootPoint n M true i fs r h)
    (by rw [qtm14RootPoint_flipR]; exact qtm14RootPoint_distinct n M true i fs r h)
  rw [qtm14RootPoint_flipR] at hr
  have hf :
      (qtm14RootControl (qtm14ControlRootF n M) qto14A qto14B).mulVec
        (Pi.single (qtm14RootPoint n M true i fs r h) 1) =
          Pi.single (qtm14RootPoint n M true i fs r h) 1 :=
    qtm14RootControl_fixed _ (qtm14ControlRootF_involutive n M) _ _ qtm14Root_sum _ rfl
  rw [qtm14Control, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qtm14Diagonal_basis]
  have hp : qtm14ControlPhase n M (qtm14RootPoint n M true i fs r h) = 1 := by cases i <;> rfl
  rw [hp, one_smul, hf, hr]
  cases i <;> simp [Matrix.conjTranspose_apply, qto14V, qto14Star_A, qto14Star_B, add_comm]

def qtm14PhasePointCfg (b : Bool) (fs : List qtm14Frame) (v : Tree) : qtm14Cfg :=
  .run b ⟨if b then .enter else .leave, qtm14Phase, v, fs⟩

def qtm14PhasePoint (n M : Nat) (b : Bool) (fs : List qtm14Frame) (v : Tree)
    (h : qtm14QBound n (qtm14PhasePointCfg b fs v)) : qtm14Parked (qtm14QBoundPartial n) M :=
  .run ⟨qtm14PhasePointCfg b fs v, h⟩

theorem qtm14Control_phase (n M : Nat) (b : Bool) (fs : List qtm14Frame) (v : Tree)
    (h : qtm14QBound n (qtm14PhasePointCfg b fs v)) :
    (qtm14Control n M).mulVec (Pi.single (qtm14PhasePoint n M b fs v h) 1) =
      (if b then star qto14Omega else qto14Omega) • Pi.single (qtm14PhasePoint n M b fs v h) 1 := by
  have hf :
      (qtm14RootControl (qtm14ControlRootF n M) qto14A qto14B).mulVec
        (Pi.single (qtm14PhasePoint n M b fs v h) 1) = Pi.single (qtm14PhasePoint n M b fs v h) 1 :=
    qtm14RootControl_fixed _ (qtm14ControlRootF_involutive n M) _ _ qtm14Root_sum _ (by cases b <;> rfl)
  have hr :
      (qtm14RootControl (qtm14ControlRootR n M) qto14B qto14A).mulVec
        (Pi.single (qtm14PhasePoint n M b fs v h) 1) = Pi.single (qtm14PhasePoint n M b fs v h) 1 :=
    qtm14RootControl_fixed _ (qtm14ControlRootR_involutive n M) _ _
      (by simpa only [add_comm] using qtm14Root_sum) _ (by cases b <;> rfl)
  rw [qtm14Control, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qtm14Diagonal_basis]
  simp only [Matrix.mulVec_smul, hf, hr]
  cases b <;> rfl

theorem qtm14Control_quiet (n M : Nat) (x : qtm14Parked (qtm14QBoundPartial n) M)
    (hf : qtm14ControlRootF n M x = x) (hr : qtm14ControlRootR n M x = x)
    (hp : qtm14ControlPhase n M x = 1) :
    (qtm14Control n M).mulVec (Pi.single x 1) = Pi.single x 1 := by
  have hF := qtm14RootControl_fixed _ (qtm14ControlRootF_involutive n M)
    _ _ qtm14Root_sum x hf
  have hR := qtm14RootControl_fixed _ (qtm14ControlRootR_involutive n M)
    qto14B qto14A (by simpa only [add_comm] using qtm14Root_sum) x hr
  rw [qtm14Control, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    qtm14Diagonal_basis, hp, one_smul, hF, hR]

theorem qtm14Control_park (n M : Nat)
    (x : qtm14Terminal (qtm14QBoundPartial n)) (j : Fin M) :
    (qtm14Control n M).mulVec (Pi.single (.park x j) 1) = Pi.single (.park x j) 1 :=
  qtm14Control_quiet n M _ rfl rfl rfl

theorem qtm14QPark_agrees (n M : Nat) (hM : 0 < M)
    {x y : {c // qtm14QBound n c}} (h : (qtm14QBoundPartial n).forward x = some y) :
    qtm14QParkPerm n M hM (.run x) = .run y :=
  qtm14Park_agrees (qtm14QBoundPartial n) (qtm14FiniteComplement (qtm14QBoundPartial n)) M hM h

theorem qtm14QuantumStep_edge (n M : Nat) (hM : 0 < M)
    {x y : {c // qtm14QBound n c}} (h : (qtm14QBoundPartial n).forward x = some y) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (.run x) 1) =
      (qtm14Control n M).mulVec (Pi.single (.run y) 1) := by
  rw [qtm14QuantumStep, ← Matrix.mulVec_mulVec, qtm14PermMatrix_basis, qtm14QPark_agrees n M hM h]

end

end Gat
end TreeCalculus
