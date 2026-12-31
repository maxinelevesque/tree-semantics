/-
# Computable complete-register bounds for the actual retimed interpreter

Each actual typed source edge increases a concrete program/value/frame
weight by at most sixteen. Induction over the existing finite execution
tree bounds its entire maximum, independent of the existence-selected
tree. Thus the old qtm14SourceBound is bounded by an executable expression
in the actual expanded program, actual clock, and input-tree size.

Not proved here. The deliberately loose exponential bound is not an
efficient hardware implementation. The interpreter comparison still uses
its explicit success projection; it does not become the schedule's full
vector theorem or identify interpreter failure histories with the separate
finite labelled-contraction channel. No unbounded termination follows.
-/
import TreeCalculusMathlib.QTreeSyncPushMachine

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

/-- All current program, value and lossless frames are charged. The ten
extra nodes cover both physical modes and the execution-polarity bit. -/
def qspMachineWeight (s : qtm14QState) : Nat :=
  (qto14Code s.prog.prog).size + s.value.size +
    (qtm14FramesCode (qtm14QContext_frames s.context)).size + 10

theorem qspMachineHere_le (s : qtm14QState) :
    (qtm14CfgCode (qtm14QCanon (qtm14QState_cfg s))).size ≤ qspMachineWeight s := by
  rcases s with ⟨b, p, m, k, v⟩
  cases b <;> cases m <;>
    simp [qspMachineWeight, qtm14QState_cfg, qtm14QCanon, qtm14CfgCode,
      qtm14BitCode, qtm14ModeCode, Tree.size] <;> omega

/-- This is checked on the actual typed control edges, including both root
outputs, retained rot data, both sequencing polarities and all tri frames. -/
theorem qspMachineEdge_weight {s t : qtm14QState} {a : ℂ} (h : qtm14QEdge s t a) :
    qspMachineWeight t ≤ 16 * qspMachineWeight s := by
  cases h
  all_goals try (cases ‹Bool›)
  all_goals try (cases ‹Bool›)
  all_goals try (cases ‹Bool›)
  all_goals try (cases ‹qto14Body›)
  all_goals simp [qspMachineWeight, qtm14QCall, qtm14QDone,
    qtm14QContext_frames, qtm14FramesCode, qtm14FrameCode,
    qtm14TimedBody, qtm14TimedBack, qtm14TimedRot, qtm14TimedSeq,
    qtm14TimedTri, qtm14TStem, qtm14TPush, qtm14TRoot, qtm14TPhase,
    qto14Code, qto14BodyCode, qto14Marker, qto14IsQuantumBody,
    qto14RotProg, qto14SeqProg, qto14TriProg, qtm14RootValue, Tree.size]
  all_goals omega

theorem qspMachineReverseCode_size (p : qto14Prog) :
    (qtm14Rev (qto14Code p)).size ≤ (qto14Code p).size + 1 := by
  rw [qtm14MachineCode_reverse]
  cases p with
  | mk b body =>
    cases b <;> cases body <;>
      simp [qto14SyntaxReverse, qto14Code, qto14BodyCode, qto14Marker,
        qto14IsQuantumBody, Tree.size] <;> omega

theorem qspMachineReturn_le (p : qtm14TimedProg) (x : Tree) :
    (qtm14CfgCode (.ret (qtm14Rev (qto14Code p.prog)) x)).size ≤
      qspMachineWeight (qtm14QDone false p (.done p) x) := by
  have h := qspMachineReverseCode_size p.prog
  simp only [qtm14CfgCode, Tree.size, qspMachineWeight, qtm14QDone,
    qtm14QContext_frames, qtm14FramesCode]
  omega

def qspMachineBudget (s : qtm14QState) (T : Nat) : Nat :=
  16 ^ (T + 1) * qspMachineWeight s

theorem qspMachineWeight_budget (s : qtm14QState) (T : Nat) :
    qspMachineWeight s ≤ qspMachineBudget s T :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 16))

theorem qspMachineBudget_edge {s t : qtm14QState} {a : ℂ}
    (h : qtm14QEdge s t a) (T : Nat) :
    qspMachineBudget t T ≤ qspMachineBudget s (T + 1) := by
  calc
    16 ^ (T + 1) * qspMachineWeight t ≤
        16 ^ (T + 1) * (16 * qspMachineWeight s) :=
      Nat.mul_le_mul_left _ (qspMachineEdge_weight h)
    _ = 16 ^ (T + 1 + 1) * qspMachineWeight s := by
      simp only [Nat.pow_succ]
      ac_rfl

/-- The existing maximum includes every internal configuration and the
actual returned boundary, in BOTH coherent branches of every root. -/
theorem qspRunTree_computable_bound {s : qtm14QState} {T : Nat}
    (r : qtm14RunTree s T) : qtm14RunTree_bound r ≤ qspMachineBudget s T := by
  induction r with
  | returned p x =>
    exact max_le
      ((qspMachineHere_le _).trans (qspMachineWeight_budget _ _))
      ((qspMachineReturn_le p x).trans (qspMachineWeight_budget _ _))
  | failed s T hs hz =>
    exact (qspMachineHere_le s).trans (qspMachineWeight_budget s T)
  | @plain s t h hp T child ih =>
    exact max_le
      ((qspMachineHere_le s).trans (qspMachineWeight_budget s _))
      (ih.trans (qspMachineBudget_edge h T))
  | @root b i r k T left right ih0 ih1 =>
    exact max_le
      ((qspMachineHere_le _).trans (qspMachineWeight_budget _ _))
      (max_le
        (ih0.trans (qspMachineBudget_edge (qtm14QEdge.root b i false r k) T))
        (ih1.trans (qspMachineBudget_edge (qtm14QEdge.root b i true r k) T)))
  | @phase b v k T child ih =>
    exact max_le
      ((qspMachineHere_le _).trans (qspMachineWeight_budget _ _))
      (ih.trans (qspMachineBudget_edge (qtm14QEdge.phase b v k) T))

/-- Computable, without extracting or evaluating the selected run tree. -/
def qspSourceRegisterBound (p : qtm14TimedProg) (x : Tree) : Nat :=
  16 ^ (p.ticks + 2) * ((qto14Code p.prog).size + x.size + 11)

theorem qspSourceBound_le (p : qtm14TimedProg) (x : Tree) :
    qtm14SourceBound p x ≤ qspSourceRegisterBound p x := by
  apply max_le
  · have hb := qspRunTree_computable_bound (qtm14SourceExecution p x)
    simp only [qspMachineBudget, qspMachineWeight, qtm14QCall,
      qtm14QContext_frames, qtm14FramesCode, Tree.size, Nat.add_assoc] at hb
    unfold qspSourceRegisterBound
    rw [Nat.add_assoc]
    exact hb
  · have h : (qtm14CfgCode (.entry (qto14Code p.prog) x)).size ≤
        (qto14Code p.prog).size + x.size + 11 := by
      simp [qtm14CfgCode, Tree.size]
      omega
    exact h.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 16)))

/-- A single computed complete-register bound for all coherent data inputs. -/
def qspComputedMachineBound {n : Nat} (p : qspSource n) (r : Tree) : Nat :=
  16 ^ qspMachineObservation p *
    ((qto14Code (qspMachineProgram p).prog).size + 4 * n + r.size + 11)

theorem qspComputedMachineBound_valid {n : Nat} (p : qspSource n) (r : Tree)
    (x : qspBits n) :
    qtm14SourceBound (qspMachineProgram p) (qspEncode n x r) ≤ qspComputedMachineBound p r := by
  simpa [qspSourceRegisterBound, qspComputedMachineBound, qspMachineObservation,
    qspEncode_size, Nat.add_assoc] using
    qspSourceBound_le (qspMachineProgram p) (qspEncode n x r)

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qspComputedIndexDecEq (B M : Nat) :
    DecidableEq (qtm14Parked (qtm14QBoundPartial B) M) := Classical.decEq _

/-- Same actual interpreter and success projection, now with the explicit
computed bound rather than a bound-existence hypothesis. -/
theorem qspComputedMachine_power {n : Nat} (p : qspSource n) (r : Tree)
    (v : qspBits n → ℂ) (M : Nat) (hM : 0 < M) (hT : qspMachineObservation p < M) :
    qtm14ReturnProjection (qspComputedMachineBound p r) M
      (qtm14Rev (qto14Code (qspMachineProgram p).prog))
      (((qtm14QuantumStep (qspComputedMachineBound p r) M hM) ^ qspMachineObservation p).mulVec
        (qspMachineEntry p r v (qspComputedMachineBound p r) M
          (qspComputedMachineBound_valid p r))) = qspTreeVector n r ((qspDenote p).mulVec v) :=
  qspMachine_power p r v _ M (qspComputedMachineBound_valid p r) hM hT

theorem qspComputedExample_interference (r : Tree) :
    qtm14ReturnProjection (qspComputedMachineBound qspExample r) 228
      (qtm14Rev (qto14Code (qspMachineProgram qspExample).prog))
      (((qtm14QuantumStep (qspComputedMachineBound qspExample r) 228 (by decide)) ^ 227).mulVec
        (qspMachineEntry qspExample r (qspFour 1 0 0 (-1))
          (qspComputedMachineBound qspExample r) 228
          (qspComputedMachineBound_valid qspExample r))) =
      qspTreeVector 2 r (qspFour 0 (-Complex.I) (-Complex.I) 0) := by
  have h := qspComputedMachine_power qspExample r (qspFour 1 0 0 (-1)) 228
    (by decide) (by decide)
  rw [qspMachineExample_times.2, qspExample_interference] at h
  exact h

end
end Gat
end TreeCalculus
