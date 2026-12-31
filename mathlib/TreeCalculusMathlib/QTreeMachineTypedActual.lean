/-
# Typed ordinary control edges are actual advancing matrix columns

**qtm14QEdgePlain_step** erases each ordinary typed edge to the actual
executable QStep. **qtm14QEdgePlain_quiet** proves its target is outside
all controlled gate blocks. **qtm14QEdgePlain_matrix** identifies the
whole actual bounded matrix column, retaining explicit endpoint bounds.

Not proved here. Root and phase columns, residual conservation, labelled
failure propagation and the final synchronized induction are separate.
-/
import TreeCalculusMathlib.QTreeMachineTyped
import TreeCalculusMathlib.QTreeMachineControlBasis
import TreeCalculusMathlib.QTreeMachineClassicalColumn

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

def qtm14QEdgePlain {s t : qtm14QState} {a : ℂ} (_h : qtm14QEdge s t a) : Prop :=
  qtm14Step (qtm14QState_cfg s) = some (qtm14QState_cfg t)

macro "qtm14_plain" : tactic => `(tactic|
  first
  | rfl
  | (try cases ‹Bool›
     all_goals try cases ‹qto14Body›
     all_goals simp [qtm14QEdgePlain, qtm14QState_cfg, qtm14QCall, qtm14QDone,
       qtm14CallMode, qtm14DoneMode, qtm14QContext_frames,
       qtm14TimedBody, qtm14TimedBack, qtm14TimedRot, qtm14TimedSeq, qtm14TimedTri,
       qtm14TStem, qtm14TPush, qto14Code, qto14BodyCode, qto14Marker,
       qto14IsQuantumBody, qto14RotProg, qto14SeqProg, qto14TriProg,
       qtm14Step, qtm14Plain, qtm14Down, qtm14Up, qtm14Unback, qtm14Back]))

@[simp] theorem qtm14QEdgePlain_root (b i j : Bool) (r : Tree)
    (k : qtm14QContext b qtm14TRoot) : ¬ qtm14QEdgePlain (.root b i j r k) := by
  intro hp
  have hn := (qtm14Wire_disjoint (qtm14Root_wire b i r (qtm14QContext_frames k))).1
  change qtm14Step (qtm14QState_cfg (qtm14QCall b _ k (qtm14RootValue i r))) = none at hn
  change qtm14Step (qtm14QState_cfg (qtm14QCall b _ k (qtm14RootValue i r))) = some _ at hp
  rw [hn] at hp
  cases hp

@[simp] theorem qtm14QEdgePlain_phase (b : Bool) (v : Tree)
    (k : qtm14QContext b qtm14TPhase) : ¬ qtm14QEdgePlain (.phase b v k) := by
  intro hp
  have hn := (qtm14Wire_disjoint (qtm14Phase_wire b v (qtm14QContext_frames k))).1
  change qtm14Step (qtm14QState_cfg (qtm14QCall b _ k v)) = none at hn
  change qtm14Step (qtm14QState_cfg (qtm14QCall b _ k v)) = some _ at hp
  rw [hn] at hp
  cases hp

theorem qtm14QEdgePlain_step {s t : qtm14QState} {a : ℂ}
    (h : qtm14QEdge s t a) (hp : qtm14QEdgePlain h) :
    qtm14QStep (qtm14QState_cfg s) = some (qtm14QState_cfg t) :=
  qtm14QStep_classical hp

theorem qtm14QEdgePlain_quiet {s t : qtm14QState} {a : ℂ}
    (h : qtm14QEdge s t a) (hp : qtm14QEdgePlain h) :
    qtm14RootFlipF (qtm14QState_cfg t) = qtm14QState_cfg t ∧
      qtm14RootFlipR (qtm14QState_cfg t) = qtm14QState_cfg t ∧
      qtm14PhasePort (qtm14QState_cfg t) = none :=
  qtm14ClassicalTarget_quiet hp

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14TypedActualIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

def qtm14QState_point (n M : Nat) (s : qtm14QState) (h : qtm14QBound n (qtm14QState_cfg s)) :
    qtm14Parked (qtm14QBoundPartial n) M := .run ⟨qtm14QState_cfg s, h⟩

theorem qtm14QEdgePlain_matrix (n M : Nat) (hM : 0 < M) {s t : qtm14QState} {a : ℂ}
    (h : qtm14QEdge s t a) (hp : qtm14QEdgePlain h)
    (hs : qtm14QBound n (qtm14QState_cfg s)) (ht : qtm14QBound n (qtm14QState_cfg t)) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (qtm14QState_point n M s hs) 1) =
      Pi.single (qtm14QState_point n M t ht) 1 := by
  change (qtm14QuantumStep n M hM).mulVec (Pi.single (.run ⟨qtm14QState_cfg s, hs⟩) 1) =
    Pi.single (.run ⟨qtm14QState_cfg t, ht⟩) 1
  exact qtm14ClassicalStep_matrix n M hM hp hs ht

end

end Gat
end TreeCalculus
