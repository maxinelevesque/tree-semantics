/-
# Whole advancing matrix columns for the typed root and phase edges

**qtm14QRoot_matrix** proves the exact two-coefficient V/V-dagger column
of the actual bounded Ustep=C*P, with both endpoints retained.
**qtm14QPhase_matrix** proves its global omega/conjugate-omega column.

Not proved here. These are complete single-step matrix columns. The
synchronized finite execution theorem still requires the clocked tree,
full-register bounds and labelled parking argument.
-/
import TreeCalculusMathlib.QTreeMachineTypedActual

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

noncomputable section

attribute [local instance] qtm14QCfgFintype qtm14QParkFintype
local instance qtm14TypedQuantumIndexDecEq (n M : Nat) : DecidableEq (qtm14Parked (qtm14QBoundPartial n) M) := Classical.decEq _

theorem qtm14QuantumStep_wire (n M : Nat) (hM : 0 < M) {c d : qtm14Cfg}
    (hw : qtm14WireNext c = some d) (hc : qtm14QBound n c) (hd : qtm14QBound n d) :
    (qtm14QuantumStep n M hM).mulVec (Pi.single (.run ⟨c, hc⟩) 1) =
      (qtm14Control n M).mulVec (Pi.single (.run ⟨d, hd⟩) 1) := by
  apply qtm14QuantumStep_edge
  have he := qtm14QStep_wire hw
  change qtm14RestrictForward qtm14QPartial (qtm14QBound n) _ = _
  simp [qtm14RestrictForward, qtm14QPartial, he, hd]

theorem qtm14QRoot_matrix (n M : Nat) (hM : 0 < M) (b i : Bool) (r : Tree)
    (k : qtm14QContext b qtm14TRoot)
    (hs : qtm14QBound n (qtm14QState_cfg (qtm14QCall b _ k (qtm14RootValue i r))))
    (h0 : qtm14QBound n (qtm14QState_cfg (qtm14QDone b _ k (qtm14RootValue false r))))
    (h1 : qtm14QBound n (qtm14QState_cfg (qtm14QDone b _ k (qtm14RootValue true r)))) :
    (qtm14QuantumStep n M hM).mulVec
        (Pi.single (qtm14QState_point n M (qtm14QCall b _ k (qtm14RootValue i r)) hs) 1) =
      (if b then qto14V.conjTranspose else qto14V) false i •
        Pi.single (qtm14QState_point n M (qtm14QDone b _ k (qtm14RootValue false r)) h0) 1 +
      (if b then qto14V.conjTranspose else qto14V) true i •
        Pi.single (qtm14QState_point n M (qtm14QDone b _ k (qtm14RootValue true r)) h1) 1 := by
  have hw : qtm14WireNext (qtm14QState_cfg (qtm14QCall b _ k (qtm14RootValue i r))) =
      some (qtm14QState_cfg (qtm14QDone b _ k (qtm14RootValue i r))) :=
    qtm14Root_wire b i r (qtm14QContext_frames k)
  have hd : qtm14QBound n (qtm14QState_cfg (qtm14QDone b _ k (qtm14RootValue i r))) := by
    cases i
    · exact h0
    · exact h1
  simp only [qtm14QState_point]
  rw [qtm14QuantumStep_wire n M hM hw hs hd]
  cases b
  · exact qtm14Control_rootF n M i (qtm14QContext_frames k) r h0
  · exact qtm14Control_rootR n M i (qtm14QContext_frames k) r h0

theorem qtm14QPhase_matrix (n M : Nat) (hM : 0 < M) (b : Bool) (v : Tree)
    (k : qtm14QContext b qtm14TPhase)
    (hs : qtm14QBound n (qtm14QState_cfg (qtm14QCall b _ k v)))
    (ht : qtm14QBound n (qtm14QState_cfg (qtm14QDone b _ k v))) :
    (qtm14QuantumStep n M hM).mulVec
        (Pi.single (qtm14QState_point n M (qtm14QCall b _ k v) hs) 1) =
      (if b then star qto14Omega else qto14Omega) •
        Pi.single (qtm14QState_point n M (qtm14QDone b _ k v) ht) 1 := by
  have hw : qtm14WireNext (qtm14QState_cfg (qtm14QCall b _ k v)) =
      some (qtm14QState_cfg (qtm14QDone b _ k v)) :=
    qtm14Phase_wire b v (qtm14QContext_frames k)
  simp only [qtm14QState_point]
  rw [qtm14QuantumStep_wire n M hM hw hs ht]
  exact qtm14Control_phase n M b (qtm14QContext_frames k) v ht

end

end Gat
end TreeCalculus
