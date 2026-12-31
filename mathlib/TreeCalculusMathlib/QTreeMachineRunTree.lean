/-
# Finite locally checked synchronized source execution trees

**qtm14RunTree** records finite actual source control, with ordinary typed
edges, the exact two root coefficients, phase, the outer return and labelled
undefined-edge failure. It contains no whole-power matrix equality premise.
**qtm14QEdge_output** preserves the source output-program boundary.

Not proved here. Existence of these finite trees for every clocked source
input and their soundness for the bounded advancing matrix remain separate
proofs. Failure labels retain their actual complete terminal configuration.
-/
import TreeCalculusMathlib.QTreeMachineSourcePreserve

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

inductive qtm14RunTree : qtm14QState → Nat → Type where
  | returned (p : qtm14TimedProg) (x : Tree) :
      qtm14RunTree (qtm14QDone false p (.done p) x) 1
  | failed (s : qtm14QState) (T : Nat)
      (hs : qtm14QStep (qtm14QState_cfg s) = none)
      (hz : qtm14QState_outcome s = 0) : qtm14RunTree s T
  | plain {s t : qtm14QState} (h : qtm14QEdge s t 1) (hp : qtm14QEdgePlain h)
      {T : Nat} : qtm14RunTree t T → qtm14RunTree s (T + 1)
  | root (b i : Bool) (r : Tree) (k : qtm14QContext b qtm14TRoot) {T : Nat} :
      qtm14RunTree (qtm14QDone b _ k (qtm14RootValue false r)) T →
      qtm14RunTree (qtm14QDone b _ k (qtm14RootValue true r)) T →
      qtm14RunTree (qtm14QCall b _ k (qtm14RootValue i r)) (T + 1)
  | phase (b : Bool) (v : Tree) (k : qtm14QContext b qtm14TPhase) {T : Nat} :
      qtm14RunTree (qtm14QDone b _ k v) T → qtm14RunTree (qtm14QCall b _ k v) (T + 1)

theorem qtm14QEdge_output {s t : qtm14QState} {a : ℂ} (h : qtm14QEdge s t a) :
    qtm14QContext_out s.context = qtm14QContext_out t.context := by
  cases h <;> rfl

def qtm14RunTree_bound {s : qtm14QState} {T : Nat} (r : qtm14RunTree s T) : Nat :=
  let here := (qtm14CfgCode (qtm14QCanon (qtm14QState_cfg s))).size
  match r with
  | .returned p x => max here (qtm14CfgCode (.ret (qtm14Rev (qto14Code p.prog)) x)).size
  | .failed _ _ _ _ => here
  | .plain _ _ child => max here (qtm14RunTree_bound child)
  | .root _ _ _ _ left right => max here (max (qtm14RunTree_bound left) (qtm14RunTree_bound right))
  | .phase _ _ _ child => max here (qtm14RunTree_bound child)

theorem qtm14RunTree_bound_source {s : qtm14QState} {T : Nat} (r : qtm14RunTree s T) :
    qtm14QBound (qtm14RunTree_bound r) (qtm14QState_cfg s) := by
  cases r <;> simp [qtm14QBound, qtm14CfgBound, qtm14RunTree_bound]

end Gat
end TreeCalculus
