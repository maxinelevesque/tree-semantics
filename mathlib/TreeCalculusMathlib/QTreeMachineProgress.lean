/-
# Local source progress, with explicit zero outcomes at undefined edges

**qtm14QProgress** classifies one actual source control point: a return,
an ordinary edge, a root block, a phase block, or a labelled undefined
edge whose independently defined residual is zero. **qtm14QProgress_all**
derives this classification for every structurally clocked source and
typed continuation, including both tri entry and exit shape checks.

Not proved here. This local classification is not a matrix-power equation.
The decreasing clock, finite execution trees and bounded quantum evolution
must still be connected in the synchronized correctness theorem.
-/
import TreeCalculusMathlib.QTreeMachineProgramView
import TreeCalculusMathlib.QTreeMachineSourceQuantum

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

inductive qtm14QProgress : qtm14QState → Prop where
  | returned (p : qtm14TimedProg) (x : Tree) :
      qtm14QProgress (qtm14QDone false p (.done p) x)
  | failed (s : qtm14QState)
      (hs : qtm14QStep (qtm14QState_cfg s) = none)
      (hz : qtm14QState_outcome s = 0) : qtm14QProgress s
  | plain {s t : qtm14QState} (h : qtm14QEdge s t 1) (hp : qtm14QEdgePlain h) : qtm14QProgress s
  | root (b i : Bool) (r : Tree) (k : qtm14QContext b qtm14TRoot) :
      qtm14QProgress (qtm14QCall b _ k (qtm14RootValue i r))
  | phase (b : Bool) (v : Tree) (k : qtm14QContext b qtm14TPhase) :
      qtm14QProgress (qtm14QCall b _ k v)

private theorem qtm14Tri_row_leaf (A B C : qto14Op) :
    (qto14Tri A B C).row .leaf = 0 := by
  change (qto14Dagger (qto14Tri A B C)).column .leaf = 0
  rw [qtm14Tri_dagger, qto14Tri_column]
  rfl

private theorem qtm14Tri_row_stem (A B C : qto14Op) (t : Tree) :
    (qto14Tri A B C).row (.stem t) = 0 := by
  change (qto14Dagger (qto14Tri A B C)).column (.stem t) = 0
  rw [qtm14Tri_dagger, qto14Tri_column]
  rfl

macro "qtm14_progress_fail" : tactic => `(tactic|
  exact qtm14QProgress.failed _ (by
    simp_all [qtm14QState_cfg, qtm14QCall, qtm14QDone, qtm14CallMode, qtm14DoneMode,
      qtm14QContext_frames, qtm14TimedBody, qtm14TimedRot, qtm14TimedTri,
      qtm14TStem, qtm14TPush, qtm14TRoot, qto14Code, qto14BodyCode,
      qto14Marker, qto14IsQuantumBody, qto14RotProg, qto14TriProg,
      qtm14QStep, qtm14WireNext, qtm14GateAt, qtm14Root, qtm14Phase,
      qtm14Step, qtm14Plain, qtm14Down, qtm14Up, qtm14Back, qtm14Unback]) (by
    simp only [qtm14QOutcome_call, qtm14QOutcome_done]
    simp_all [qtm14QContext_kernel,
      qtm14ExecDenote, qtm14TimedBody, qtm14TimedRot, qtm14TimedTri,
      qtm14TStem, qtm14TPush, qtm14TRoot, qto14RotProg, qto14TriProg,
      qto14Denote, qto14BodyDenote, qto14Dagger_comp, qtm14Tri_dagger,
      qto14Gate_dagger, qto14Root, qto14Gate, qto14Unport, qto14Bit,
      qto14PortKernel, qto14PortPartial, qto14Dagger, qto14Fiber,
      qto14Rot, qto14Second_dagger, qto14Second, qto14PartialKernel_reverse,
      qto14Comp, qto14PartialKernel, qto14PartialColumn, qto14Partial_reverse,
      qto14StemPartial, qto14PushPartial, qto14RotPartial, qto14Partial_comp,
      qto14TriplePartial, qto14Untriple, qto14Partial_equiv,
      qto14PartialKernel_comp, qtm14RotRestore, qto14Tri_column,
      qto14Shape, qto14ShapeProjection, qto14Projection_column,
      qtm14Tri_row_leaf, qtm14Tri_row_stem,
      Bool.false_eq_true]))

set_option maxHeartbeats 800000 in
theorem qtm14QProgress_all (s : qtm14QState) : qtm14QProgress s := by
  rcases s with ⟨b, p, m, k, v⟩
  cases b with
  | false =>
    cases m with
    | enter =>
      change qtm14QProgress (qtm14QCall false p k v)
      cases qtm14ProgramViewOf p with
      | stem => exact .plain (.stemF k v) (by qtm14_plain)
      | push u => exact .plain (.pushF u k v) (by qtm14_plain)
      | root =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork a r =>
          cases a with
          | leaf => qtm14_progress_fail
          | stem t =>
            cases t with
            | leaf => qtm14_progress_fail
            | stem t =>
              cases t with
              | leaf => exact .root false true r k
              | stem t => qtm14_progress_fail
              | fork t u => qtm14_progress_fail
            | fork t u => qtm14_progress_fail
          | fork t u =>
            cases t <;> cases u
            all_goals first | exact .root false false r k | qtm14_progress_fail
      | phase => exact .phase false v k
      | rot p =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u z =>
          cases z with
          | leaf => qtm14_progress_fail
          | stem t => qtm14_progress_fail
          | fork v w => exact .plain (.rotF p u v w k) (by qtm14_plain)
      | seq p q => exact .plain (.seqF p q v k) (by qtm14_plain)
      | tri a c d hac had =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => exact .plain (.triL false a c d hac had r k) (by qtm14_plain)
          | stem t => exact .plain (.triS false a c d hac had t r k) (by qtm14_plain)
          | fork t u => exact .plain (.triF false a c d hac had t u r k) (by qtm14_plain)
      | backward body t h => exact .plain (.bwF body t h v k) (by qtm14_plain)
    | leave =>
      change qtm14QProgress (qtm14QDone false p k v)
      cases k with
      | done p => exact .returned p v
      | rot _ _ w k => exact .plain (.rotDoneF p w v k) (by qtm14_plain)
      | seqA _ _ q k => exact .plain (.seqMidF p q v k) (by qtm14_plain)
      | seqB _ a _ k => exact .plain (.seqDoneF a p v k) (by qtm14_plain)
      | triL _ _ c d hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => exact .plain (.triDoneL false p c d hac had r k) (by qtm14_plain)
          | stem t => qtm14_progress_fail
          | fork t u => qtm14_progress_fail
      | triS _ a _ d hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => qtm14_progress_fail
          | stem t => exact .plain (.triDoneS false a p d hac had t r k) (by qtm14_plain)
          | fork t u => qtm14_progress_fail
      | triF _ a c _ hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => qtm14_progress_fail
          | stem t => qtm14_progress_fail
          | fork t u => exact .plain (.triDoneF false a c p hac had t u r k) (by qtm14_plain)
      | bw _ body t h k => exact .plain (.bwDone false body t h v k) (by qtm14_plain)
  | true =>
    cases m with
    | leave =>
      change qtm14QProgress (qtm14QCall true p k v)
      cases qtm14ProgramViewOf p with
      | stem =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem x => exact .plain (.stemR k x) (by qtm14_plain)
        | fork x y => qtm14_progress_fail
      | push u =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem x => qtm14_progress_fail
        | fork w x =>
          by_cases h : w = u
          · subst w; exact .plain (.pushR u k x) (by qtm14_plain)
          · qtm14_progress_fail
      | root =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork a r =>
          cases a with
          | leaf => qtm14_progress_fail
          | stem t =>
            cases t with
            | leaf => qtm14_progress_fail
            | stem t =>
              cases t with
              | leaf => exact .root true true r k
              | stem t => qtm14_progress_fail
              | fork t u => qtm14_progress_fail
            | fork t u => qtm14_progress_fail
          | fork t u =>
            cases t <;> cases u
            all_goals first | exact .root true false r k | qtm14_progress_fail
      | phase => exact .phase true v k
      | rot p =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork w y => exact .plain (.rotR p w y k) (by qtm14_plain)
      | seq p q => exact .plain (.seqR p q v k) (by qtm14_plain)
      | tri a c d hac had =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => exact .plain (.triL true a c d hac had r k) (by qtm14_plain)
          | stem t => exact .plain (.triS true a c d hac had t r k) (by qtm14_plain)
          | fork t u => exact .plain (.triF true a c d hac had t u r k) (by qtm14_plain)
      | backward body t h => exact .plain (.bwR body t h v k) (by qtm14_plain)
    | enter =>
      change qtm14QProgress (qtm14QDone true p k v)
      cases k with
      | rot _ _ w k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u v => exact .plain (.rotDoneR p u v w k) (by qtm14_plain)
      | seqA _ _ q k => exact .plain (.seqDoneR p q v k) (by qtm14_plain)
      | seqB _ a _ k => exact .plain (.seqMidR a p v k) (by qtm14_plain)
      | triL _ _ c d hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => exact .plain (.triDoneL true p c d hac had r k) (by qtm14_plain)
          | stem t => qtm14_progress_fail
          | fork t u => qtm14_progress_fail
      | triS _ a _ d hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => qtm14_progress_fail
          | stem t => exact .plain (.triDoneS true a p d hac had t r k) (by qtm14_plain)
          | fork t u => qtm14_progress_fail
      | triF _ a c _ hac had k =>
        cases v with
        | leaf => qtm14_progress_fail
        | stem t => qtm14_progress_fail
        | fork u r =>
          cases u with
          | leaf => qtm14_progress_fail
          | stem t => qtm14_progress_fail
          | fork t u => exact .plain (.triDoneF true a c p hac had t u r k) (by qtm14_plain)
      | bw _ body t h k => exact .plain (.bwDone true body t h v k) (by qtm14_plain)

end Gat
end TreeCalculus
