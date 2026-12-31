/-
# Independently defined source residual kernels for typed continuations

**qtm14QContext_kernel** interprets the retained source contexts by actual
loop-free tree operators, including opposite-order inverse sequencing and
both tri exit filters. **qtm14Residual** is the remaining source operator
at a typed control point. **qtm14Residual_source** and
**qtm14Residual_return** identify its outer boundaries.

Not proved here. Residual preservation and the decreasing live-time measure
must still be connected to actual controlled matrix transitions before a
synchronized source correctness theorem follows.
-/
import TreeCalculusMathlib.QTreeMachineContext
import TreeCalculusMathlib.QTreeOperatorsDenote

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

/-- Recover the original rot input from the selected child's input and retained w. -/
def qtm14RotRestore (w : Tree) : qto14Partial Tree Tree :=
  qto14Partial_comp (qto14Partial_reverse qto14RotPartial) (qto14PushPartial w)

theorem qtm14RotRestore_forward (u v w : Tree) :
    (qtm14RotRestore w).forward (.fork u v) = some (.fork u (.fork v w)) := rfl

noncomputable def qtm14QContext_kernel :
    {b : Bool} → {p : qtm14TimedProg} → qtm14QContext b p → qto14Op
  | _, _, .done _ => qto14Identity Tree
  | _, _, .rot b _ w k => qto14Comp (qtm14QContext_kernel k)
      (qto14PartialKernel (if b then qtm14RotRestore w else qto14PushPartial w))
  | _, _, .seqA b _ q k => qto14Comp (qtm14QContext_kernel k)
      (if b then qto14Identity Tree else qto14Denote q.prog)
  | _, _, .seqB b p _ k => qto14Comp (qtm14QContext_kernel k)
      (if b then qto14Dagger (qto14Denote p.prog) else qto14Identity Tree)
  | _, _, .triL _ _ _ _ _ _ k => qto14Comp (qtm14QContext_kernel k) (qto14ShapeProjection 0)
  | _, _, .triS _ _ _ _ _ _ k => qto14Comp (qtm14QContext_kernel k) (qto14ShapeProjection 1)
  | _, _, .triF _ _ _ _ _ _ k => qto14Comp (qtm14QContext_kernel k) (qto14ShapeProjection 2)
  | _, _, .bw _ _ _ _ k => qtm14QContext_kernel k

def qtm14CallMode (b : Bool) : qtm14Mode := if b then .leave else .enter

def qtm14DoneMode (b : Bool) : qtm14Mode := if b then .enter else .leave

noncomputable def qtm14ExecDenote (b : Bool) (p : qto14Prog) : qto14Op :=
  if b then qto14Dagger (qto14Denote p) else qto14Denote p

noncomputable def qtm14Residual {b : Bool} {p : qtm14TimedProg}
    (k : qtm14QContext b p) (m : qtm14Mode) : qto14Op :=
  if m = qtm14CallMode b then qto14Comp (qtm14QContext_kernel k) (qtm14ExecDenote b p.prog)
  else qtm14QContext_kernel k

structure qtm14QState where
  backward : Bool
  prog : qtm14TimedProg
  mode : qtm14Mode
  context : qtm14QContext backward prog
  value : Tree

def qtm14QState_cfg (s : qtm14QState) : qtm14Cfg :=
  .run s.backward ⟨s.mode, qto14Code s.prog.prog, s.value, qtm14QContext_frames s.context⟩

noncomputable def qtm14QState_outcome (s : qtm14QState) : qto14Vec Tree :=
  (qtm14Residual s.context s.mode).column s.value

theorem qtm14Residual_source (p : qtm14TimedProg) (x : Tree) :
    (qtm14Residual (.done p) .enter).column x = (qto14Denote p.prog).column x := by
  change qto14Action (qto14Identity Tree) ((qto14Denote p.prog).column x) = _
  rw [qto14Identity_action]
  rfl

theorem qtm14Residual_return (p : qtm14TimedProg) (x : Tree) :
    (qtm14Residual (.done p) .leave).column x = Finsupp.single x 1 := rfl

theorem qtm14Residual_bw_false (body : qto14Body) (t : Nat) (h : qtm14BodyClock body t)
    (k : qtm14QContext false (qtm14TimedBack body t h)) :
    qtm14Residual k .enter = qtm14Residual (.bw true body t h k) .leave := rfl

theorem qtm14Residual_bw_true (body : qto14Body) (t : Nat) (h : qtm14BodyClock body t)
    (k : qtm14QContext true (qtm14TimedBack body t h)) :
    qtm14Residual k .leave = qtm14Residual (.bw false body t h k) .enter := by
  simp only [qtm14Residual, qtm14CallMode, qtm14QContext_kernel, qtm14ExecDenote,
    qtm14TimedBody, qtm14TimedBack, qto14Denote, Bool.false_eq_true, ↓reduceIte, qto14Dagger_involutive]

theorem qtm14Residual_bw_done (b : Bool) (body : qto14Body) (t : Nat) (h : qtm14BodyClock body t)
    (k : qtm14QContext (!b) (qtm14TimedBack body t h)) :
    qtm14Residual (.bw b body t h k) (qtm14DoneMode b) =
      qtm14Residual k (qtm14DoneMode (!b)) := by
  cases b <;> rfl

end Gat
end TreeCalculus
