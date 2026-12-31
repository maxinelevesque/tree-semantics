/-
# Timed quantum source control edges with actual lossless continuations

**qtm14QCall**, **qtm14QDone** expose the two physical execution polarities.
**qtm14QEdge** lists the local source control edges, including both Bw
boundaries and the actual V/V-dagger root coefficients.
**qtm14QState_ticks** counts live transitions left before the outer return;
**qtm14QEdge_ticks** proves it decreases by exactly one on every typed edge.

Not proved here. The listed typed edges must be connected to the actual
finite controlled matrix step and its whole-column support. This is not
an assumed whole-execution source-denotation equation.
-/
import TreeCalculusMathlib.QTreeMachineResidual

namespace TreeCalculus
namespace Gat

open _root_.TreeCalculus.Tree

def qtm14TStem : qtm14TimedProg := qtm14TimedBody .stem 1 .stem

def qtm14TPush (u : Tree) : qtm14TimedProg := qtm14TimedBody (.push u) 1 (.push u)

def qtm14TRoot : qtm14TimedProg := qtm14TimedBody .root 1 .root

def qtm14TPhase : qtm14TimedProg := qtm14TimedBody .phase 1 .phase

def qtm14QCall (b : Bool) (p : qtm14TimedProg) (k : qtm14QContext b p) (v : Tree) : qtm14QState :=
  ⟨b, p, qtm14CallMode b, k, v⟩

def qtm14QDone (b : Bool) (p : qtm14TimedProg) (k : qtm14QContext b p) (v : Tree) : qtm14QState :=
  ⟨b, p, qtm14DoneMode b, k, v⟩

def qtm14QState_ticks (s : qtm14QState) : Nat :=
  (if s.mode = qtm14CallMode s.backward then s.prog.ticks else 0) + qtm14QContext_ticks s.context

inductive qtm14QEdge : qtm14QState → qtm14QState → ℂ → Prop where
  | stemF (k : qtm14QContext false qtm14TStem) (x) :
      qtm14QEdge (qtm14QCall false _ k x) (qtm14QDone false _ k (.stem x)) 1
  | stemR (k : qtm14QContext true qtm14TStem) (x) :
      qtm14QEdge (qtm14QCall true _ k (.stem x)) (qtm14QDone true _ k x) 1
  | pushF (u) (k : qtm14QContext false (qtm14TPush u)) (x) :
      qtm14QEdge (qtm14QCall false _ k x) (qtm14QDone false _ k (.fork u x)) 1
  | pushR (u) (k : qtm14QContext true (qtm14TPush u)) (x) :
      qtm14QEdge (qtm14QCall true _ k (.fork u x)) (qtm14QDone true _ k x) 1
  | root (b i j) (r) (k : qtm14QContext b qtm14TRoot) :
      qtm14QEdge (qtm14QCall b _ k (qtm14RootValue i r))
        (qtm14QDone b _ k (qtm14RootValue j r))
        ((if b then qto14V.conjTranspose else qto14V) j i)
  | phase (b) (v) (k : qtm14QContext b qtm14TPhase) :
      qtm14QEdge (qtm14QCall b _ k v) (qtm14QDone b _ k v)
        (if b then star qto14Omega else qto14Omega)
  | rotF (p) (u v w) (k : qtm14QContext false (qtm14TimedRot p)) :
      qtm14QEdge (qtm14QCall false _ k (.fork u (.fork v w)))
        (qtm14QCall false p (.rot false p w k) (.fork u v)) 1
  | rotR (p) (w y) (k : qtm14QContext true (qtm14TimedRot p)) :
      qtm14QEdge (qtm14QCall true _ k (.fork w y)) (qtm14QCall true p (.rot true p w k) y) 1
  | rotDoneF (p) (w y) (k : qtm14QContext false (qtm14TimedRot p)) :
      qtm14QEdge (qtm14QDone false p (.rot false p w k) y)
        (qtm14QDone false _ k (.fork w y)) 1
  | rotDoneR (p) (u v w) (k : qtm14QContext true (qtm14TimedRot p)) :
      qtm14QEdge (qtm14QDone true p (.rot true p w k) (.fork u v))
        (qtm14QDone true _ k (.fork u (.fork v w))) 1
  | seqF (p q) (x) (k : qtm14QContext false (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QCall false _ k x) (qtm14QCall false p (.seqA false p q k) x) 1
  | seqR (p q) (x) (k : qtm14QContext true (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QCall true _ k x) (qtm14QCall true q (.seqB true p q k) x) 1
  | seqMidF (p q) (x) (k : qtm14QContext false (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QDone false p (.seqA false p q k) x)
        (qtm14QCall false q (.seqB false p q k) x) 1
  | seqMidR (p q) (x) (k : qtm14QContext true (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QDone true q (.seqB true p q k) x)
        (qtm14QCall true p (.seqA true p q k) x) 1
  | seqDoneF (p q) (x) (k : qtm14QContext false (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QDone false q (.seqB false p q k) x) (qtm14QDone false _ k x) 1
  | seqDoneR (p q) (x) (k : qtm14QContext true (qtm14TimedSeq p q)) :
      qtm14QEdge (qtm14QDone true p (.seqA true p q k) x) (qtm14QDone true _ k x) 1
  | triL (b a c d) (hac had) (r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QCall b _ k (.fork .leaf r))
        (qtm14QCall b a (.triL b a c d hac had k) (.fork .leaf r)) 1
  | triS (b a c d) (hac had) (t r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QCall b _ k (.fork (.stem t) r))
        (qtm14QCall b c (.triS b a c d hac had k) (.fork (.stem t) r)) 1
  | triF (b a c d) (hac had) (t u r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QCall b _ k (.fork (.fork t u) r))
        (qtm14QCall b d (.triF b a c d hac had k) (.fork (.fork t u) r)) 1
  | triDoneL (b a c d) (hac had) (r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QDone b a (.triL b a c d hac had k) (.fork .leaf r))
        (qtm14QDone b _ k (.fork .leaf r)) 1
  | triDoneS (b a c d) (hac had) (t r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QDone b c (.triS b a c d hac had k) (.fork (.stem t) r))
        (qtm14QDone b _ k (.fork (.stem t) r)) 1
  | triDoneF (b a c d) (hac had) (t u r)
      (k : qtm14QContext b (qtm14TimedTri a c d hac had)) :
      qtm14QEdge (qtm14QDone b d (.triF b a c d hac had k) (.fork (.fork t u) r))
        (qtm14QDone b _ k (.fork (.fork t u) r)) 1
  | bwF (body t) (h : qtm14BodyClock body t) (v)
      (k : qtm14QContext false (qtm14TimedBack body t h)) :
      qtm14QEdge (qtm14QCall false _ k v)
        (qtm14QCall true _ (.bw true body t h k) v) 1
  | bwR (body t) (h : qtm14BodyClock body t) (v)
      (k : qtm14QContext true (qtm14TimedBack body t h)) :
      qtm14QEdge (qtm14QCall true _ k v)
        (qtm14QCall false _ (.bw false body t h k) v) 1
  | bwDone (b body t) (h : qtm14BodyClock body t) (v)
      (k : qtm14QContext (!b) (qtm14TimedBack body t h)) :
      qtm14QEdge (qtm14QDone b _ (.bw b body t h k) v)
        (qtm14QDone (!b) _ k v) 1

@[simp] theorem qtm14QCall_ticks (b : Bool) (p : qtm14TimedProg) (k : qtm14QContext b p) (v : Tree) :
    qtm14QState_ticks (qtm14QCall b p k v) = p.ticks + qtm14QContext_ticks k := by
  simp [qtm14QState_ticks, qtm14QCall]

@[simp] theorem qtm14QDone_ticks (b : Bool) (p : qtm14TimedProg) (k : qtm14QContext b p) (v : Tree) :
    qtm14QState_ticks (qtm14QDone b p k v) = qtm14QContext_ticks k := by
  cases b <;> simp [qtm14QState_ticks, qtm14QDone, qtm14DoneMode, qtm14CallMode]

theorem qtm14QEdge_ticks {s t : qtm14QState} {a : ℂ} (h : qtm14QEdge s t a) :
    qtm14QState_ticks t + 1 = qtm14QState_ticks s := by
  cases h
  all_goals try (cases ‹Bool›)
  all_goals try (cases ‹Bool›)
  all_goals try (cases ‹Bool›)
  all_goals simp [qtm14QState_ticks, qtm14QCall, qtm14QDone, qtm14CallMode, qtm14DoneMode,
    qtm14QContext_ticks, qtm14TimedBody, qtm14TimedBack, qtm14TimedRot,
    qtm14TimedSeq, qtm14TimedTri, qtm14TStem, qtm14TPush, qtm14TRoot, qtm14TPhase]
  all_goals omega

theorem qtm14QState_ticks_pos (s : qtm14QState) : 0 < qtm14QState_ticks s := by
  have h := qtm14QContext_ticks_pos s.context
  unfold qtm14QState_ticks
  omega

end Gat
end TreeCalculus
