/-
# Timed source continuations retaining the actual machine frames

**qtm14TimedProg** carries an independently checked structural clock.
**qtm14QContext** retains typed opposite programs and selected tri classes,
including the two-direction Bw boundary. **qtm14QContext_frames** erases to
actual lossless frames; **qtm14QContext_ticks** is the remaining continuation
time, with the opposite arm counted in reverse sequencing.

Not proved here. The residual kernel and its preservation under the actual
controlled step, and the final synchronized theorem, are separate proofs.
Eval is deliberately absent from this loop-free quantum syntax.
-/
import TreeCalculusMathlib.QTreeMachineClock
import TreeCalculus.QTreeMachinePorts

namespace TreeCalculus
namespace Gat

structure qtm14TimedProg where
  prog : qto14Prog
  ticks : Nat
  clock : qtm14Clock prog ticks

def qtm14TimedBody (body : qto14Body) (t : Nat) (h : qtm14BodyClock body t) : qtm14TimedProg :=
  ⟨.mk false body, t, .forward h⟩

def qtm14TimedBack (body : qto14Body) (t : Nat) (h : qtm14BodyClock body t) : qtm14TimedProg :=
  ⟨.mk true body, t + 2, .backward h⟩

def qtm14TimedRot (p : qtm14TimedProg) : qtm14TimedProg :=
  ⟨qto14RotProg p.prog, p.ticks + 2, .forward (.rot p.clock)⟩

def qtm14TimedSeq (p q : qtm14TimedProg) : qtm14TimedProg :=
  ⟨qto14SeqProg p.prog q.prog, p.ticks + q.ticks + 3, .forward (.seq p.clock q.clock)⟩

def qtm14TimedTri (a b c : qtm14TimedProg) (hab : a.ticks = b.ticks) (hac : a.ticks = c.ticks) : qtm14TimedProg :=
  ⟨qto14TriProg a.prog b.prog c.prog, a.ticks + 2,
    .forward (.tri a.clock (by rw [hab]; exact b.clock) (by rw [hac]; exact c.clock))⟩

inductive qtm14QContext : Bool → qtm14TimedProg → Type where
  | done (p) : qtm14QContext false p
  | rot (b p) (w : Tree) : qtm14QContext b (qtm14TimedRot p) → qtm14QContext b p
  | seqA (b p q) : qtm14QContext b (qtm14TimedSeq p q) → qtm14QContext b p
  | seqB (b p q) : qtm14QContext b (qtm14TimedSeq p q) → qtm14QContext b q
  | triL (b a c d) (hac : a.ticks = c.ticks) (had : a.ticks = d.ticks) :
      qtm14QContext b (qtm14TimedTri a c d hac had) → qtm14QContext b a
  | triS (b a c d) (hac : a.ticks = c.ticks) (had : a.ticks = d.ticks) :
      qtm14QContext b (qtm14TimedTri a c d hac had) → qtm14QContext b c
  | triF (b a c d) (hac : a.ticks = c.ticks) (had : a.ticks = d.ticks) :
      qtm14QContext b (qtm14TimedTri a c d hac had) → qtm14QContext b d
  | bw (b body t) (h : qtm14BodyClock body t) :
      qtm14QContext (!b) (qtm14TimedBack body t h) →
        qtm14QContext b (qtm14TimedBody body t h)

def qtm14QContext_frames : {b : Bool} → {p : qtm14TimedProg} → qtm14QContext b p → List qtm14Frame
  | _, _, .done _ => []
  | _, _, .rot _ _ w k => .rot w :: qtm14QContext_frames k
  | _, _, .seqA _ _ q k => .seqA (qto14Code q.prog) :: qtm14QContext_frames k
  | _, _, .seqB _ p _ k => .seqB (qto14Code p.prog) :: qtm14QContext_frames k
  | _, _, .triL _ _ c d _ _ k => .triL (qto14Code c.prog) (qto14Code d.prog) :: qtm14QContext_frames k
  | _, _, .triS _ a _ d _ _ k => .triS (qto14Code a.prog) (qto14Code d.prog) :: qtm14QContext_frames k
  | _, _, .triF _ a c _ _ _ k => .triF (qto14Code a.prog) (qto14Code c.prog) :: qtm14QContext_frames k
  | _, _, .bw _ _ _ _ k => .bw :: qtm14QContext_frames k

def qtm14QContext_ticks : {b : Bool} → {p : qtm14TimedProg} → qtm14QContext b p → Nat
  | _, _, .done _ => 1
  | _, _, .rot _ _ _ k => 1 + qtm14QContext_ticks k
  | _, _, .seqA b _ q k => (if b then 1 else q.ticks + 2) + qtm14QContext_ticks k
  | _, _, .seqB b p _ k => (if b then p.ticks + 2 else 1) + qtm14QContext_ticks k
  | _, _, .triL _ _ _ _ _ _ k => 1 + qtm14QContext_ticks k
  | _, _, .triS _ _ _ _ _ _ k => 1 + qtm14QContext_ticks k
  | _, _, .triF _ _ _ _ _ _ k => 1 + qtm14QContext_ticks k
  | _, _, .bw _ _ _ _ k => 1 + qtm14QContext_ticks k

def qtm14QContext_out : {b : Bool} → {p : qtm14TimedProg} → qtm14QContext b p → Tree
  | _, _, .done p => qtm14Rev (qto14Code p.prog)
  | _, _, .rot _ _ _ k => qtm14QContext_out k
  | _, _, .seqA _ _ _ k => qtm14QContext_out k
  | _, _, .seqB _ _ _ k => qtm14QContext_out k
  | _, _, .triL _ _ _ _ _ _ k => qtm14QContext_out k
  | _, _, .triS _ _ _ _ _ _ k => qtm14QContext_out k
  | _, _, .triF _ _ _ _ _ _ k => qtm14QContext_out k
  | _, _, .bw _ _ _ _ k => qtm14QContext_out k

theorem qtm14QContext_ticks_pos {b p} (k : qtm14QContext b p) : 0 < qtm14QContext_ticks k := by
  induction k <;> simp only [qtm14QContext_ticks] <;> omega

end Gat
end TreeCalculus
