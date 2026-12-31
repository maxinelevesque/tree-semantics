/-
# Continuation semantics for the classical advancing machine

**qtm14Kont** interprets a lossless frame stack by structural recursion,
including opposite-order reverse sequencing and Bw crossings.
**qtm14Meaning** gives the classical residual source-run relation of a
configuration. **qtm14Source_rev** records source reversal in both directions.

Not proved here. These independently defined continuation relations do not
assume or establish machine execution correctness. Preservation and the
successful path iff require separate proofs.
-/
import TreeCalculus.QTreeMachineInverse

namespace TreeCalculus
namespace Gat

open Tree RevTC

def qtm14Source (b : Bool) (p x y : Tree) : Prop :=
  if b then RtcRun p y x else RtcRun p x y

theorem qtm14Source_rev (b : Bool) (p x y : Tree) :
    qtm14Source b (rtcRev p) x y ↔ qtm14Source (!b) p x y := by
  cases b <;> exact rtcRun_rev_iff

def qtm14Kont (fs : List qtm14Frame) (b : Bool) (p v outP outV : Tree) : Prop :=
  match fs with
  | [] => if b then False else outP = qtm14Rev p ∧ outV = v
  | .rot w :: fs =>
      if b then ∃ u t, v = .fork u t ∧
        qtm14Kont fs b (rtcRot p) (.fork u (.fork t w)) outP outV
      else qtm14Kont fs b (rtcRot p) (.fork w v) outP outV
  | .seqA q :: fs =>
      if b then qtm14Kont fs b (rtcSeq p q) v outP outV
      else ∃ z, RtcRun q v z ∧ qtm14Kont fs b (rtcSeq p q) z outP outV
  | .seqB a :: fs =>
      if b then ∃ z, RtcRun a z v ∧ qtm14Kont fs b (rtcSeq a p) z outP outV
      else qtm14Kont fs b (rtcSeq a p) v outP outV
  | .eval :: fs =>
      if b then qtm14Kont fs b .leaf (.fork p v) outP outV
      else qtm14Kont fs b .leaf (.fork (qtm14Rev p) v) outP outV
  | .triL a c :: fs => ∃ r, v = .fork .leaf r ∧
      qtm14Kont fs b (rtcTri p a c) v outP outV
  | .triS a c :: fs => ∃ t r, v = .fork (.stem t) r ∧
      qtm14Kont fs b (rtcTri a p c) v outP outV
  | .triF a c :: fs => ∃ t u r, v = .fork (.fork t u) r ∧
      qtm14Kont fs b (rtcTri a c p) v outP outV
  | .bw :: fs => ∃ q, qtm14Back p = some q ∧ qtm14Kont fs (!b) q v outP outV

def qtm14Meaning : qtm14Cfg → Tree → Tree → Prop
  | .entry p x, outP, outV => outP = qtm14Rev p ∧ RtcRun p x outV
  | .ret p v, outP, outV => outP = p ∧ outV = v
  | .run false ⟨.enter, p, v, fs⟩, outP, outV =>
      ∃ y, RtcRun p v y ∧ qtm14Kont fs false p y outP outV
  | .run false ⟨.leave, p, v, fs⟩, outP, outV => qtm14Kont fs false p v outP outV
  | .run true ⟨.leave, p, v, fs⟩, outP, outV =>
      ∃ x, RtcRun p x v ∧ qtm14Kont fs true p x outP outV
  | .run true ⟨.enter, p, v, fs⟩, outP, outV => qtm14Kont fs true p v outP outV

theorem qtm14NoRun_quantum (b : Bool) (q x y : Tree) :
    ¬ RtcRun (.fork (qtm14Marker true b) q) x y := by
  intro h
  rcases rtcRun_iff_step.mp h with ⟨hp, _⟩ | ⟨r, hp, _⟩ | ⟨r, hp, _⟩ <;>
    cases b <;> simp [qtm14Marker] at hp

theorem qtm14Rev_of_reversed_run {p x y : Tree} (h : RtcRun (qtm14Rev p) x y) :
    qtm14Rev p = rtcRev p := by
  have he := qtm14Rev_of_run h
  have hr := congrArg rtcRev he
  simpa using hr.symm

theorem qtm14Source_unback (b : Bool) {p q : Tree} (x y : Tree)
    (h : qtm14Unback p = some q) :
    qtm14Source b p x y ↔ qtm14Source (!b) q x y := by
  unfold qtm14Unback at h
  repeat first | split at h
  all_goals repeat first | split at h
  all_goals cases h
  all_goals first
    | exact qtm14Source_rev b (.fork .leaf _) x y
    | cases b <;> exact iff_of_false
        (qtm14NoRun_quantum true _ _ _) (qtm14NoRun_quantum false _ _ _)

end Gat
end TreeCalculus
