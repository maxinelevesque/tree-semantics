/-
# Preservation across ordinary classical control transitions

**qtm14Down_meaning** preserves the independently defined source continuation
meaning in both chronological directions of every successful ordinary edge.
Primitive tests and tri exit classes are included; eval uses the exact
successful-source output-code inversion theorem.

Not proved here. The Bw boundary and outer port preservation laws, and the
complete entry/return iff, are assembled separately.
-/
import TreeCalculus.QTreeMachineKont

namespace TreeCalculus
namespace Gat

open Tree RevTC

private theorem qtm14Run_stem (x y : Tree) :
    RtcRun (.fork .leaf .leaf) x y ↔ y = .stem x := rtcRun_stemP_iff

private theorem qtm14Run_push (u x y : Tree) :
    RtcRun (.fork .leaf (.stem u)) x y ↔ y = .fork u x := rtcRun_push_iff

private theorem qtm14Run_rot (a x y : Tree) :
    RtcRun (.fork .leaf (.fork .leaf a)) x y ↔
      ∃ u v w z, x = .fork u (.fork v w) ∧ RtcRun a (.fork u v) z ∧ y = .fork w z :=
  rtcRun_rot_iff

private theorem qtm14Run_seq (a b x y : Tree) :
    RtcRun (.fork .leaf (.fork (.stem a) b)) x y ↔ ∃ z, RtcRun a x z ∧ RtcRun b z y :=
  rtcRun_seq_iff

private theorem qtm14Run_tri (a b c x y : Tree) :
    RtcRun (.fork .leaf (.fork (.fork a b) c)) x y ↔ rtcTriRel RtcRun a b c x y :=
  rtcRun_tri_iff

set_option maxHeartbeats 800000 in
theorem qtm14Down_meaning {s t : qtm14State} (h : qtm14Down s = some t) (o z : Tree) :
    (qtm14Meaning (.run false s) o z ↔ qtm14Meaning (.run false t) o z) ∧
    (qtm14Meaning (.run true t) o z ↔ qtm14Meaning (.run true s) o z) := by
  unfold qtm14Down at h
  repeat first | split at h
  all_goals cases h
  all_goals simp only [qtm14Meaning, qtm14Kont_rot_false, qtm14Kont_rot_true,
    qtm14Kont_seqA_false, qtm14Kont_seqA_true, qtm14Kont_seqB_false, qtm14Kont_seqB_true,
    qtm14Kont_eval_false, qtm14Kont_eval_true,
    qtm14Kont_triL, qtm14Kont_triS, qtm14Kont_triF,
    qtm14Run_stem, qtm14Run_push, qtm14Run_rot, qtm14Run_seq, qtm14Run_tri,
    qtm14Run_eval_input, qtm14Run_eval_output, rtcTriRel,
    Tree.fork.injEq, Tree.stem.injEq, rtcRot, rtcSeq, rtcTri]
  all_goals grind

end Gat
end TreeCalculus
