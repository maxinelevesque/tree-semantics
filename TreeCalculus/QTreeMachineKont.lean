/-
# Controlled continuation equations and source eval inversion

**qtm14Kont_rot_false**, **qtm14Kont_bw** expose only the known top frame, leaving the remaining stack
opaque. **qtm14Run_eval_output** reconstructs the exact original code from a
successful eval output, using source-run reversal and extended-reversal
injectivity rather than identifying the two reversals on arbitrary trees.

Not proved here. These local equations do not establish preservation of every
machine edge or the complete source/path iff.
-/
import TreeCalculus.QTreeMachineMeaning

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Kont_nil (b : Bool) (p v o z : Tree) :
    qtm14Kont [] b p v o z ↔ if b then False else o = qtm14Rev p ∧ z = v := Iff.rfl

theorem qtm14Kont_rot_false (fs : List qtm14Frame) (w p v o z : Tree) :
    qtm14Kont (.rot w :: fs) false p v o z ↔
      qtm14Kont fs false (rtcRot p) (.fork w v) o z := Iff.rfl

theorem qtm14Kont_rot_true (fs : List qtm14Frame) (w p v o z : Tree) :
    qtm14Kont (.rot w :: fs) true p v o z ↔
      ∃ u t, v = .fork u t ∧ qtm14Kont fs true (rtcRot p) (.fork u (.fork t w)) o z := Iff.rfl

theorem qtm14Kont_seqA_false (fs : List qtm14Frame) (q p v o z : Tree) :
    qtm14Kont (.seqA q :: fs) false p v o z ↔
      ∃ y, RtcRun q v y ∧ qtm14Kont fs false (rtcSeq p q) y o z := Iff.rfl

theorem qtm14Kont_seqA_true (fs : List qtm14Frame) (q p v o z : Tree) :
    qtm14Kont (.seqA q :: fs) true p v o z ↔
      qtm14Kont fs true (rtcSeq p q) v o z := Iff.rfl

theorem qtm14Kont_seqB_false (fs : List qtm14Frame) (a p v o z : Tree) :
    qtm14Kont (.seqB a :: fs) false p v o z ↔
      qtm14Kont fs false (rtcSeq a p) v o z := Iff.rfl

theorem qtm14Kont_seqB_true (fs : List qtm14Frame) (a p v o z : Tree) :
    qtm14Kont (.seqB a :: fs) true p v o z ↔
      ∃ y, RtcRun a y v ∧ qtm14Kont fs true (rtcSeq a p) y o z := Iff.rfl

theorem qtm14Kont_eval_false (fs : List qtm14Frame) (p v o z : Tree) :
    qtm14Kont (.eval :: fs) false p v o z ↔
      qtm14Kont fs false .leaf (.fork (qtm14Rev p) v) o z := Iff.rfl

theorem qtm14Kont_eval_true (fs : List qtm14Frame) (p v o z : Tree) :
    qtm14Kont (.eval :: fs) true p v o z ↔
      qtm14Kont fs true .leaf (.fork p v) o z := Iff.rfl

theorem qtm14Kont_triL (fs : List qtm14Frame) (b : Bool) (a c p v o z : Tree) :
    qtm14Kont (.triL a c :: fs) b p v o z ↔
      ∃ r, v = .fork .leaf r ∧ qtm14Kont fs b (rtcTri p a c) v o z := Iff.rfl

theorem qtm14Kont_triS (fs : List qtm14Frame) (b : Bool) (a c p v o z : Tree) :
    qtm14Kont (.triS a c :: fs) b p v o z ↔
      ∃ t r, v = .fork (.stem t) r ∧ qtm14Kont fs b (rtcTri a p c) v o z := Iff.rfl

theorem qtm14Kont_triF (fs : List qtm14Frame) (b : Bool) (a c p v o z : Tree) :
    qtm14Kont (.triF a c :: fs) b p v o z ↔
      ∃ t u r, v = .fork (.fork t u) r ∧ qtm14Kont fs b (rtcTri a c p) v o z := Iff.rfl

theorem qtm14Kont_bw (fs : List qtm14Frame) (b : Bool) (p v o z : Tree) :
    qtm14Kont (.bw :: fs) b p v o z ↔
      ∃ q, qtm14Back p = some q ∧ qtm14Kont fs (!b) q v o z := Iff.rfl

theorem qtm14Run_eval_output {c x y : Tree} :
    RtcRun .leaf x (.fork (qtm14Rev c) y) ↔
      ∃ u, x = .fork c u ∧ RtcRun c u y := by
  constructor
  · intro h
    rcases rtcRun_eval_iff.mp h with ⟨d, u, v, rfl, he, hd⟩
    have hp := (Tree.fork.inj he).1
    have hv := (Tree.fork.inj he).2
    have hr : qtm14Rev d = qtm14Rev c := (qtm14Rev_of_run hd).trans hp.symm
    have hc : d = c := by simpa using congrArg qtm14Rev hr
    cases hc
    cases hv
    exact ⟨u, rfl, hd⟩
  · rintro ⟨u, rfl, h⟩
    apply rtcRun_eval_iff.mpr
    exact ⟨c, u, y, rfl, by rw [qtm14Rev_of_run h], h⟩

theorem qtm14Run_eval_input {c x y : Tree} :
    RtcRun .leaf (.fork c x) y ↔
      ∃ v, y = .fork (qtm14Rev c) v ∧ RtcRun c x v := by
  constructor
  · intro h
    rcases rtcRun_eval_fork_iff.mp h with ⟨v, rfl, hc⟩
    exact ⟨v, by rw [qtm14Rev_of_run hc], hc⟩
  · rintro ⟨v, rfl, hc⟩
    exact rtcRun_eval_fork_iff.mpr ⟨v, by rw [qtm14Rev_of_run hc], hc⟩

end Gat
end TreeCalculus
