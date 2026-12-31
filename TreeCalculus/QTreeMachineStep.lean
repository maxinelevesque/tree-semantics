/-
# Advancing control with both reverse-execution boundaries

**qtm14Step**, **qtm14Unstep** are executable chronological forward and
backward transitions, including outer entry/return and both Bw boundaries.
**qtm14Seq_run** gives an actual seven-step sequence and its source RtcApply
judgment. **qtm14Advances** proves that its running start does not return to
itself after two transitions.

Not proved here. Complete option-valued inverse laws and the entry-to-return
path iff are separate proofs. This example is an advancing machine execution,
not a finite parked completion or a unitary quantum step.
-/
import TreeCalculus.QTreeMachineBase

namespace TreeCalculus
namespace Gat

open Tree RevTC

def qtm14Unback : Tree → Option Tree
  | .fork (.stem .leaf) q => some (.fork .leaf q)
  | .fork (.stem (.stem (.stem .leaf))) q => some (.fork (.stem (.stem .leaf)) q)
  | _ => none

def qtm14Back : Tree → Option Tree
  | .fork .leaf q => some (.fork (.stem .leaf) q)
  | .fork (.stem (.stem .leaf)) q => some (.fork (.stem (.stem (.stem .leaf))) q)
  | _ => none

theorem qtm14Back_unback {p q : Tree} (h : qtm14Unback p = some q) :
    qtm14Back q = some p := by
  unfold qtm14Unback at h
  repeat first | split at h
  all_goals cases h
  all_goals rfl

theorem qtm14Unback_back {p q : Tree} (h : qtm14Back p = some q) :
    qtm14Unback q = some p := by
  unfold qtm14Back at h
  repeat first | split at h
  all_goals cases h
  all_goals rfl

def qtm14Plain (b : Bool) (f : qtm14State → Option qtm14State) (s : qtm14State) :
    Option qtm14Cfg := (f s).map (qtm14Cfg.run b)

def qtm14Step : qtm14Cfg → Option qtm14Cfg
  | .entry p x => some (.run false ⟨.enter, p, x, []⟩)
  | .run false s@⟨.enter, p, v, fs⟩ =>
      match qtm14Unback p with
      | some q => some (.run true ⟨.leave, q, v, .bw :: fs⟩)
      | none => qtm14Plain false qtm14Down s
  | .run false ⟨.leave, p, v, []⟩ => some (.ret (qtm14Rev p) v)
  | .run false s@⟨.leave, p, v, .bw :: fs⟩ =>
      match qtm14Back p with
      | some q => some (.run true ⟨.enter, q, v, fs⟩)
      | none => qtm14Plain false qtm14Down s
  | .run false s => qtm14Plain false qtm14Down s
  | .run true s@⟨.leave, p, v, fs⟩ =>
      match qtm14Unback p with
      | some q => some (.run false ⟨.enter, q, v, .bw :: fs⟩)
      | none => qtm14Plain true qtm14Up s
  | .run true s@⟨.enter, p, v, .bw :: fs⟩ =>
      match qtm14Back p with
      | some q => some (.run false ⟨.leave, q, v, fs⟩)
      | none => qtm14Plain true qtm14Up s
  | .run true s => qtm14Plain true qtm14Up s
  | .ret _ _ => none

def qtm14Unstep : qtm14Cfg → Option qtm14Cfg
  | .ret p v => some (.run false ⟨.leave, qtm14Rev p, v, []⟩)
  | .run false s@⟨.enter, p, v, .bw :: fs⟩ =>
      match qtm14Back p with
      | some q => some (.run true ⟨.leave, q, v, fs⟩)
      | none => qtm14Plain false qtm14Up s
  | .run false s@⟨.leave, p, v, fs⟩ =>
      match qtm14Unback p with
      | some q => some (.run true ⟨.enter, q, v, .bw :: fs⟩)
      | none => qtm14Plain false qtm14Up s
  | .run false ⟨.enter, p, v, []⟩ => some (.entry p v)
  | .run false s => qtm14Plain false qtm14Up s
  | .run true s@⟨.leave, p, v, .bw :: fs⟩ =>
      match qtm14Back p with
      | some q => some (.run false ⟨.enter, q, v, fs⟩)
      | none => qtm14Plain true qtm14Down s
  | .run true s@⟨.enter, p, v, fs⟩ =>
      match qtm14Unback p with
      | some q => some (.run false ⟨.leave, q, v, .bw :: fs⟩)
      | none => qtm14Plain true qtm14Down s
  | .run true s => qtm14Plain true qtm14Down s
  | .entry _ _ => none

def qtm14Ticks : Nat → qtm14Cfg → Option qtm14Cfg
  | 0, c => some c
  | n + 1, c => (qtm14Step c).bind (qtm14Ticks n)

def qtm14Stem : Tree := .fork .leaf .leaf

def qtm14Seq : Tree := .fork .leaf (.fork (.stem qtm14Stem) qtm14Stem)

def qtm14SeqStart : qtm14Cfg := .run false ⟨.enter, qtm14Seq, .leaf, []⟩

def qtm14SeqSecond : qtm14Cfg :=
  .run false ⟨.leave, qtm14Stem, .stem .leaf, [.seqA qtm14Stem]⟩

theorem qtm14Seq_two : qtm14Ticks 2 qtm14SeqStart = some qtm14SeqSecond := rfl

theorem qtm14Advances : qtm14Ticks 2 qtm14SeqStart ≠ some qtm14SeqStart := by
  rw [qtm14Seq_two]
  intro h
  cases h

theorem qtm14Seq_run :
    qtm14Ticks 7 (.entry qtm14Seq .leaf) =
      some (.ret (rtcRev qtm14Seq) (.stem (.stem .leaf))) ∧
    RtcApply qtm14Seq .leaf (rtcRev qtm14Seq) (.stem (.stem .leaf)) :=
  ⟨rfl, .seq (.stem .leaf) (.stem (.stem .leaf))⟩

theorem qtm14Rev_of_run {p x y : Tree} (h : RtcRun p x y) :
    qtm14Rev p = rtcRev p := by
  rcases rtcRun_iff_step.mp h with ⟨rfl, _⟩ | ⟨q, rfl, _⟩ | ⟨q, rfl, _⟩
  · rfl
  · simp
  · simp

end Gat
end TreeCalculus
