/-
# The actual advancing partial machine with disjoint quantum wires

**qtm14QStep**, **qtm14QUnstep** extend the classical machine only at its
missing positive quantum gate edges. **qtm14QStep_inverse** proves both
option-valued inverse laws. **qtm14QStep_port_unique** proves no other
transition reaches a controlled gate's output port.

Not proved here. The quantum rotation is applied after the wire permutation;
these executable maps alone do not compute complex amplitudes or establish
the finite matrix and synchronized denotation theorems.
-/
import TreeCalculus.QTreeMachineWire
import TreeCalculus.QTreeEncPerm

namespace TreeCalculus
namespace Gat

def qtm14QStep (c : qtm14Cfg) : Option qtm14Cfg :=
  match qtm14WireNext c with
  | some d => some d
  | none => qtm14Step c

def qtm14QUnstep (d : qtm14Cfg) : Option qtm14Cfg :=
  match qtm14WirePrev d with
  | some c => some c
  | none => qtm14Unstep d

theorem qtm14QStep_unstep {c d : qtm14Cfg} (h : qtm14QStep c = some d) :
    qtm14QUnstep d = some c := by
  cases hw : qtm14WireNext c with
  | some e =>
    simp only [qtm14QStep, hw] at h
    cases h
    simp only [qtm14QUnstep, qtm14WireNext_prev hw]
  | none =>
    have hs : qtm14Step c = some d := by simpa only [qtm14QStep, hw] using h
    cases hv : qtm14WirePrev d with
    | none => simp only [qtm14QUnstep, hv, qtm14Step_unstep hs]
    | some e =>
      have hn := (qtm14Wire_disjoint (qtm14WirePrev_next hv)).2
      have hc := qtm14Step_unstep hs
      rw [hn] at hc
      cases hc

theorem qtm14QUnstep_step {c d : qtm14Cfg} (h : qtm14QUnstep d = some c) :
    qtm14QStep c = some d := by
  cases hw : qtm14WirePrev d with
  | some e =>
    simp only [qtm14QUnstep, hw] at h
    cases h
    simp only [qtm14QStep, qtm14WirePrev_next hw]
  | none =>
    have hs : qtm14Unstep d = some c := by simpa only [qtm14QUnstep, hw] using h
    cases hv : qtm14WireNext c with
    | none => simp only [qtm14QStep, hv, qtm14Unstep_step hs]
    | some e =>
      have hn := (qtm14Wire_disjoint hv).1
      have hc := qtm14Unstep_step hs
      rw [hn] at hc
      cases hc

theorem qtm14QStep_inverse {c d : qtm14Cfg} :
    qtm14QStep c = some d ↔ qtm14QUnstep d = some c :=
  ⟨qtm14QStep_unstep, qtm14QUnstep_step⟩

def qtm14QPartial : qtcPartial qtm14Cfg where
  forward := qtm14QStep
  backward := qtm14QUnstep
  forward_back := qtm14QStep_unstep
  backward_forward := qtm14QUnstep_step

theorem qtm14QStep_wire {c d : qtm14Cfg} (h : qtm14WireNext c = some d) :
    qtm14QStep c = some d := by simp only [qtm14QStep, h]

theorem qtm14QStep_classical {c d : qtm14Cfg} (h : qtm14Step c = some d) :
    qtm14QStep c = some d := by
  cases hw : qtm14WireNext c with
  | none => simp only [qtm14QStep, hw, h]
  | some e =>
    have hn := (qtm14Wire_disjoint hw).1
    rw [hn] at h
    cases h

theorem qtm14QStep_injective {a b c : qtm14Cfg}
    (h : qtm14QStep a = some c) (h' : qtm14QStep b = some c) : a = b :=
  Option.some.inj ((qtm14QStep_unstep h).symm.trans (qtm14QStep_unstep h'))

theorem qtm14QStep_port_unique {c d e : qtm14Cfg}
    (h : qtm14WireNext c = some d) (he : qtm14QStep e = some d) : e = c :=
  qtm14QStep_injective he (qtm14QStep_wire h)

end Gat
end TreeCalculus
