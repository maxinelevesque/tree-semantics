/-
# A checked word-machine entry with internally generated clock

**`rpc14MachineEntry_checked`** unconditionally checks the complete finite
table-and-clock compiler. Its main entry normalizes the input word's length,
generates the polynomial unary clock, initializes the independent two stacks,
iterates the generated step and extracts the selected output stack. All these
operations are ordinary checked FO definitions; no host step or clock is used.

Not proved here. Acceptance of this whole program must still be joined to
exact arbitrary-word execution and the extracted actual-tree time bound.
-/
import TreeCalculus.ReflPolyMachineIteration

namespace TreeCalculus
namespace Tree

def rpc14MachineOutputFO (left : Bool) (e : FO) : FO :=
  .case e .leaf .leaf (.case (.var 0) .leaf .leaf (.var (if left then 1 else 0)))

def rpc14MachineConfigFO (M : Rpc14WordMachine) (length clock iter : Nat) : FO :=
  let len := FO.call length (.fork (.fork (.var 1) .leaf) .leaf)
  let time := FO.call clock (.fork len .leaf)
  let init := FO.fork (rpc14MachineNumFO (M.start+1)) (.fork .leaf (.var 1))
  .call iter (.fork (.fork time .leaf) init)

def rpc14MachineEntryFO (M : Rpc14WordMachine) (length clock iter : Nat) : FO :=
  rpc14MachineOutputFO M.outputLeft (rpc14MachineConfigFO M length clock iter)

def rpc14MachineEntryDefs (M : Rpc14WordMachine) (C d : Nat) : List RptDef :=
  rpc14MachineIterDefs M C d ++
    [.plain (rpc14MachineEntryFO M (rpc14MachineLengthEntry (rpc14MachineStepDefs M))
      (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) (rpc14MachineIterEntry M C d))]

def rpc14MachineEntryIndex (M : Rpc14WordMachine) (C d : Nat) : Nat :=
  (rpc14MachineIterDefs M C d).length

def rpc14MachineTree (M : Rpc14WordMachine) (C d : Nat) : Tree :=
  fxEntry (rptProg (rpc14MachineEntryDefs M C d)) (rpc14MachineEntryIndex M C d)

theorem rpc14MachineOutput_an (sigs : List RptSig) (Γ : List RptK) (left : Bool)
    (e : FO) (he : rpc14MachineAn sigs Γ e []) :
    rpc14MachineAn sigs Γ (rpc14MachineOutputFO left e) [] := by
  obtain ⟨st, sz, he⟩ := he
  cases left <;> simp [rpc14MachineAn, rpc14MachineOutputFO, rptAn, he,
    rptZero, rptTl, rptTl2, rptVMax]

theorem rpc14MachineConfig_an (sigs : List RptSig) (M : Rpc14WordMachine)
    (length clock iter : Nat)
    (hl : rpc14MachineKnown sigs length) (hc : rpc14MachineKnown sigs clock)
    (hi : rpc14MachineKnown sigs iter) :
    rpc14MachineAn sigs [.sf, .nrm, .no] (rpc14MachineConfigFO M length clock iter) [] := by
  obtain ⟨σl, hl, _⟩ := hl
  obtain ⟨σc, hc, _⟩ := hc
  obtain ⟨σi, hi, _⟩ := hi
  obtain ⟨sn, zn, hn⟩ := rpc14MachineNum_an sigs [.sf, .nrm, .no] (M.start+1)
  simp [rpc14MachineAn, rpc14MachineConfigFO, rptAn, hl, hc, hi, hn,
    rptZero, rptVAdd, rptVSmul]

theorem rpc14MachineIter_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineRunClock M C d) (rpc14MachineIterDefs M C d) :=
  ⟨_, rfl⟩

theorem rpc14MachineEntry_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineIterDefs M C d) (rpc14MachineEntryDefs M C d) :=
  ⟨_, rfl⟩

theorem rpc14MachineEntry_checked (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineChecked (rpc14MachineEntryDefs M C d) := by
  have hi := rpc14MachineIter_checked M C d
  have hc := rpc14MachineClock_checked (rpc14MachineRunBase M) (rpc14MachineRunBase_checked M) C d
  have hclock : rpc14MachineKnown (rpc14MachineSigs (rpc14MachineIterDefs M C d))
      (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) :=
    rpc14MachineKnown_extends (rpc14MachineIter_extends M C d) hc.1 hi.1 hc.2
  have hlen : rpc14MachineKnown (rpc14MachineSigs (rpc14MachineIterDefs M C d))
      (rpc14MachineLengthEntry (rpc14MachineStepDefs M)) := by
    apply rpc14MachineKnown_extends
      (rpc14MachineExtends_trans (rpc14MachineClock_extends _ C d) (rpc14MachineIter_extends M C d))
      (rpc14MachineRunBase_checked M) hi.1
    exact (rpc14MachineLength_checked _ (rpc14MachineStep_checked M).1).2
  exact rpc14MachineChecked_plain0 hi.1 _
    (rpc14MachineOutput_an _ _ _ _ (rpc14MachineConfig_an _ M _ _ _ hlen hclock hi.2))

end Tree
end TreeCalculus
