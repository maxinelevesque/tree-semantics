/-
# Generated polynomial unary clocks

The finite generator starts with a constant unary prefix and adds one checked
fold per polynomial degree. The fold retains the original unary input only
as a normal parameter and threads one safe accumulator. The generated clock
prefix is intended to have length `C*(n+1)^d`; no host clock is substituted for
its operational compilation.

**`rpc14MachineClock_checked`** proves unconditional acceptance over every
checked prefix program, with safe coefficient one at the generated entry.

Not proved here. Operational clock-value correctness, word-length conversion
and its use in the full machine compiler require further execution lemmas.
-/
import TreeCalculus.ReflPolyMachineChecked

namespace TreeCalculus
namespace Tree

def rpc14MachineClockBaseFO (C : Nat) : FO :=
  rpc14MachinePrefix (List.replicate C false) (.var 0)

/-- Normal argument is `(current clock suffix, original unary input)`.
The two normal fields may be inspected/copied; the safe accumulator occurs once. -/
def rpc14MachineClockGFO (f : Nat) : FO :=
  .case (.var 1) .leaf .leaf (.call f (.fork (.var 0) (.var 2)))

def rpc14MachineClockWrapFO (f : Nat) : FO :=
  .call f (.fork (.fork (.var 1) (.var 1)) (.var 0))

def rpc14MachineClockMore (defs : List RptDef) : List RptDef :=
  ((defs ++ [.plain (rpc14MachineClockGFO (defs.length-1))]) ++
    [.fold defs.length defs.length defs.length .keep .keep .keep]) ++
    [.plain (rpc14MachineClockWrapFO (defs.length+1))]

def rpc14MachineClockDefs (base : List RptDef) (C : Nat) : Nat → List RptDef
  | 0 => base ++ [.plain (rpc14MachineClockBaseFO C)]
  | d + 1 => rpc14MachineClockMore (rpc14MachineClockDefs base C d)

def rpc14MachineClockEntry (base : List RptDef) (C d : Nat) : Nat :=
  (rpc14MachineClockDefs base C d).length - 1

theorem rpc14MachineClockG_an (sigs : List RptSig) (f : Nat)
    (hf : rpc14MachineKnown sigs f) :
    rpc14MachineAn sigs [.sf, .nrm, .no] (rpc14MachineClockGFO f) [1] := by
  obtain ⟨σ, hf, hc⟩ := hf
  simp [rpc14MachineAn, rpc14MachineClockGFO, rptAn, hf, hc, rptUnit,
    rptZero, rptTl, rptTl2, rptVMax, rpc14MachineSmul_one]

theorem rpc14MachineClockWrap_an (sigs : List RptSig) (f : Nat)
    (hf : rpc14MachineKnown sigs f) :
    rpc14MachineAn sigs [.sf, .nrm, .no] (rpc14MachineClockWrapFO f) [1] := by
  obtain ⟨σ, hf, hc⟩ := hf
  simp [rpc14MachineAn, rpc14MachineClockWrapFO, rptAn, hf, hc,
    rptUnit, rptZero, rptVAdd, rpc14MachineSmul_one]

theorem rpc14MachineClockMore_checked (defs : List RptDef)
    (hd : rpc14MachineChecked defs)
    (hf : rpc14MachineKnown (rpc14MachineSigs defs) (defs.length-1)) :
    rpc14MachineChecked (rpc14MachineClockMore defs) ∧
      rpc14MachineKnown (rpc14MachineSigs (rpc14MachineClockMore defs))
        ((rpc14MachineClockMore defs).length-1) := by
  obtain ⟨hg, hgi⟩ := rpc14MachineChecked_plain hd _ (rpc14MachineClockG_an _ _ hf)
  obtain ⟨ht, hti⟩ := rpc14MachineChecked_fold hg defs.length defs.length defs.length hgi hgi hgi
  have hti' : rpc14MachineKnown
      (rpc14MachineSigs ((defs ++ [.plain (rpc14MachineClockGFO (defs.length-1))]) ++
        [.fold defs.length defs.length defs.length .keep .keep .keep])) (defs.length+1) := by
    simpa using hti
  obtain ⟨hw, hwi⟩ := rpc14MachineChecked_plain ht _ (rpc14MachineClockWrap_an _ _ hti')
  exact ⟨hw, by simpa [rpc14MachineClockMore] using hwi⟩

theorem rpc14MachineClock_checked (base : List RptDef) (hb : rpc14MachineChecked base)
    (C d : Nat) :
    rpc14MachineChecked (rpc14MachineClockDefs base C d) ∧
      rpc14MachineKnown (rpc14MachineSigs (rpc14MachineClockDefs base C d))
        (rpc14MachineClockEntry base C d) := by
  induction d with
  | zero =>
    have ha : rpc14MachineAn (rpc14MachineSigs base) [.sf, .nrm, .no]
        (rpc14MachineClockBaseFO C) [1] :=
      rpc14MachinePrefix_an _ _ _ _ _ ⟨.c 1, .c 0, rfl⟩
    obtain ⟨hc, hi⟩ := rpc14MachineChecked_plain hb _ ha
    exact ⟨hc, by simpa [rpc14MachineClockEntry, rpc14MachineClockDefs] using hi⟩
  | succ d ih =>
    exact rpc14MachineClockMore_checked _ ih.1 ih.2

theorem rpc14MachineClock_extends (base : List RptDef) (C d : Nat) :
    rpc14MachineExtends base (rpc14MachineClockDefs base C d) := by
  induction d with
  | zero => exact ⟨[.plain (rpc14MachineClockBaseFO C)], rfl⟩
  | succ d ih =>
    apply rpc14MachineExtends_trans ih
    refine ⟨[.plain (rpc14MachineClockGFO ((rpc14MachineClockDefs base C d).length-1)),
      .fold (rpc14MachineClockDefs base C d).length (rpc14MachineClockDefs base C d).length
        (rpc14MachineClockDefs base C d).length .keep .keep .keep,
      .plain (rpc14MachineClockWrapFO ((rpc14MachineClockDefs base C d).length+1))], ?_⟩
    simp [rpc14MachineClockDefs, rpc14MachineClockMore, List.append_assoc]

end Tree
end TreeCalculus
