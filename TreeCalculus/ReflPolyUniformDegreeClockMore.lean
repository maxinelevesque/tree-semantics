/-
# Signature lookup through one actual three-definition clock extension

**rpu14DegreeClockMore** proves that the literal `rpc14MachineClockMore`
table preserves acceptance, retains safe coefficient one, and increases
both degrees of its previous last entry by exactly one. The proof assembles
the actual G, fold and wrapper signatures and their concrete table indices.

Not proved here. The variable-coefficient clock's initial degrees and the
complete certificate-checking interpreter degree bound remain separate.
No compiler/resource admission or hierarchy is inferred from these degrees.
-/
import TreeCalculus.ReflPolyUniformDegreeClock

namespace TreeCalculus
namespace Tree

theorem rpu14DegreeClockMore (defs : List RptDef) (sigs : List RptSig) (σ : RptSig)
    (hc : rptCheck defs = some sigs) (hf : sigs[defs.length - 1]? = some σ) (hσ : σ.c = 1) :
    ∃ out τ, rptCheck (rpc14MachineClockMore defs) = some out ∧
      out[(rpc14MachineClockMore defs).length - 1]? = some τ ∧ τ.c = 1 ∧
        τ.st.deg = σ.st.deg + 1 ∧ τ.sz.deg = σ.sz.deg + 1 := by
  have hlen : sigs.length = defs.length := (rptCheck_spec hc).1
  obtain ⟨σg, hg, hgc, hgt, hgz⟩ := rpu14DegreeClockG sigs (defs.length - 1) σ hf hσ
  let G := RptDef.plain (rpc14MachineClockGFO (defs.length - 1))
  let Dg := defs ++ [G]
  let Sg := sigs ++ [σg]
  have hG : rptCheck Dg = some Sg := rptCheckAux_append defs G [] sigs σg hc hg
  have hgi : Sg[defs.length]? = some σg := by
    change (sigs ++ [σg])[defs.length]? = some σg
    rw [← hlen]
    simpa only [Nat.add_zero, List.getElem?_cons_zero] using rpu14Reloc_get sigs [σg] 0
  obtain ⟨σf, hfold, hfc, hft, hfz⟩ := rpu14DegreeClockFold Sg defs.length σg hgi hgc
  let F := RptDef.fold defs.length defs.length defs.length .keep .keep .keep
  let Df := Dg ++ [F]
  let Sf := Sg ++ [σf]
  have hF : rptCheck Df = some Sf := rptCheckAux_append Dg F [] Sg σf hG hfold
  have hlenG : Sg.length = defs.length + 1 := by simp [Sg, hlen]
  have hfi : Sf[defs.length + 1]? = some σf := by
    change (Sg ++ [σf])[defs.length + 1]? = some σf
    rw [← hlenG]
    simpa only [Nat.add_zero, List.getElem?_cons_zero] using rpu14Reloc_get Sg [σf] 0
  obtain ⟨σw, hw, hwc, hwt, hwz⟩ :=
    rpu14DegreeClockWrap Sf (defs.length + 1) σf hfi hfc
  let W := RptDef.plain (rpc14MachineClockWrapFO (defs.length + 1))
  have hW : rptCheck (Df ++ [W]) = some (Sf ++ [σw]) :=
    rptCheckAux_append Df W [] Sf σw hF hw
  refine ⟨Sf ++ [σw], σw, ?_, ?_, hwc, ?_, ?_⟩
  · exact hW
  · have hi : (rpc14MachineClockMore defs).length - 1 = defs.length + 2 := by
      simp [rpc14MachineClockMore]
    have hlenF : Sf.length = defs.length + 2 := by simp [Sf, hlenG, Nat.add_assoc]
    rw [hi, ← hlenF]
    simpa only [Nat.add_zero, List.getElem?_cons_zero] using rpu14Reloc_get Sf [σw] 0
  · calc
      σw.st.deg = σf.st.deg := hwt
      _ = σg.st.deg + 1 := hft
      _ = σ.st.deg + 1 := congrArg (fun n => n + 1) hgt
  · calc
      σw.sz.deg = σf.sz.deg := hwz
      _ = σg.sz.deg + 1 := hfz
      _ = σ.sz.deg + 1 := congrArg (fun n => n + 1) hgz

end Tree
end TreeCalculus
