/-
# Checked program assembly for the word-machine compiler

**`rpc14MachineChecked_plain`** and **`rpc14MachineChecked_fold`** append actual
accepted definitions with coefficient one. **`rpc14MachineKnown_prefix`**
preserves earlier signatures through a checked extension. **`rpc14MachineRun_prefix`**
preserves actual FO executions through the corresponding program extension.

Not proved here. These assembly lemmas do not themselves implement a machine
clock or replace a generated definition's analysis/correctness proof.
-/
import TreeCalculus.ReflPolyMachineCompile

namespace TreeCalculus
namespace Tree

def rpc14MachineSigs (defs : List RptDef) : List RptSig := (rptCheck defs).getD []
def rpc14MachineChecked (defs : List RptDef) : Prop := rptCheck defs = some (rpc14MachineSigs defs)

theorem rpc14MachineSigs_length {defs : List RptDef} (h : rpc14MachineChecked defs) :
    (rpc14MachineSigs defs).length = defs.length := (rptCheck_spec h).1

theorem rpc14MachineCheck_append_eq (defs more : List RptDef) : ∀ acc,
    rptCheckAux acc (defs ++ more) =
      (rptCheckAux acc defs).bind (fun out => rptCheckAux out more) := by
  induction defs with
  | nil => intro acc; rfl
  | cons d defs ih =>
    intro acc
    cases hd : rptDefSig acc d <;> simp [rptCheckAux, hd, ih]

theorem rpc14MachineKnown_prefix (defs more : List RptDef)
    (hd : rpc14MachineChecked defs) (hm : rpc14MachineChecked (defs ++ more))
    (f : Nat) (hf : rpc14MachineKnown (rpc14MachineSigs defs) f) :
    rpc14MachineKnown (rpc14MachineSigs (defs ++ more)) f := by
  have ha : rptCheckAux (rpc14MachineSigs defs) more =
      some (rpc14MachineSigs (defs ++ more)) := by
    have he := rpc14MachineCheck_append_eq defs more []
    change rptCheck (defs ++ more) = (rptCheck defs).bind (fun out => rptCheckAux out more) at he
    rw [hd, hm] at he
    simpa using he.symm
  obtain ⟨rest, he, _⟩ := rptCheckAux_spec more (rpc14MachineSigs defs)
    (rpc14MachineSigs (defs ++ more)) ha
  obtain ⟨σ, hσ, hc⟩ := hf
  refine ⟨σ, ?_, hc⟩
  rw [he, List.getElem?_append_left (rpc14MachineKnown_lt _ _ ⟨σ, hσ, hc⟩)]
  exact hσ

theorem rpc14MachineChecked_append {defs : List RptDef} (h : rpc14MachineChecked defs)
    (d : RptDef) (σ : RptSig) (hd : rptDefSig (rpc14MachineSigs defs) d = some σ)
    (hc : σ.c = 1) :
    rpc14MachineChecked (defs ++ [d]) ∧
      rpc14MachineKnown (rpc14MachineSigs (defs ++ [d])) defs.length := by
  have ha := rptCheckAux_append defs d [] (rpc14MachineSigs defs) σ h hd
  have hs : rpc14MachineSigs (defs ++ [d]) = rpc14MachineSigs defs ++ [σ] := by
    simp [rpc14MachineSigs, rptCheck, ha]
  constructor
  · simpa [rpc14MachineChecked, rptCheck, hs] using ha
  · refine ⟨σ, ?_, hc⟩
    rw [hs, ← rpc14MachineSigs_length h]
    simp

theorem rpc14MachineChecked_plain {defs : List RptDef} (h : rpc14MachineChecked defs)
    (B : FO) (hB : rpc14MachineAn (rpc14MachineSigs defs) [.sf, .nrm, .no] B [1]) :
    rpc14MachineChecked (defs ++ [.plain B]) ∧
      rpc14MachineKnown (rpc14MachineSigs (defs ++ [.plain B])) defs.length := by
  obtain ⟨st, sz, ha⟩ := hB
  let σ : RptSig := ⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 1⟩
  exact rpc14MachineChecked_append h _ σ (by simp [rptDefSig, ha, rptSplit, σ]) rfl

theorem rpc14MachineChecked_plain0 {defs : List RptDef} (h : rpc14MachineChecked defs)
    (B : FO) (hB : rpc14MachineAn (rpc14MachineSigs defs) [.sf, .nrm, .no] B []) :
    rpc14MachineChecked (defs ++ [.plain B]) := by
  obtain ⟨st, sz, ha⟩ := hB
  let σ : RptSig := ⟨.add st (.c 2), .add sz (rptMulC 0 (.add .x (.c 1))), 0⟩
  have hd : rptDefSig (rpc14MachineSigs defs) (.plain B) = some σ := by
    simp [rptDefSig, ha, rptSplit, σ]
  have hc := rptCheckAux_append defs (.plain B) [] (rpc14MachineSigs defs) σ h hd
  simp [rpc14MachineChecked, rpc14MachineSigs, rptCheck, hc]

theorem rpc14MachineChecked_fold {defs : List RptDef} (h : rpc14MachineChecked defs)
    (g0 g1 g2 : Nat)
    (h0 : rpc14MachineKnown (rpc14MachineSigs defs) g0)
    (h1 : rpc14MachineKnown (rpc14MachineSigs defs) g1)
    (h2 : rpc14MachineKnown (rpc14MachineSigs defs) g2) :
    rpc14MachineChecked (defs ++ [.fold g0 g1 g2 .keep .keep .keep]) ∧
      rpc14MachineKnown (rpc14MachineSigs (defs ++ [.fold g0 g1 g2 .keep .keep .keep])) defs.length := by
  obtain ⟨σ0, h0, hc0⟩ := h0
  obtain ⟨σ1, h1, hc1⟩ := h1
  obtain ⟨σ2, h2, hc2⟩ := h2
  let σ : RptSig := ⟨.mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldT σ0 σ1 σ2),
    .mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldZ σ0 σ1 σ2), 1⟩
  exact rpc14MachineChecked_append h _ σ
    (by simp [rptDefSig, h0, h1, h2, hc0, hc1, hc2, σ]) rfl

theorem rpc14MachineProg_append (defs more : List RptDef) : ∀ i,
    rptProgAux i (defs ++ more) = rptProgAux i defs ++ rptProgAux (i + defs.length) more := by
  induction defs with
  | nil => intro i; simp [rptProgAux]
  | cons d defs ih =>
    intro i
    simp only [List.cons_append, rptProgAux, ih, List.length_cons]
    rw [show i + 1 + defs.length = i + (defs.length + 1) by omega]

theorem rpc14MachineRun_prefix {defs : List RptDef} (more : List RptDef)
    {env : List Tree} {B : FO} {r : Tree} (h : Run (rptProg defs) env B r) :
    Run (rptProg (defs ++ more)) env B r := by
  rw [rptProg, rpc14MachineProg_append]
  exact rptRun_append h

theorem rpc14MachineProg_last (defs : List RptDef) (d : RptDef) :
    (rptProg (defs ++ [d]))[defs.length]? = some (d.body defs.length) := by
  apply rptProg_get
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem rpc14MachineProg_prefix {defs : List RptDef} (more : List RptDef)
    {f : Nat} {B : FO} (h : (rptProg defs)[f]? = some B) :
    (rptProg (defs ++ more))[f]? = some B := by
  have hf : f < (rptProg defs).length := by
    apply Nat.lt_of_not_le
    intro hn
    rw [List.getElem?_eq_none hn] at h
    cases h
  change f < (rptProgAux 0 defs).length at hf
  rw [rptProg, rpc14MachineProg_append, List.getElem?_append_left hf]
  exact h

def rpc14MachineExtends (base full : List RptDef) : Prop := ∃ more, full = base ++ more

theorem rpc14MachineExtends_refl (defs : List RptDef) : rpc14MachineExtends defs defs :=
  ⟨[], by simp⟩

theorem rpc14MachineExtends_trans {a b c : List RptDef}
    (hab : rpc14MachineExtends a b) (hbc : rpc14MachineExtends b c) :
    rpc14MachineExtends a c := by
  obtain ⟨u, rfl⟩ := hab
  obtain ⟨v, rfl⟩ := hbc
  exact ⟨u ++ v, by simp [List.append_assoc]⟩

theorem rpc14MachineKnown_extends {base full : List RptDef}
    (he : rpc14MachineExtends base full) (hb : rpc14MachineChecked base)
    (hf : rpc14MachineChecked full) {f : Nat}
    (hi : rpc14MachineKnown (rpc14MachineSigs base) f) :
    rpc14MachineKnown (rpc14MachineSigs full) f := by
  obtain ⟨more, rfl⟩ := he
  exact rpc14MachineKnown_prefix base more hb hf f hi

theorem rpc14MachineRun_extends {base full : List RptDef}
    (he : rpc14MachineExtends base full) {env : List Tree} {B : FO} {r : Tree}
    (h : Run (rptProg base) env B r) : Run (rptProg full) env B r := by
  obtain ⟨more, rfl⟩ := he
  exact rpc14MachineRun_prefix more h

theorem rpc14MachineProg_extends {base full : List RptDef}
    (he : rpc14MachineExtends base full) {f : Nat} {B : FO}
    (h : (rptProg base)[f]? = some B) : (rptProg full)[f]? = some B := by
  obtain ⟨more, rfl⟩ := he
  exact rpc14MachineProg_prefix more h

end Tree
end TreeCalculus
