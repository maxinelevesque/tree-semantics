/-
# Checked need firings 0 through 5 of the repeated-application example

`after0` through `after5` are actual firings of the N-driven net for
S memoEx memoEx applied to leaf. **`enabled0`** through **`enabled5`**
check their principal pairs; the `step` and `wf` certificates realize these
firings. **`support5`** proves the exact remaining agent support by
propagating it through each firing, including freshly created names.

Not proved here. This is a finite run segment, not a general S simulation.
The final segment is composed with the others before asserting a complete
output or comparing counters from different implementations.
-/
import TreeCalculus.IxShareRepeatCore

namespace TreeCalculus.Ix.Share.Repeated

def r0 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.forceRule .N)
def n0_0 : Name := .made (.base 0) (.base 1) 0
def n0_1 : Name := .made (.base 0) (.base 1) 1
def after0 : Net Lazy.Need.needSig := fire start r0 (.base 0) (.base 1)
set_option maxRecDepth 8192 in
theorem enabled0 : Enabled start r0 (.base 0) (.base 1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step0 : Event.LStep Lazy.Need.needTable start ((.base 0), (.base 1)) after0 :=
  .fire (by decide) enabled0
theorem wf0 : WF after0 := step0.wf Lazy.Need.needTable_wellFormed start_wf
def names0 : List Name := [(.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14), n0_0, n0_1]
theorem support0 (x : Name) : (after0.agents x).isSome ↔ x ∈ names0 := by
  have h := Lazy.support_after_fire start_wf enabled0 [(.base 0), (.base 1), (.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14)] start_support x
  have eq : ([(.base 0), (.base 1), (.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14)]).filter (fun n => decide (n ≠ (.base 0) ∧ n ≠ (.base 1))) ++
      Lazy.allocated r0 (.base 0) (.base 1) = names0 := by decide
  rw [eq] at h
  exact h

def r1 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAF)
def n1_0 : Name := .made n0_0 (.base 2) 0
def after1 : Net Lazy.Need.needSig := fire after0 r1 n0_0 (.base 2)
set_option maxRecDepth 8192 in
theorem enabled1 : Enabled after0 r1 n0_0 (.base 2) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step1 : Event.LStep Lazy.Need.needTable after0 (n0_0, (.base 2)) after1 :=
  .fire (by decide) enabled1
theorem wf1 : WF after1 := step1.wf Lazy.Need.needTable_wellFormed wf0
def names1 : List Name := [(.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14), n0_1, n1_0]
theorem support1 (x : Name) : (after1.agents x).isSome ↔ x ∈ names1 := by
  have h := Lazy.support_after_fire wf0 enabled1 names0 support0 x
  have eq : (names0).filter (fun n => decide (n ≠ n0_0 ∧ n ≠ (.base 2))) ++
      Lazy.allocated r1 n0_0 (.base 2) = names1 := by decide
  rw [eq] at h
  exact h

def r2 : Rule Lazy.Need.needSig := Lazy.Need.ruleS
def n2_0 : Name := .made n1_0 (.base 3) 0
def n2_1 : Name := .made n1_0 (.base 3) 1
def n2_2 : Name := .made n1_0 (.base 3) 2
def n2_3 : Name := .made n1_0 (.base 3) 3
def after2 : Net Lazy.Need.needSig := fire after1 r2 n1_0 (.base 3)
set_option maxRecDepth 8192 in
theorem enabled2 : Enabled after1 r2 n1_0 (.base 3) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step2 : Event.LStep Lazy.Need.needTable after1 (n1_0, (.base 3)) after2 :=
  .fire (by decide) enabled2
theorem wf2 : WF after2 := step2.wf Lazy.Need.needTable_wellFormed wf1
def names2 : List Name := [(.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), (.base 14), n0_1, n2_0, n2_1, n2_2, n2_3]
theorem support2 (x : Name) : (after2.agents x).isSome ↔ x ∈ names2 := by
  have h := Lazy.support_after_fire wf1 enabled2 names1 support1 x
  have eq : (names1).filter (fun n => decide (n ≠ n1_0 ∧ n ≠ (.base 3))) ++
      Lazy.allocated r2 n1_0 (.base 3) = names2 := by decide
  rw [eq] at h
  exact h

def r3 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleDL)
def n3_0 : Name := .made n2_0 (.base 14) 0
def n3_1 : Name := .made n2_0 (.base 14) 1
def after3 : Net Lazy.Need.needSig := fire after2 r3 n2_0 (.base 14)
set_option maxRecDepth 8192 in
theorem enabled3 : Enabled after2 r3 n2_0 (.base 14) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step3 : Event.LStep Lazy.Need.needTable after2 (n2_0, (.base 14)) after3 :=
  .fire (by decide) enabled3
theorem wf3 : WF after3 := step3.wf Lazy.Need.needTable_wellFormed wf2
def names3 : List Name := [(.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_1, n2_2, n2_3, n3_0, n3_1]
theorem support3 (x : Name) : (after3.agents x).isSome ↔ x ∈ names3 := by
  have h := Lazy.support_after_fire wf2 enabled3 names2 support2 x
  have eq : (names2).filter (fun n => decide (n ≠ n2_0 ∧ n ≠ (.base 14))) ++
      Lazy.allocated r3 n2_0 (.base 14) = names3 := by decide
  rw [eq] at h
  exact h

def r4 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.forceRule (.old .A))
def n4_0 : Name := .made n2_3 n2_1 0
def n4_1 : Name := .made n2_3 n2_1 1
def after4 : Net Lazy.Need.needSig := fire after3 r4 n2_3 n2_1
set_option maxRecDepth 8192 in
theorem enabled4 : Enabled after3 r4 n2_3 n2_1 :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step4 : Event.LStep Lazy.Need.needTable after3 (n2_3, n2_1) after4 :=
  .fire (by decide) enabled4
theorem wf4 : WF after4 := step4.wf Lazy.Need.needTable_wellFormed wf3
def names4 : List Name := [(.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_2, n3_0, n3_1, n4_0, n4_1]
theorem support4 (x : Name) : (after4.agents x).isSome ↔ x ∈ names4 := by
  have h := Lazy.support_after_fire wf3 enabled4 names3 support3 x
  have eq : (names3).filter (fun n => decide (n ≠ n2_3 ∧ n ≠ n2_1)) ++
      Lazy.allocated r4 n2_3 n2_1 = names4 := by decide
  rw [eq] at h
  exact h

def r5 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAF)
def n5_0 : Name := .made n4_0 (.base 4) 0
def after5 : Net Lazy.Need.needSig := fire after4 r5 n4_0 (.base 4)
set_option maxRecDepth 8192 in
theorem enabled5 : Enabled after4 r5 n4_0 (.base 4) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step5 : Event.LStep Lazy.Need.needTable after4 (n4_0, (.base 4)) after5 :=
  .fire (by decide) enabled5
theorem wf5 : WF after5 := step5.wf Lazy.Need.needTable_wellFormed wf4
def names5 : List Name := [(.base 5), (.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_2, n3_0, n3_1, n4_1, n5_0]
theorem support5 (x : Name) : (after5.agents x).isSome ↔ x ∈ names5 := by
  have h := Lazy.support_after_fire wf4 enabled5 names4 support4 x
  have eq : (names4).filter (fun n => decide (n ≠ n4_0 ∧ n ≠ (.base 4))) ++
      Lazy.allocated r5 n4_0 (.base 4) = names5 := by decide
  rw [eq] at h
  exact h

end TreeCalculus.Ix.Share.Repeated
