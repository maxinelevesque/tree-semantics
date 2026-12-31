/-
# Call by name duplicates the suspended S argument

**`run`** checks every enabled pair of the common S program and reaches
`output`, with the strict value, no other agents, and no loops. The
21 interaction labels are actual F3 events. Support is propagated
through each firing rather than assumed from root readback.

Not proved here. This finite certificate establishes this program only;
general recursive S soundness and general cost inequalities remain open.
-/
import TreeCalculus.IxLazyShareExampleCore

namespace TreeCalculus.Ix.Lazy.SharingExample.NameRun

local instance : DecidableEq Need.needSig.Kind := Need.needSig.kindDecEq
local instance : DecidableEq lazySig.Kind := lazySig.kindDecEq

def r0 : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule .N)
def n0_0 : Name := .made (.base 0) (.base 1) 0
def n0_1 : Name := .made (.base 0) (.base 1) 1
def after0 : Net Need.needSig := fire start r0 (.base 0) (.base 1)
set_option maxRecDepth 8192 in
theorem enabled0 : Enabled start r0 (.base 0) (.base 1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step0 : Event.LStep CallByName.nameTable start ((.base 0), (.base 1)) after0 :=
  .fire (by decide) enabled0
theorem wf0 : WF after0 := step0.wf CallByName.nameTable_wellFormed start_wf
def names0 : List Name := [(.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (n0_0), (n0_1)]
theorem support0 (x : Name) : (after0.agents x).isSome ↔ x ∈ names0 := by
  have h := support_after_fire start_wf enabled0 [(.base 0), (.base 1), (.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8)] start_support x
  have eq : ([(.base 0), (.base 1), (.base 2), (.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8)]).filter (fun n => decide (n ≠ (.base 0) ∧ n ≠ (.base 1))) ++
      allocated r0 (.base 0) (.base 1) = names0 := by decide
  rw [eq] at h
  exact h

def r1 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAF)
def n1_0 : Name := .made (n0_0) (.base 2) 0
def after1 : Net Need.needSig := fire after0 r1 (n0_0) (.base 2)
set_option maxRecDepth 8192 in
theorem enabled1 : Enabled after0 r1 (n0_0) (.base 2) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step1 : Event.LStep CallByName.nameTable after0 ((n0_0), (.base 2)) after1 :=
  .fire (by decide) enabled1
theorem wf1 : WF after1 := step1.wf CallByName.nameTable_wellFormed wf0
def names1 : List Name := [(.base 3), (.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (n0_1), (n1_0)]
theorem support1 (x : Name) : (after1.agents x).isSome ↔ x ∈ names1 := by
  have h := support_after_fire wf0 enabled1 names0 support0 x
  have eq : (names0).filter (fun n => decide (n ≠ (n0_0) ∧ n ≠ (.base 2))) ++
      allocated r1 (n0_0) (.base 2) = names1 := by decide
  rw [eq] at h
  exact h

def r2 : Rule Need.needSig := Need.ruleS
def n2_0 : Name := .made (n1_0) (.base 3) 0
def n2_1 : Name := .made (n1_0) (.base 3) 1
def n2_2 : Name := .made (n1_0) (.base 3) 2
def n2_3 : Name := .made (n1_0) (.base 3) 3
def after2 : Net Need.needSig := fire after1 r2 (n1_0) (.base 3)
set_option maxRecDepth 8192 in
theorem enabled2 : Enabled after1 r2 (n1_0) (.base 3) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step2 : Event.LStep CallByName.nameTable after1 ((n1_0), (.base 3)) after2 :=
  .fire (by decide) enabled2
theorem wf2 : WF after2 := step2.wf CallByName.nameTable_wellFormed wf1
def names2 : List Name := [(.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (n0_1), (n2_0), (n2_1), (n2_2), (n2_3)]
theorem support2 (x : Name) : (after2.agents x).isSome ↔ x ∈ names2 := by
  have h := support_after_fire wf1 enabled2 names1 support1 x
  have eq : (names1).filter (fun n => decide (n ≠ (n1_0) ∧ n ≠ (.base 3))) ++
      allocated r2 (n1_0) (.base 3) = names2 := by decide
  rw [eq] at h
  exact h

def r3 : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule (.old .A))
def n3_0 : Name := .made (n2_3) (n2_1) 0
def n3_1 : Name := .made (n2_3) (n2_1) 1
def after3 : Net Need.needSig := fire after2 r3 (n2_3) (n2_1)
set_option maxRecDepth 8192 in
theorem enabled3 : Enabled after2 r3 (n2_3) (n2_1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step3 : Event.LStep CallByName.nameTable after2 ((n2_3), (n2_1)) after3 :=
  .fire (by decide) enabled3
theorem wf3 : WF after3 := step3.wf CallByName.nameTable_wellFormed wf2
def names3 : List Name := [(.base 4), (.base 5), (.base 6), (.base 7), (.base 8), (n0_1), (n2_0), (n2_2), (n3_0), (n3_1)]
theorem support3 (x : Name) : (after3.agents x).isSome ↔ x ∈ names3 := by
  have h := support_after_fire wf2 enabled3 names2 support2 x
  have eq : (names2).filter (fun n => decide (n ≠ (n2_3) ∧ n ≠ (n2_1))) ++
      allocated r3 (n2_3) (n2_1) = names3 := by decide
  rw [eq] at h
  exact h

def r4 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAL)
def n4_0 : Name := .made (n3_0) (.base 4) 0
def after4 : Net Need.needSig := fire after3 r4 (n3_0) (.base 4)
set_option maxRecDepth 8192 in
theorem enabled4 : Enabled after3 r4 (n3_0) (.base 4) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step4 : Event.LStep CallByName.nameTable after3 ((n3_0), (.base 4)) after4 :=
  .fire (by decide) enabled4
theorem wf4 : WF after4 := step4.wf CallByName.nameTable_wellFormed wf3
def names4 : List Name := [(.base 5), (.base 6), (.base 7), (.base 8), (n0_1), (n2_0), (n2_2), (n3_1), (n4_0)]
theorem support4 (x : Name) : (after4.agents x).isSome ↔ x ∈ names4 := by
  have h := support_after_fire wf3 enabled4 names3 support3 x
  have eq : (names3).filter (fun n => decide (n ≠ (n3_0) ∧ n ≠ (.base 4))) ++
      allocated r4 (n3_0) (.base 4) = names4 := by decide
  rw [eq] at h
  exact h

def r5 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAS)
def n5_0 : Name := .made (n3_1) (n4_0) 0
def after5 : Net Need.needSig := fire after4 r5 (n3_1) (n4_0)
set_option maxRecDepth 8192 in
theorem enabled5 : Enabled after4 r5 (n3_1) (n4_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step5 : Event.LStep CallByName.nameTable after4 ((n3_1), (n4_0)) after5 :=
  .fire (by decide) enabled5
theorem wf5 : WF after5 := step5.wf CallByName.nameTable_wellFormed wf4
def names5 : List Name := [(.base 5), (.base 6), (.base 7), (.base 8), (n0_1), (n2_0), (n2_2), (n5_0)]
theorem support5 (x : Name) : (after5.agents x).isSome ↔ x ∈ names5 := by
  have h := support_after_fire wf4 enabled5 names4 support4 x
  have eq : (names4).filter (fun n => decide (n ≠ (n3_1) ∧ n ≠ (n4_0))) ++
      allocated r5 (n3_1) (n4_0) = names5 := by decide
  rw [eq] at h
  exact h

def r6 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNF
def n6_0 : Name := .made (n0_1) (n5_0) 0
def n6_1 : Name := .made (n0_1) (n5_0) 1
def n6_2 : Name := .made (n0_1) (n5_0) 2
def after6 : Net Need.needSig := fire after5 r6 (n0_1) (n5_0)
set_option maxRecDepth 8192 in
theorem enabled6 : Enabled after5 r6 (n0_1) (n5_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step6 : Event.LStep CallByName.nameTable after5 ((n0_1), (n5_0)) after6 :=
  .fire (by decide) enabled6
theorem wf6 : WF after6 := step6.wf CallByName.nameTable_wellFormed wf5
def names6 : List Name := [(.base 5), (.base 6), (.base 7), (.base 8), (n2_0), (n2_2), (n6_0), (n6_1), (n6_2)]
theorem support6 (x : Name) : (after6.agents x).isSome ↔ x ∈ names6 := by
  have h := support_after_fire wf5 enabled6 names5 support5 x
  have eq : (names5).filter (fun n => decide (n ≠ (n0_1) ∧ n ≠ (n5_0))) ++
      allocated r6 (n0_1) (n5_0) = names6 := by decide
  rw [eq] at h
  exact h

def r7 : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule .N)
def n7_0 : Name := .made (n6_1) (n2_2) 0
def n7_1 : Name := .made (n6_1) (n2_2) 1
def after7 : Net Need.needSig := fire after6 r7 (n6_1) (n2_2)
set_option maxRecDepth 8192 in
theorem enabled7 : Enabled after6 r7 (n6_1) (n2_2) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step7 : Event.LStep CallByName.nameTable after6 ((n6_1), (n2_2)) after7 :=
  .fire (by decide) enabled7
theorem wf7 : WF after7 := step7.wf CallByName.nameTable_wellFormed wf6
def names7 : List Name := [(.base 5), (.base 6), (.base 7), (.base 8), (n2_0), (n6_0), (n6_2), (n7_0), (n7_1)]
theorem support7 (x : Name) : (after7.agents x).isSome ↔ x ∈ names7 := by
  have h := support_after_fire wf6 enabled7 names6 support6 x
  have eq : (names6).filter (fun n => decide (n ≠ (n6_1) ∧ n ≠ (n2_2))) ++
      allocated r7 (n6_1) (n2_2) = names7 := by decide
  rw [eq] at h
  exact h

def r8 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAL)
def n8_0 : Name := .made (n7_0) (.base 5) 0
def after8 : Net Need.needSig := fire after7 r8 (n7_0) (.base 5)
set_option maxRecDepth 8192 in
theorem enabled8 : Enabled after7 r8 (n7_0) (.base 5) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step8 : Event.LStep CallByName.nameTable after7 ((n7_0), (.base 5)) after8 :=
  .fire (by decide) enabled8
theorem wf8 : WF after8 := step8.wf CallByName.nameTable_wellFormed wf7
def names8 : List Name := [(.base 6), (.base 7), (.base 8), (n2_0), (n6_0), (n6_2), (n7_1), (n8_0)]
theorem support8 (x : Name) : (after8.agents x).isSome ↔ x ∈ names8 := by
  have h := support_after_fire wf7 enabled8 names7 support7 x
  have eq : (names7).filter (fun n => decide (n ≠ (n7_0) ∧ n ≠ (.base 5))) ++
      allocated r8 (n7_0) (.base 5) = names8 := by decide
  rw [eq] at h
  exact h

def r9 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNS
def n9_0 : Name := .made (n7_1) (n8_0) 0
def n9_1 : Name := .made (n7_1) (n8_0) 1
def after9 : Net Need.needSig := fire after8 r9 (n7_1) (n8_0)
set_option maxRecDepth 8192 in
theorem enabled9 : Enabled after8 r9 (n7_1) (n8_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step9 : Event.LStep CallByName.nameTable after8 ((n7_1), (n8_0)) after9 :=
  .fire (by decide) enabled9
theorem wf9 : WF after9 := step9.wf CallByName.nameTable_wellFormed wf8
def names9 : List Name := [(.base 6), (.base 7), (.base 8), (n2_0), (n6_0), (n6_2), (n9_0), (n9_1)]
theorem support9 (x : Name) : (after9.agents x).isSome ↔ x ∈ names9 := by
  have h := support_after_fire wf8 enabled9 names8 support8 x
  have eq : (names8).filter (fun n => decide (n ≠ (n7_1) ∧ n ≠ (n8_0))) ++
      allocated r9 (n7_1) (n8_0) = names9 := by decide
  rw [eq] at h
  exact h

def r10 : Rule Need.needSig := CallByName.copySuspension .D
def n10_0 : Name := .made (n2_0) (.base 6) 0
def n10_1 : Name := .made (n2_0) (.base 6) 1
def n10_2 : Name := .made (n2_0) (.base 6) 2
def n10_3 : Name := .made (n2_0) (.base 6) 3
def after10 : Net Need.needSig := fire after9 r10 (n2_0) (.base 6)
set_option maxRecDepth 8192 in
theorem enabled10 : Enabled after9 r10 (n2_0) (.base 6) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step10 : Event.LStep CallByName.nameTable after9 ((n2_0), (.base 6)) after10 :=
  .fire (by decide) enabled10
theorem wf10 : WF after10 := step10.wf CallByName.nameTable_wellFormed wf9
def names10 : List Name := [(.base 7), (.base 8), (n6_0), (n6_2), (n9_0), (n9_1), (n10_0), (n10_1), (n10_2), (n10_3)]
theorem support10 (x : Name) : (after10.agents x).isSome ↔ x ∈ names10 := by
  have h := support_after_fire wf9 enabled10 names9 support9 x
  have eq : (names9).filter (fun n => decide (n ≠ (n2_0) ∧ n ≠ (.base 6))) ++
      allocated r10 (n2_0) (.base 6) = names10 := by decide
  rw [eq] at h
  exact h

def r11 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleDL)
def n11_0 : Name := .made (n10_2) (.base 7) 0
def n11_1 : Name := .made (n10_2) (.base 7) 1
def after11 : Net Need.needSig := fire after10 r11 (n10_2) (.base 7)
set_option maxRecDepth 8192 in
theorem enabled11 : Enabled after10 r11 (n10_2) (.base 7) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step11 : Event.LStep CallByName.nameTable after10 ((n10_2), (.base 7)) after11 :=
  .fire (by decide) enabled11
theorem wf11 : WF after11 := step11.wf CallByName.nameTable_wellFormed wf10
def names11 : List Name := [(.base 8), (n6_0), (n6_2), (n9_0), (n9_1), (n10_0), (n10_1), (n10_3), (n11_0), (n11_1)]
theorem support11 (x : Name) : (after11.agents x).isSome ↔ x ∈ names11 := by
  have h := support_after_fire wf10 enabled11 names10 support10 x
  have eq : (names10).filter (fun n => decide (n ≠ (n10_2) ∧ n ≠ (.base 7))) ++
      allocated r11 (n10_2) (.base 7) = names11 := by decide
  rw [eq] at h
  exact h

def r12 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleDL)
def n12_0 : Name := .made (n10_3) (.base 8) 0
def n12_1 : Name := .made (n10_3) (.base 8) 1
def after12 : Net Need.needSig := fire after11 r12 (n10_3) (.base 8)
set_option maxRecDepth 8192 in
theorem enabled12 : Enabled after11 r12 (n10_3) (.base 8) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step12 : Event.LStep CallByName.nameTable after11 ((n10_3), (.base 8)) after12 :=
  .fire (by decide) enabled12
theorem wf12 : WF after12 := step12.wf CallByName.nameTable_wellFormed wf11
def names12 : List Name := [(n6_0), (n6_2), (n9_0), (n9_1), (n10_0), (n10_1), (n11_0), (n11_1), (n12_0), (n12_1)]
theorem support12 (x : Name) : (after12.agents x).isSome ↔ x ∈ names12 := by
  have h := support_after_fire wf11 enabled12 names11 support11 x
  have eq : (names11).filter (fun n => decide (n ≠ (n10_3) ∧ n ≠ (.base 8))) ++
      allocated r12 (n10_3) (.base 8) = names12 := by decide
  rw [eq] at h
  exact h

def r13 : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule .N)
def n13_0 : Name := .made (n6_0) (n10_0) 0
def n13_1 : Name := .made (n6_0) (n10_0) 1
def after13 : Net Need.needSig := fire after12 r13 (n6_0) (n10_0)
set_option maxRecDepth 8192 in
theorem enabled13 : Enabled after12 r13 (n6_0) (n10_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step13 : Event.LStep CallByName.nameTable after12 ((n6_0), (n10_0)) after13 :=
  .fire (by decide) enabled13
theorem wf13 : WF after13 := step13.wf CallByName.nameTable_wellFormed wf12
def names13 : List Name := [(n6_2), (n9_0), (n9_1), (n10_1), (n11_0), (n11_1), (n12_0), (n12_1), (n13_0), (n13_1)]
theorem support13 (x : Name) : (after13.agents x).isSome ↔ x ∈ names13 := by
  have h := support_after_fire wf12 enabled13 names12 support12 x
  have eq : (names12).filter (fun n => decide (n ≠ (n6_0) ∧ n ≠ (n10_0))) ++
      allocated r13 (n6_0) (n10_0) = names13 := by decide
  rw [eq] at h
  exact h

def r14 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAL)
def n14_0 : Name := .made (n13_0) (n11_0) 0
def after14 : Net Need.needSig := fire after13 r14 (n13_0) (n11_0)
set_option maxRecDepth 8192 in
theorem enabled14 : Enabled after13 r14 (n13_0) (n11_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step14 : Event.LStep CallByName.nameTable after13 ((n13_0), (n11_0)) after14 :=
  .fire (by decide) enabled14
theorem wf14 : WF after14 := step14.wf CallByName.nameTable_wellFormed wf13
def names14 : List Name := [(n6_2), (n9_0), (n9_1), (n10_1), (n11_1), (n12_0), (n12_1), (n13_1), (n14_0)]
theorem support14 (x : Name) : (after14.agents x).isSome ↔ x ∈ names14 := by
  have h := support_after_fire wf13 enabled14 names13 support13 x
  have eq : (names13).filter (fun n => decide (n ≠ (n13_0) ∧ n ≠ (n11_0))) ++
      allocated r14 (n13_0) (n11_0) = names14 := by decide
  rw [eq] at h
  exact h

def r15 : Rule Need.needSig := Need.dispatchTranslation.rule (forceRule .N)
def n15_0 : Name := .made (n9_0) (n10_1) 0
def n15_1 : Name := .made (n9_0) (n10_1) 1
def after15 : Net Need.needSig := fire after14 r15 (n9_0) (n10_1)
set_option maxRecDepth 8192 in
theorem enabled15 : Enabled after14 r15 (n9_0) (n10_1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step15 : Event.LStep CallByName.nameTable after14 ((n9_0), (n10_1)) after15 :=
  .fire (by decide) enabled15
theorem wf15 : WF after15 := step15.wf CallByName.nameTable_wellFormed wf14
def names15 : List Name := [(n6_2), (n9_1), (n11_1), (n12_0), (n12_1), (n13_1), (n14_0), (n15_0), (n15_1)]
theorem support15 (x : Name) : (after15.agents x).isSome ↔ x ∈ names15 := by
  have h := support_after_fire wf14 enabled15 names14 support14 x
  have eq : (names14).filter (fun n => decide (n ≠ (n9_0) ∧ n ≠ (n10_1))) ++
      allocated r15 (n9_0) (n10_1) = names15 := by decide
  rw [eq] at h
  exact h

def r16 : Rule Need.needSig := Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAL)
def n16_0 : Name := .made (n15_0) (n11_1) 0
def after16 : Net Need.needSig := fire after15 r16 (n15_0) (n11_1)
set_option maxRecDepth 8192 in
theorem enabled16 : Enabled after15 r16 (n15_0) (n11_1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step16 : Event.LStep CallByName.nameTable after15 ((n15_0), (n11_1)) after16 :=
  .fire (by decide) enabled16
theorem wf16 : WF after16 := step16.wf CallByName.nameTable_wellFormed wf15
def names16 : List Name := [(n6_2), (n9_1), (n12_0), (n12_1), (n13_1), (n14_0), (n15_1), (n16_0)]
theorem support16 (x : Name) : (after16.agents x).isSome ↔ x ∈ names16 := by
  have h := support_after_fire wf15 enabled16 names15 support15 x
  have eq : (names15).filter (fun n => decide (n ≠ (n15_0) ∧ n ≠ (n11_1))) ++
      allocated r16 (n15_0) (n11_1) = names16 := by decide
  rw [eq] at h
  exact h

def r17 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNS
def n17_0 : Name := .made (n13_1) (n14_0) 0
def n17_1 : Name := .made (n13_1) (n14_0) 1
def after17 : Net Need.needSig := fire after16 r17 (n13_1) (n14_0)
set_option maxRecDepth 8192 in
theorem enabled17 : Enabled after16 r17 (n13_1) (n14_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step17 : Event.LStep CallByName.nameTable after16 ((n13_1), (n14_0)) after17 :=
  .fire (by decide) enabled17
theorem wf17 : WF after17 := step17.wf CallByName.nameTable_wellFormed wf16
def names17 : List Name := [(n6_2), (n9_1), (n12_0), (n12_1), (n15_1), (n16_0), (n17_0), (n17_1)]
theorem support17 (x : Name) : (after17.agents x).isSome ↔ x ∈ names17 := by
  have h := support_after_fire wf16 enabled17 names16 support16 x
  have eq : (names16).filter (fun n => decide (n ≠ (n13_1) ∧ n ≠ (n14_0))) ++
      allocated r17 (n13_1) (n14_0) = names17 := by decide
  rw [eq] at h
  exact h

def r18 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNL
def n18_0 : Name := .made (n17_0) (n12_0) 0
def after18 : Net Need.needSig := fire after17 r18 (n17_0) (n12_0)
set_option maxRecDepth 8192 in
theorem enabled18 : Enabled after17 r18 (n17_0) (n12_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step18 : Event.LStep CallByName.nameTable after17 ((n17_0), (n12_0)) after18 :=
  .fire (by decide) enabled18
theorem wf18 : WF after18 := step18.wf CallByName.nameTable_wellFormed wf17
def names18 : List Name := [(n6_2), (n9_1), (n12_1), (n15_1), (n16_0), (n17_1), (n18_0)]
theorem support18 (x : Name) : (after18.agents x).isSome ↔ x ∈ names18 := by
  have h := support_after_fire wf17 enabled18 names17 support17 x
  have eq : (names17).filter (fun n => decide (n ≠ (n17_0) ∧ n ≠ (n12_0))) ++
      allocated r18 (n17_0) (n12_0) = names18 := by decide
  rw [eq] at h
  exact h

def r19 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNS
def n19_0 : Name := .made (n15_1) (n16_0) 0
def n19_1 : Name := .made (n15_1) (n16_0) 1
def after19 : Net Need.needSig := fire after18 r19 (n15_1) (n16_0)
set_option maxRecDepth 8192 in
theorem enabled19 : Enabled after18 r19 (n15_1) (n16_0) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step19 : Event.LStep CallByName.nameTable after18 ((n15_1), (n16_0)) after19 :=
  .fire (by decide) enabled19
theorem wf19 : WF after19 := step19.wf CallByName.nameTable_wellFormed wf18
def names19 : List Name := [(n6_2), (n9_1), (n12_1), (n17_1), (n18_0), (n19_0), (n19_1)]
theorem support19 (x : Name) : (after19.agents x).isSome ↔ x ∈ names19 := by
  have h := support_after_fire wf18 enabled19 names18 support18 x
  have eq : (names18).filter (fun n => decide (n ≠ (n15_1) ∧ n ≠ (n16_0))) ++
      allocated r19 (n15_1) (n16_0) = names19 := by decide
  rw [eq] at h
  exact h

def r20 : Rule Need.needSig := Need.dispatchTranslation.rule ruleNL
def n20_0 : Name := .made (n19_0) (n12_1) 0
def after20 : Net Need.needSig := fire after19 r20 (n19_0) (n12_1)
set_option maxRecDepth 8192 in
theorem enabled20 : Enabled after19 r20 (n19_0) (n12_1) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step20 : Event.LStep CallByName.nameTable after19 ((n19_0), (n12_1)) after20 :=
  .fire (by decide) enabled20
theorem wf20 : WF after20 := step20.wf CallByName.nameTable_wellFormed wf19
def names20 : List Name := [(n6_2), (n9_1), (n17_1), (n18_0), (n19_1), (n20_0)]
theorem support20 (x : Name) : (after20.agents x).isSome ↔ x ∈ names20 := by
  have h := support_after_fire wf19 enabled20 names19 support19 x
  have eq : (names19).filter (fun n => decide (n ≠ (n19_0) ∧ n ≠ (n12_1))) ++
      allocated r20 (n19_0) (n12_1) = names20 := by decide
  rw [eq] at h
  exact h

def labels : List Event.Label := [((.base 0), (.base 1)), ((n0_0), (.base 2)), ((n1_0), (.base 3)), ((n2_3), (n2_1)), ((n3_0), (.base 4)), ((n3_1), (n4_0)), ((n0_1), (n5_0)), ((n6_1), (n2_2)), ((n7_0), (.base 5)), ((n7_1), (n8_0)), ((n2_0), (.base 6)), ((n10_2), (.base 7)), ((n10_3), (.base 8)), ((n6_0), (n10_0)), ((n13_0), (n11_0)), ((n9_0), (n10_1)), ((n15_0), (n11_1)), ((n13_1), (n14_0)), ((n17_0), (n12_0)), ((n15_1), (n16_0)), ((n19_0), (n12_1))]
theorem run : Event.Run CallByName.nameTable start labels after20 :=
  .cons step0 (.cons step1 (.cons step2 (.cons step3 (.cons step4 (.cons step5 (.cons step6 (.cons step7 (.cons step8 (.cons step9 (.cons step10 (.cons step11 (.cons step12 (.cons step13 (.cons step14 (.cons step15 (.cons step16 (.cons step17 (.cons step18 (.cons step19 (.cons step20 (.nil _)))))))))))))))))))))

set_option maxRecDepth 8192 in
theorem output : Need.Output after20 value := by
  refine ⟨[(n6_2), (n17_1), (n18_0), (n9_1), (n19_1), (n20_0)], ⟨(.binary (tag := false) (by decide) (by
      change ((after20.agents n6_2).map Need.forgetKind) = some (Kind.old .F)
      decide) (.stem (by decide) (by decide) (.leaf (by decide) (by decide))) (.stem (by decide) (by decide) (.stem (by decide) (by decide) (.leaf (by decide) (by decide))))), by decide, ?_⟩, ?_, by decide⟩
  · intro a ha
    simp [Port.owner]
  · intro x
    have h := support20 x
    change ((after20.agents x).map Need.forgetKind).isSome ↔ _
    cases ha : after20.agents x with
    | none =>
      change (false = true) ↔ _
      simpa [ha, names20, List.mem_cons, or_comm, or_left_comm, or_assoc] using h
    | some k =>
      change (true = true) ↔ _
      simpa [ha, names20, List.mem_cons, or_comm, or_left_comm, or_assoc] using h

theorem normal : Normal CallByName.nameTable after20 := CallByName.output_normal output
def argumentBody : List Event.Label := [((n6_0), (n10_0)), ((n13_0), (n11_0)), ((n9_0), (n10_1)), ((n15_0), (n11_1))]
theorem argument_body_work : Need.attributedWork argumentBody labels = 4 := by decide
theorem work : Need.cost labels = 21 := rfl

end TreeCalculus.Ix.Lazy.SharingExample.NameRun
