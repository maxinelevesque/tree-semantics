/-
# Checked need firings 6 through 11 of the repeated-application example

`after6` through `after11` are actual firings of the N-driven net for
S memoEx memoEx applied to leaf. **`enabled6`** through **`enabled11`**
check their principal pairs; the `step` and `wf` certificates realize these
firings. **`support11`** proves the exact remaining agent support by
propagating it through each firing, including freshly created names.

Not proved here. This is a finite run segment, not a general S simulation.
The final segment is composed with the others before asserting a complete
output or comparing counters from different implementations.
-/
import TreeCalculus.IxShareRepeatRun1

namespace TreeCalculus.Ix.Share.Repeated

def r6 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleTF)
def n6_0 : Name := .made n5_0 (.base 5) 0
def after6 : Net Lazy.Need.needSig := fire after5 r6 n5_0 (.base 5)
set_option maxRecDepth 8192 in
theorem enabled6 : Enabled after5 r6 n5_0 (.base 5) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step6 : Event.LStep Lazy.Need.needTable after5 (n5_0, (.base 5)) after6 :=
  .fire (by decide) enabled6
theorem wf6 : WF after6 := step6.wf Lazy.Need.needTable_wellFormed wf5
def names6 : List Name := [(.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_2, n3_0, n3_1, n4_1, n6_0]
theorem support6 (x : Name) : (after6.agents x).isSome ↔ x ∈ names6 := by
  have h := Lazy.support_after_fire wf5 enabled6 names5 support5 x
  have eq : (names5).filter (fun n => decide (n ≠ n5_0 ∧ n ≠ (.base 5))) ++
      Lazy.allocated r6 n5_0 (.base 5) = names6 := by decide
  rw [eq] at h
  exact h

def r7 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleSelL)
def n7_0 : Name := .made n6_0 n3_0 0
def n7_1 : Name := .made n6_0 n3_0 1
def after7 : Net Lazy.Need.needSig := fire after6 r7 n6_0 n3_0
set_option maxRecDepth 8192 in
theorem enabled7 : Enabled after6 r7 n6_0 n3_0 :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step7 : Event.LStep Lazy.Need.needTable after6 (n6_0, n3_0) after7 :=
  .fire (by decide) enabled7
theorem wf7 : WF after7 := step7.wf Lazy.Need.needTable_wellFormed wf6
def names7 : List Name := [(.base 6), (.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_2, n3_1, n4_1, n7_0, n7_1]
theorem support7 (x : Name) : (after7.agents x).isSome ↔ x ∈ names7 := by
  have h := Lazy.support_after_fire wf6 enabled7 names6 support6 x
  have eq : (names6).filter (fun n => decide (n ≠ n6_0 ∧ n ≠ n3_0)) ++
      Lazy.allocated r7 n6_0 n3_0 = names7 := by decide
  rw [eq] at h
  exact h

def r8 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAL)
def n8_0 : Name := .made n4_1 (.base 6) 0
def after8 : Net Lazy.Need.needSig := fire after7 r8 n4_1 (.base 6)
set_option maxRecDepth 8192 in
theorem enabled8 : Enabled after7 r8 n4_1 (.base 6) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step8 : Event.LStep Lazy.Need.needTable after7 (n4_1, (.base 6)) after8 :=
  .fire (by decide) enabled8
theorem wf8 : WF after8 := step8.wf Lazy.Need.needTable_wellFormed wf7
def names8 : List Name := [(.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n0_1, n2_2, n3_1, n7_0, n7_1, n8_0]
theorem support8 (x : Name) : (after8.agents x).isSome ↔ x ∈ names8 := by
  have h := Lazy.support_after_fire wf7 enabled8 names7 support7 x
  have eq : (names7).filter (fun n => decide (n ≠ n4_1 ∧ n ≠ (.base 6))) ++
      Lazy.allocated r8 n4_1 (.base 6) = names8 := by decide
  rw [eq] at h
  exact h

def r9 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule Lazy.ruleNS
def n9_0 : Name := .made n0_1 n8_0 0
def n9_1 : Name := .made n0_1 n8_0 1
def after9 : Net Lazy.Need.needSig := fire after8 r9 n0_1 n8_0
set_option maxRecDepth 8192 in
theorem enabled9 : Enabled after8 r9 n0_1 n8_0 :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step9 : Event.LStep Lazy.Need.needTable after8 (n0_1, n8_0) after9 :=
  .fire (by decide) enabled9
theorem wf9 : WF after9 := step9.wf Lazy.Need.needTable_wellFormed wf8
def names9 : List Name := [(.base 7), (.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n2_2, n3_1, n7_0, n7_1, n9_0, n9_1]
theorem support9 (x : Name) : (after9.agents x).isSome ↔ x ∈ names9 := by
  have h := Lazy.support_after_fire wf8 enabled9 names8 support8 x
  have eq : (names8).filter (fun n => decide (n ≠ n0_1 ∧ n ≠ n8_0)) ++
      Lazy.allocated r9 n0_1 n8_0 = names9 := by decide
  rw [eq] at h
  exact h

def r10 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleEL)
def after10 : Net Lazy.Need.needSig := fire after9 r10 n7_0 (.base 7)
set_option maxRecDepth 8192 in
theorem enabled10 : Enabled after9 r10 n7_0 (.base 7) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step10 : Event.LStep Lazy.Need.needTable after9 (n7_0, (.base 7)) after10 :=
  .fire (by decide) enabled10
theorem wf10 : WF after10 := step10.wf Lazy.Need.needTable_wellFormed wf9
def names10 : List Name := [(.base 8), (.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n2_2, n3_1, n7_1, n9_0, n9_1]
theorem support10 (x : Name) : (after10.agents x).isSome ↔ x ∈ names10 := by
  have h := Lazy.support_after_fire wf9 enabled10 names9 support9 x
  have eq : (names9).filter (fun n => decide (n ≠ n7_0 ∧ n ≠ (.base 7))) ++
      Lazy.allocated r10 n7_0 (.base 7) = names10 := by decide
  rw [eq] at h
  exact h

def r11 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleEL)
def after11 : Net Lazy.Need.needSig := fire after10 r11 n7_1 (.base 8)
set_option maxRecDepth 8192 in
theorem enabled11 : Enabled after10 r11 n7_1 (.base 8) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step11 : Event.LStep Lazy.Need.needTable after10 (n7_1, (.base 8)) after11 :=
  .fire (by decide) enabled11
theorem wf11 : WF after11 := step11.wf Lazy.Need.needTable_wellFormed wf10
def names11 : List Name := [(.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n2_2, n3_1, n9_0, n9_1]
theorem support11 (x : Name) : (after11.agents x).isSome ↔ x ∈ names11 := by
  have h := Lazy.support_after_fire wf10 enabled11 names10 support10 x
  have eq : (names10).filter (fun n => decide (n ≠ n7_1 ∧ n ≠ (.base 8))) ++
      Lazy.allocated r11 n7_1 (.base 8) = names11 := by decide
  rw [eq] at h
  exact h

end TreeCalculus.Ix.Share.Repeated
