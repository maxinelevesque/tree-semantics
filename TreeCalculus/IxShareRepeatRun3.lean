/-
# Checked need firings 12 through 17 of the repeated-application example

`after12` through `after17` are actual firings of the N-driven net for
S memoEx memoEx applied to leaf. **`enabled12`** through **`enabled17`**
check their principal pairs; the `step` and `wf` certificates realize these
firings. **`support17`** proves the exact remaining agent support by
propagating it through each firing, including freshly created names.

Not proved here. This is a finite run segment, not a general S simulation.
The final segment is composed with the others before asserting a complete
output or comparing counters from different implementations.
-/
import TreeCalculus.IxShareRepeatRun2

namespace TreeCalculus.Ix.Share.Repeated

def r12 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.forceRule .N)
def n12_0 : Name := .made n9_0 n2_2 0
def n12_1 : Name := .made n9_0 n2_2 1
def after12 : Net Lazy.Need.needSig := fire after11 r12 n9_0 n2_2
set_option maxRecDepth 8192 in
theorem enabled12 : Enabled after11 r12 n9_0 n2_2 :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step12 : Event.LStep Lazy.Need.needTable after11 (n9_0, n2_2) after12 :=
  .fire (by decide) enabled12
theorem wf12 : WF after12 := step12.wf Lazy.Need.needTable_wellFormed wf11
def names12 : List Name := [(.base 9), (.base 10), (.base 11), (.base 12), (.base 13), n3_1, n9_1, n12_0, n12_1]
theorem support12 (x : Name) : (after12.agents x).isSome ↔ x ∈ names12 := by
  have h := Lazy.support_after_fire wf11 enabled12 names11 support11 x
  have eq : (names11).filter (fun n => decide (n ≠ n9_0 ∧ n ≠ n2_2)) ++
      Lazy.allocated r12 n9_0 n2_2 = names12 := by decide
  rw [eq] at h
  exact h

def r13 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleAF)
def n13_0 : Name := .made n12_0 (.base 9) 0
def after13 : Net Lazy.Need.needSig := fire after12 r13 n12_0 (.base 9)
set_option maxRecDepth 8192 in
theorem enabled13 : Enabled after12 r13 n12_0 (.base 9) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step13 : Event.LStep Lazy.Need.needTable after12 (n12_0, (.base 9)) after13 :=
  .fire (by decide) enabled13
theorem wf13 : WF after13 := step13.wf Lazy.Need.needTable_wellFormed wf12
def names13 : List Name := [(.base 10), (.base 11), (.base 12), (.base 13), n3_1, n9_1, n12_1, n13_0]
theorem support13 (x : Name) : (after13.agents x).isSome ↔ x ∈ names13 := by
  have h := Lazy.support_after_fire wf12 enabled13 names12 support12 x
  have eq : (names12).filter (fun n => decide (n ≠ n12_0 ∧ n ≠ (.base 9))) ++
      Lazy.allocated r13 n12_0 (.base 9) = names13 := by decide
  rw [eq] at h
  exact h

def r14 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleTF)
def n14_0 : Name := .made n13_0 (.base 10) 0
def after14 : Net Lazy.Need.needSig := fire after13 r14 n13_0 (.base 10)
set_option maxRecDepth 8192 in
theorem enabled14 : Enabled after13 r14 n13_0 (.base 10) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step14 : Event.LStep Lazy.Need.needTable after13 (n13_0, (.base 10)) after14 :=
  .fire (by decide) enabled14
theorem wf14 : WF after14 := step14.wf Lazy.Need.needTable_wellFormed wf13
def names14 : List Name := [(.base 11), (.base 12), (.base 13), n3_1, n9_1, n12_1, n14_0]
theorem support14 (x : Name) : (after14.agents x).isSome ↔ x ∈ names14 := by
  have h := Lazy.support_after_fire wf13 enabled14 names13 support13 x
  have eq : (names13).filter (fun n => decide (n ≠ n13_0 ∧ n ≠ (.base 10))) ++
      Lazy.allocated r14 n13_0 (.base 10) = names14 := by decide
  rw [eq] at h
  exact h

def r15 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleSelL)
def n15_0 : Name := .made n14_0 n3_1 0
def n15_1 : Name := .made n14_0 n3_1 1
def after15 : Net Lazy.Need.needSig := fire after14 r15 n14_0 n3_1
set_option maxRecDepth 8192 in
theorem enabled15 : Enabled after14 r15 n14_0 n3_1 :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step15 : Event.LStep Lazy.Need.needTable after14 (n14_0, n3_1) after15 :=
  .fire (by decide) enabled15
theorem wf15 : WF after15 := step15.wf Lazy.Need.needTable_wellFormed wf14
def names15 : List Name := [(.base 11), (.base 12), (.base 13), n9_1, n12_1, n15_0, n15_1]
theorem support15 (x : Name) : (after15.agents x).isSome ↔ x ∈ names15 := by
  have h := Lazy.support_after_fire wf14 enabled15 names14 support14 x
  have eq : (names14).filter (fun n => decide (n ≠ n14_0 ∧ n ≠ n3_1)) ++
      Lazy.allocated r15 n14_0 n3_1 = names15 := by decide
  rw [eq] at h
  exact h

def r16 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule Lazy.ruleNL
def n16_0 : Name := .made n12_1 (.base 11) 0
def after16 : Net Lazy.Need.needSig := fire after15 r16 n12_1 (.base 11)
set_option maxRecDepth 8192 in
theorem enabled16 : Enabled after15 r16 n12_1 (.base 11) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step16 : Event.LStep Lazy.Need.needTable after15 (n12_1, (.base 11)) after16 :=
  .fire (by decide) enabled16
theorem wf16 : WF after16 := step16.wf Lazy.Need.needTable_wellFormed wf15
def names16 : List Name := [(.base 12), (.base 13), n9_1, n15_0, n15_1, n16_0]
theorem support16 (x : Name) : (after16.agents x).isSome ↔ x ∈ names16 := by
  have h := Lazy.support_after_fire wf15 enabled16 names15 support15 x
  have eq : (names15).filter (fun n => decide (n ≠ n12_1 ∧ n ≠ (.base 11))) ++
      Lazy.allocated r16 n12_1 (.base 11) = names16 := by decide
  rw [eq] at h
  exact h

def r17 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleEL)
def after17 : Net Lazy.Need.needSig := fire after16 r17 n15_0 (.base 12)
set_option maxRecDepth 8192 in
theorem enabled17 : Enabled after16 r17 n15_0 (.base 12) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step17 : Event.LStep Lazy.Need.needTable after16 (n15_0, (.base 12)) after17 :=
  .fire (by decide) enabled17
theorem wf17 : WF after17 := step17.wf Lazy.Need.needTable_wellFormed wf16
def names17 : List Name := [(.base 13), n9_1, n15_1, n16_0]
theorem support17 (x : Name) : (after17.agents x).isSome ↔ x ∈ names17 := by
  have h := Lazy.support_after_fire wf16 enabled17 names16 support16 x
  have eq : (names16).filter (fun n => decide (n ≠ n15_0 ∧ n ≠ (.base 12))) ++
      Lazy.allocated r17 n15_0 (.base 12) = names17 := by decide
  rw [eq] at h
  exact h

end TreeCalculus.Ix.Share.Repeated
