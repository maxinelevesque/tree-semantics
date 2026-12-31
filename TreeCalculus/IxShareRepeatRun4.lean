/-
# Checked need firings 18 through 18 of the repeated-application example

`after18` through `after18` are actual firings of the N-driven net for
S memoEx memoEx applied to leaf. **`enabled18`** through **`enabled18`**
check their principal pairs; the `step` and `wf` certificates realize these
firings. **`support18`** proves the exact remaining agent support by
propagating it through each firing, including freshly created names.

Not proved here. This is a finite run segment, not a general S simulation.
The final segment is composed with the others before asserting a complete
output or comparing counters from different implementations.
-/
import TreeCalculus.IxShareRepeatRun3

namespace TreeCalculus.Ix.Share.Repeated

def r18 : Rule Lazy.Need.needSig := Lazy.Need.dispatchTranslation.rule (Lazy.eagerEmbedding.toMorphism.rule TC.ruleEL)
def after18 : Net Lazy.Need.needSig := fire after17 r18 n15_1 (.base 13)
set_option maxRecDepth 8192 in
theorem enabled18 : Enabled after17 r18 n15_1 (.base 13) :=
  ⟨by decide, by decide, by decide, .inl (by decide)⟩
theorem step18 : Event.LStep Lazy.Need.needTable after17 (n15_1, (.base 13)) after18 :=
  .fire (by decide) enabled18
theorem wf18 : WF after18 := step18.wf Lazy.Need.needTable_wellFormed wf17
def names18 : List Name := [n9_1, n16_0]
theorem support18 (x : Name) : (after18.agents x).isSome ↔ x ∈ names18 := by
  have h := Lazy.support_after_fire wf17 enabled18 names17 support17 x
  have eq : (names17).filter (fun n => decide (n ≠ n15_1 ∧ n ≠ (.base 13))) ++
      Lazy.allocated r18 n15_1 (.base 13) = names18 := by decide
  rw [eq] at h
  exact h

end TreeCalculus.Ix.Share.Repeated
