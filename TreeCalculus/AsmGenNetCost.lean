/-
# Exact interaction costs for net application

**`netAppC f x v n`** records an actual eager compiled run of length `n`
with garbage-free output `v`. **`netAppC_iff_evalNet`** identifies it with
the frozen seven-rule exact-cost semantics `Ix.TC.Cost.EvalNet`, using
adequacy for the converse. Forgetting the cost gives `netApp`.
**`netAppC_det`** makes both result and cost unique, and
**`netAppC_comparison_evalC`** transports the exact accounting formula and
its bounds against the all-rule evaluator `Tree.EvalC`.

Not proved here. This is a cost refinement of application, not a new graded
PCA interface. Copy and erase volumes in the comparison are strict-derivation
quantities; no identification with the separate skipping evaluator's volumes
or with labelled multiplicities in arbitrary schedules is asserted.
-/
import TreeCalculus.AsmGenNetApp
import TreeCalculus.IxTreeCostAll

namespace TreeCalculus.AsmGen.Net

/-- Partial application indexed by the exact number of net interactions.
`Output` already implies normality, so no separate normality field is needed. -/
def netAppC (f x v : Tree) (n : Nat) : Prop :=
  ∃ G, Ix.Steps Ix.TC.eagerTable (Ix.TC.compile f x) n G ∧ Ix.TC.Output G v

/-- Actual finishing-run lengths agree exactly with the strict cost semantics. -/
theorem netAppC_iff_evalNet (f x v : Tree) (n : Nat) :
    netAppC f x v n ↔ Ix.TC.Cost.EvalNet f x v n := by
  constructor
  · rintro ⟨G, hs, ho⟩
    obtain ⟨k, hk⟩ := Ix.TC.Cost.eval_has_cost (Ix.TC.Adequate.adequate hs ho)
    have hnk : n = k := hk.every_finishing_run hs (Ix.TC.output_normal ho)
    exact hnk.symm ▸ hk
  · intro h
    exact h.sound

/-- Erasing the cost recovers the PCA's application relation. -/
theorem netApp_iff_exists_cost (f x v : Tree) : netApp f x v ↔ ∃ n, netAppC f x v n := by
  constructor
  · rintro ⟨n, G, hs, _, ho⟩
    exact ⟨n, G, hs, ho⟩
  · rintro ⟨n, G, hs, ho⟩
    exact ⟨n, G, hs, Ix.TC.output_normal ho, ho⟩

/-- Result and interaction count are both independent of the finishing run. -/
theorem netAppC_det {f x v w : Tree} {n k : Nat}
    (h : netAppC f x v n) (g : netAppC f x w k) : v = w ∧ n = k :=
  Ix.TC.Cost.EvalNet.det ((netAppC_iff_evalNet _ _ _ _).mp h)
    ((netAppC_iff_evalNet _ _ _ _).mp g)

/-- Exact formula and linear bounds against EvalC, with strict constructor volumes. -/
theorem netAppC_comparison_evalC {f x v : Tree} {n r : Nat}
    (h : netAppC f x v n) (hc : Tree.EvalC f x v r) :
    ∃ d t c e, Ix.TC.Cost.Charges f x v r d t c e ∧ n = r + d + t + c + e ∧
      r + c + e ≤ n ∧ n ≤ 3 * r + c + e :=
  Ix.TC.Cost.comparison_evalC ((netAppC_iff_evalNet _ _ _ _).mp h) hc

end TreeCalculus.AsmGen.Net
