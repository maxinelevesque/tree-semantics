/-
# Reversible-trace comparison on runs without skipped S branches

**`evalT_cost_of_skipFree`** proves that a reversible evaluation with no
`sk` constructor has exactly constructor-build count plus `burn`, `cvol`
and `evol` interactions. **`skip_example`** gives a strict cost of eleven
against a reversible trace cost of ten, proving that this formula cannot
be extended to all traces unchanged.

Not proved here. A general structural correction for skipped branches is
not derived. Such branches require strict evaluations of the discarded
applications, which are absent from `EvalT` and can diverge. The comparison
is about the existing evaluator trace, not a labelled net ledger simulation.
-/
import TreeCalculus.IxTreeCostCompare
import TreeCalculus.Reversible

namespace TreeCalculus.Ix.TC.Cost

/-- Leaf/stem applications omitted from the reversible consumed-node ledger. -/
def constructorBuilds : Tree.Rev.Trace → Nat
  | .leaf | .stem => 1
  | .k _ | .tl _ _ => 0
  | .s _ a b c => constructorBuilds a + constructorBuilds b + constructorBuilds c
  | .sk _ _ a => constructorBuilds a
  | .ts _ _ a => constructorBuilds a
  | .tf _ _ a b => constructorBuilds a + constructorBuilds b

/-- The reversible trace contains no early-return S clause. -/
def SkipFree : Tree.Rev.Trace → Prop
  | .leaf | .stem | .k _ | .tl _ _ => True
  | .s _ a b c => SkipFree a ∧ SkipFree b ∧ SkipFree c
  | .sk _ _ _ => False
  | .ts _ _ a => SkipFree a
  | .tf _ _ a b => SkipFree a ∧ SkipFree b

/-- Candidate trace cost, exact on the no-skipping fragment. -/
def traceCost (τ : Tree.Rev.Trace) : Nat :=
  constructorBuilds τ + τ.burn + τ.cvol + τ.evol

/-- Without the early-return S clause, the existing trace volumes give exact cost. -/
theorem evalT_cost_of_skipFree {f x v : Tree} {τ : Tree.Rev.Trace}
    (h : Tree.Rev.EvalT f x v τ) : SkipFree τ → EvalNet f x v (traceCost τ) := by
  induction h with
  | leaf z => intro _; exact .leaf z
  | stem u z => intro _; exact .stem u z
  | k y z =>
    intro _
    exact (EvalNet.k y z).cast (by simp only [traceCost, constructorBuilds,
      Tree.Rev.Trace.burn, Tree.Rev.Trace.cvol, Tree.Rev.Trace.evol, treeSize_eq_size] <;> omega)
  | sk _ _ => intro hs; exact False.elim hs
  | s _ _ _ _ ih₁ ih₂ ih₃ =>
    intro hs
    exact (EvalNet.s (ih₁ hs.1) (ih₂ hs.2.1) (ih₃ hs.2.2)).cast (by
      simp only [traceCost, constructorBuilds, Tree.Rev.Trace.burn,
        Tree.Rev.Trace.cvol, Tree.Rev.Trace.evol, treeSize_eq_size] <;> omega)
  | tl w x y =>
    intro _
    exact (EvalNet.tleaf w x y).cast (by simp only [traceCost, constructorBuilds,
      Tree.Rev.Trace.burn, Tree.Rev.Trace.cvol, Tree.Rev.Trace.evol, treeSize_eq_size] <;> omega)
  | ts _ ih =>
    intro hs
    exact (EvalNet.tstem (ih hs)).cast (by simp only [traceCost, constructorBuilds,
      Tree.Rev.Trace.burn, Tree.Rev.Trace.cvol, Tree.Rev.Trace.evol, treeSize_eq_size] <;> omega)
  | tf _ _ ih₁ ih₂ =>
    intro hs
    exact (EvalNet.tfork (ih₁ hs.1) (ih₂ hs.2)).cast (by simp only [traceCost, constructorBuilds,
      Tree.Rev.Trace.burn, Tree.Rev.Trace.cvol, Tree.Rev.Trace.evol, treeSize_eq_size] <;> omega)

/-- The trace formula is the length of every finishing net run on this fragment. -/
theorem evalT_every_finishing_run {f x v : Tree} {τ : Tree.Rev.Trace}
    (h : Tree.Rev.EvalT f x v τ) (hf : SkipFree τ)
    {n : Nat} {G : Net treeSig} (hs : Steps eagerTable (compile f x) n G)
    (hn : Normal eagerTable G) : n = traceCost τ :=
  (evalT_cost_of_skipFree h hf).every_finishing_run hs hn

/-- General comparison through the trace's dispatch count, with strict quantities
and the nonnegative shortcut gap rather than an identification of trace volumes. -/
theorem comparison_evalT {f x v : Tree} {n : Nat} {τ : Tree.Rev.Trace}
    (h : EvalNet f x v n) (ht : Tree.Rev.EvalT f x v τ) :
    ∃ r d t c e gap, Charges f x v r d t c e ∧ d = τ.dcount + gap ∧
      n = τ.dcount + gap + r + t + c + e :=
  comparison_evalDisp h ht.evalDisp

/-- S with a first branch returning K and a second branch that builds a stem. -/
def skipProgram : Tree :=
  .fork (.stem (.fork .leaf (.fork .leaf .leaf))) .leaf

/-- The reversible evaluator omits the second branch and its constructor build. -/
def skipTrace : Tree.Rev.Trace := .sk .leaf .leaf (.k .leaf)

/-- A concrete skipped branch makes the unrestricted trace-cost identification false. -/
theorem skip_example :
    EvalNet skipProgram .leaf .leaf 11 ∧
    Tree.Rev.EvalT skipProgram .leaf .leaf skipTrace ∧ traceCost skipTrace = 10 := by
  refine ⟨?_, .sk (.k _ _), rfl⟩
  exact (EvalNet.s (.k (.fork .leaf .leaf) .leaf) (.leaf .leaf)
    (.k .leaf (.stem .leaf))).cast (by decide)

/-- Every finishing run in the example differs from the reversible trace formula. -/
theorem skip_every_finishing_run {n : Nat} {G : Net treeSig}
    (hs : Steps eagerTable (compile skipProgram .leaf) n G) (hn : Normal eagerTable G) :
    n = 11 ∧ n ≠ traceCost skipTrace := by
  have h := skip_example.1.every_finishing_run hs hn
  exact ⟨h, by rw [skip_example.2.2]; omega⟩

/-- The W2 review example, now with checked strict counts and reversible volumes.
The strict tuple is (copy volume 1, erase volume 3, dispatch burn 8);
the reversible tuple is (1, 5, 6). -/
theorem volume_mismatch_example :
    let f : Tree := .fork (.stem (.fork .leaf (.fork .leaf .leaf))) (.fork .leaf .leaf)
    let τ : Tree.Rev.Trace := .sk (.fork .leaf .leaf) .leaf (.k .leaf)
    Charges f .leaf .leaf 4 4 0 1 3 ∧
      Tree.Rev.EvalT f .leaf .leaf τ ∧
      τ.cvol = 1 ∧ τ.evol = 5 ∧ τ.burn = 6 := by
  refine ⟨?_, .sk (.k _ _), rfl, rfl, rfl⟩
  exact .s (.k (.fork .leaf .leaf) .leaf) (.k .leaf .leaf) (.k .leaf .leaf)

end TreeCalculus.Ix.TC.Cost
