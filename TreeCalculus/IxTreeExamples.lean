/-
# Concrete finishing applications of the eager table

**`leaf_leaf_finishes`** and **`stem_leaf_finishes`** construct actual one-step
runs of compiled inputs, with exact constructor-region support and zero loops.
These exercise both constructor-building rules, readback, absence of garbage,
and the schedule-independent finishing-run consequences. All finite checks
are kernel decisions over the concrete graphs.

Not proved here. These are two concrete applications, not proofs of the leaf
and stem rules for arbitrary input trees or general eager soundness.
-/
import TreeCalculus.IxTreeSound
import TreeCalculus.IxTreeSupport

namespace TreeCalculus.Ix.TC
namespace Examples

/-- The created stem in the leaf/leaf computation. -/
def leafLeafResult : Net treeSig := fire (compile .leaf .leaf) ruleAL (.base 0) (.base 1)

theorem leafLeaf_step : Step eagerTable (compile .leaf .leaf) leafLeafResult :=
  .fire (by decide) (by decide) (by decide) (by decide) (.inl (by decide))

theorem leafLeaf_support (a : Name) : (leafLeafResult.agents a).isSome ↔
    a ∈ [.made (.base 0) (.base 1) 0, .base 2] := by
  have h := fire_support_exact (compile_wf .leaf .leaf) (compile_agents .leaf .leaf)
    (r := ruleAL) (a := .base 0) (b := .base 1) (by decide) a
  have hp : (nextSupport (.base 0 :: (ofTreeNames .leaf 1 ++
      ofTreeNames .leaf (1 + (ofTree .leaf).kinds.length))) ruleAL (.base 0) (.base 1)).Perm
      [.made (.base 0) (.base 1) 0, .base 2] := by decide
  exact h.trans hp.mem_iff

theorem leafLeaf_output : Output leafLeafResult (.stem .leaf) := by
  refine ⟨[.made (.base 0) (.base 1) 0, .base 2], ⟨?_, by decide, ?_⟩,
    leafLeaf_support, by decide⟩
  · exact .stem (by decide) (by decide) (.leaf (by decide) (by decide))
  · intro a _
    simp [Port.owner]

/-- A genuine finishing run for `Tree.Eval.leaf leaf`, with no garbage. -/
theorem leaf_leaf_finishes :
    Steps eagerTable (compile .leaf .leaf) 1 leafLeafResult ∧
      Normal eagerTable leafLeafResult ∧ Output leafLeafResult (.stem .leaf) ∧
      readback leafLeafResult 2 (.free 0) = some (.stem .leaf) :=
  ⟨.step leafLeaf_step (.refl _), output_normal leafLeaf_output, leafLeaf_output,
    output_readback leafLeaf_output 2 (by decide)⟩

/-- The created fork in the stem-leaf/leaf computation. -/
def stemLeafResult : Net treeSig :=
  fire (compile (.stem .leaf) .leaf) ruleAS (.base 0) (.base 1)

theorem stemLeaf_step : Step eagerTable (compile (.stem .leaf) .leaf) stemLeafResult :=
  .fire (by decide) (by decide) (by decide) (by decide) (.inl (by decide))

theorem stemLeaf_support (a : Name) : (stemLeafResult.agents a).isSome ↔
    a ∈ [.made (.base 0) (.base 1) 0, .base 2, .base 3] := by
  have h := fire_support_exact (compile_wf (.stem .leaf) .leaf)
    (compile_agents (.stem .leaf) .leaf)
    (r := ruleAS) (a := .base 0) (b := .base 1) (by decide) a
  have hp : (nextSupport (.base 0 :: (ofTreeNames (.stem .leaf) 1 ++
      ofTreeNames .leaf (1 + (ofTree (.stem .leaf)).kinds.length))) ruleAS (.base 0) (.base 1)).Perm
      [.made (.base 0) (.base 1) 0, .base 2, .base 3] := by decide
  exact h.trans hp.mem_iff

theorem stemLeaf_output : Output stemLeafResult (.fork .leaf .leaf) := by
  refine ⟨[.made (.base 0) (.base 1) 0, .base 2, .base 3], ⟨?_, by decide, ?_⟩,
    stemLeaf_support, by decide⟩
  · exact .fork (by decide) (by decide) (.leaf (by decide) (by decide))
      (.leaf (by decide) (by decide))
  · intro a _
    simp [Port.owner]

/-- A genuine finishing run for `Tree.Eval.stem leaf leaf`, with no garbage. -/
theorem stem_leaf_finishes :
    Steps eagerTable (compile (.stem .leaf) .leaf) 1 stemLeafResult ∧
      Normal eagerTable stemLeafResult ∧ Output stemLeafResult (.fork .leaf .leaf) ∧
      readback stemLeafResult 2 (.free 0) = some (.fork .leaf .leaf) :=
  ⟨.step stemLeaf_step (.refl _), output_normal stemLeaf_output, stemLeaf_output,
    output_readback stemLeaf_output 2 (by decide)⟩

end Examples
end TreeCalculus.Ix.TC
