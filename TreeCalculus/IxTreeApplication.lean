/-
# Local simulation of every tree-calculus evaluation rule

**`eval_apply_local`** proves the context-general application contract by
induction on `Tree.Eval`. Leaf and stem build constructors; K erases its
argument; S copies its argument and performs three recursive applications;
triage erases untaken arms and performs the selected recursive applications.
Every case includes exact local support, framing, freshness, and unchanged loops.

Not proved here. This local theorem does not claim global normality in an
arbitrary reducing context. Compiled finishing results and their schedule
consequences are assembled in `IxTreeEager`; adequacy remains separate.
-/
import TreeCalculus.IxTreeK
import TreeCalculus.IxTreeS
import TreeCalculus.IxTreeSelectLeaf
import TreeCalculus.IxTreeSelectStem
import TreeCalculus.IxTreeSelectFork

namespace TreeCalculus.Ix.TC

/-- Every strict tree evaluation is simulated locally, with arbitrary names
and context, and with no retained garbage or newly introduced scalar loops. -/
theorem eval_apply_local {f x v : Tree} (he : Tree.Eval f x v) : ApplyAt f x v := by
  induction he with
  | leaf z =>
    intro N a fs xs q hw ha hf hx hn hq hout
    obtain ⟨G, vs, hs, hr, hc⟩ := apply_leaf_local N a z fs xs q hw ha hf hx hn hq hout
    exact ⟨1, G, vs, hs, hr, hc⟩
  | stem u z =>
    intro N a fs xs q hw ha hf hx hn hq hout
    obtain ⟨G, vs, hs, hr, hc⟩ := apply_stem_local N a u z fs xs q hw ha hf hx hn hq hout
    exact ⟨1, G, vs, hs, hr, hc⟩
  | k y z => exact apply_k_local y z
  | s _ _ _ ih₁ ih₂ ih₃ =>
    exact apply_fork_of_triage (triage_s_of ih₁ ih₂ ih₃)
  | tleaf w x y =>
    exact apply_fork_of_triage (triage_fork_of_selection (selection_leaf_local w x y))
  | tstem _ ih =>
    exact apply_fork_of_triage (triage_fork_of_selection (selection_stem_local ih))
  | tfork _ _ ih₁ ih₂ =>
    exact apply_fork_of_triage (triage_fork_of_selection (selection_fork_local ih₁ ih₂))

end TreeCalculus.Ix.TC
