/-
# Exact eager tree-calculus interaction counts

**`EvalNet`** refines the seven strict evaluation rules by an explicit cost:
leaf/stem cost one; K costs two plus erased size; S costs two plus copied
size and three recursive costs; triage costs three plus both erased arm
sizes and the selected recursive costs. **`EvalNet.applyAtN`** realizes this
cost in every well-formed local context. **`EvalNet.every_finishing_run`**
identifies every finishing compiled run with this explicit cost.

Not proved here. Adequacy and lazy evaluation are separate. Contextual
counts below concern isolated local evaluation phases, not arbitrary steps
performed by an independently reducing surrounding context.
-/
import TreeCalculus.IxTreeCostK
import TreeCalculus.IxTreeCostS
import TreeCalculus.IxTreeCostSelectLeaf
import TreeCalculus.IxTreeCostSelectStem
import TreeCalculus.IxTreeCostSelectFork
import TreeCalculus.IxTreeTerms

namespace TreeCalculus.Ix.TC.Cost

/-- Strict application indexed by its exact eager interaction cost. -/
inductive EvalNet : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalNet .leaf z (.stem z) 1
  | stem (u z) : EvalNet (.stem u) z (.fork u z) 1
  | k (y z) : EvalNet (.fork .leaf y) z y (2 + treeSize z)
  | s {x y z xz yz r n₁ n₂ n₃} :
      EvalNet x z xz n₁ → EvalNet y z yz n₂ → EvalNet xz yz r n₃ →
      EvalNet (.fork (.stem x) y) z r (2 + treeSize z + n₁ + n₂ + n₃)
  | tleaf (w x y) : EvalNet (.fork (.fork w x) y) .leaf w (3 + treeSize x + treeSize y)
  | tstem {w x y u r n} : EvalNet x u r n →
      EvalNet (.fork (.fork w x) y) (.stem u) r (3 + treeSize w + treeSize y + n)
  | tfork {w x y u v yu r n₁ n₂} : EvalNet y u yu n₁ → EvalNet yu v r n₂ →
      EvalNet (.fork (.fork w x) y) (.fork u v) r (3 + treeSize w + treeSize x + n₁ + n₂)

/-- Erasing the cost index recovers strict evaluation. -/
theorem EvalNet.eval {f x v : Tree} {n : Nat} (h : EvalNet f x v n) : Tree.Eval f x v := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih₁ ih₂ ih₃ => exact .s ih₁ ih₂ ih₃
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih₁ ih₂ => exact .tfork ih₁ ih₂

/-- Every strict evaluation has an explicit recursively specified interaction cost. -/
theorem eval_has_cost {f x v : Tree} (h : Tree.Eval f x v) : ∃ n, EvalNet f x v n := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | s _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    obtain ⟨_, h₃⟩ := ih₃
    exact ⟨_, .s h₁ h₂ h₃⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .tstem h⟩
  | tfork _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, .tfork h₁ h₂⟩

/-- The explicit evaluation cost is realized locally, with exact support replacement. -/
theorem EvalNet.applyAtN {f x v : Tree} {n : Nat} (h : EvalNet f x v n) :
    ApplyAtN f x v n := by
  induction h with
  | leaf z =>
    intro N a fs xs q hw ha hf hx hn hq hout
    exact apply_leaf_local N a z fs xs q hw ha hf hx hn hq hout
  | stem u z =>
    intro N a fs xs q hw ha hf hx hn hq hout
    exact apply_stem_local N a u z fs xs q hw ha hf hx hn hq hout
  | k y z =>
    simpa only [← Nat.add_assoc] using apply_k_local_n y z
  | s _ _ _ ih₁ ih₂ ih₃ =>
    simpa only [Nat.zero_add, ← Nat.add_assoc] using
      apply_fork_of_triage_n (triage_s_of_n ih₁ ih₂ ih₃)
  | tleaf w x y =>
    simpa only [Nat.add_zero, ← Nat.add_assoc] using
      apply_fork_of_triage_n (triage_fork_of_selection_n (selection_leaf_local_n w x y))
  | tstem _ ih =>
    simpa only [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc] using
      apply_fork_of_triage_n (triage_fork_of_selection_n (selection_stem_local_n ih))
  | tfork _ _ ih₁ ih₂ =>
    simpa only [Nat.zero_add, Nat.add_zero, ← Nat.add_assoc] using
      apply_fork_of_triage_n (triage_fork_of_selection_n (selection_fork_local_n ih₁ ih₂))

/-- A compiled application finishes in precisely its recursively specified cost. -/
theorem EvalNet.sound {f x v : Tree} {n : Nat} (h : EvalNet f x v n) :
    ∃ G, Steps eagerTable (compile f x) n G ∧ Output G v := by
  obtain ⟨hf, hx, hn⟩ := compile_regions f x
  obtain ⟨G, vs, hs, hr, hc⟩ := h.applyAtN (compile f x) (.base 0) _ _ (.free 0)
    (compile_wf f x) (compile_application f x) hf hx hn (compile_result_wire f x)
    (by intro c _; simp [Port.owner])
  exact ⟨G, hs, output_of_exact_replacement (compile_agents f x) hr hc rfl⟩

/-- Any finishing schedule has the explicit evaluation cost, without a readback premise. -/
theorem EvalNet.every_finishing_run {f x v : Tree} {n : Nat} (h : EvalNet f x v n)
    {k : Nat} {G : Net treeSig} (hs : Steps eagerTable (compile f x) k G)
    (hn : Normal eagerTable G) : k = n := by
  obtain ⟨H, ht, ho⟩ := h.sound
  exact (eager_unique (compile_wf f x) ht (output_normal ho) hs hn).1

/-- Strict evaluation fixes the length of every finishing run by the seven-rule recursion. -/
theorem exact_cost {f x v : Tree} (h : Tree.Eval f x v) :
    ∃ n, EvalNet f x v n ∧ ∀ k G,
      Steps eagerTable (compile f x) k G → Normal eagerTable G → k = n := by
  obtain ⟨n, hc⟩ := eval_has_cost h
  exact ⟨n, hc, fun _ _ hs hn => hc.every_finishing_run hs hn⟩

/-- The explicit interaction cost and result are unique for fixed inputs. -/
theorem EvalNet.det {f x v w : Tree} {n k : Nat} (h : EvalNet f x v n)
    (g : EvalNet f x w k) : v = w ∧ n = k := by
  obtain ⟨G, hs, ho⟩ := g.sound
  exact ⟨h.eval.det g.eval, (h.every_finishing_run hs (output_normal ho)).symm⟩

end TreeCalculus.Ix.TC.Cost
