/-
# One all-n family: compact admission, branching expansion and real execution

Two fixed checked seeds produce different safe actions under the fixed,
nonconstant `r15DagGoal`. The first branch chooses between them. Each subsequent
stored branch cites the preceding root twice. The compact wire contains the
seed proofs once, unary addresses, the root and its actual request; it contains
no expanded endpoint. Both references are chronologically valid at every level.

`gdpFamily_wire_polynomial` charges the entire canonical wire. The recursively
expanded root is related to these same nodes by `r15DagGraphExpansion`, and
its actual tree syntax grows by a factor of three per level. Execution follows
one path and pays the selected seed separately. The agent stays nonconstant
as the Boolean parameter varies, for every depth n.

Not proved here. Expanded syntax is not a runtime lower bound. This module
leaves validation steps as a separately paid actual count; a numerical bound
on that compiled validation is a subsequent refinement. No persistent state
or proof search is introduced.
-/
import TreeCalculus.GatDagPushExamples

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem gdpValid_append (P : GtiSch) (G : Tree) (xs ys : List r15DagCallNode)
    (start : Nat) :
    r15DagGraphValidFrom P G start (xs ++ ys) ↔
      r15DagGraphValidFrom P G start xs ∧
        r15DagGraphValidFrom P G (start + xs.length) ys := by
  induction xs generalizing start with
  | nil => simp [r15DagGraphValidFrom]
  | cons node xs ih =>
    have he : start + 1 + xs.length = start + (xs.length + 1) := by omega
    simp only [List.cons_append, List.length_cons, r15DagGraphValidFrom, ih, he, and_assoc]

/-- Paths survive adding later nodes; no earlier address changes identity. -/
theorem gdpPath_append {ns : List r15DagCallNode} {i d l w : Nat} {q : r15DagCall}
    (h : r15DagGraphPath ns i q d l w) (suffix : List r15DagCallNode) :
    r15DagGraphPath (ns ++ suffix) i q d l w := by
  induction h with
  | seed hn =>
    exact .seed ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn)
  | forward hn _ ih =>
    exact .forward ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn) ih
  | left hn _ ih =>
    exact .left ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn) ih
  | right hn _ ih =>
    exact .right ((r15DagGraphLookup_append _ _ _ (r15DagLookup_range hn)).trans hn) ih

def gdpFamilyNodes (b : Bool) : Nat → List r15DagCallNode
  | 0 => r15DagTwoActions ++ [.branch 0 1 b]
  | n + 1 => gdpFamilyNodes b n ++ [.branch (n + 2) (n + 2) b]

def gdpFamilyRootNode (b : Bool) : Nat → r15DagCallNode
  | 0 => .branch 0 1 b
  | n + 1 => .branch (n + 2) (n + 2) b

def gdpFamilyGraph (b : Bool) (n : Nat) : gdpGraph := ⟨gdpFamilyNodes b n, n + 2⟩

def gdpFamilyRequest (b : Bool) (n : Nat) : gdpRequest := ⟨n + 2, gtBool b⟩

def gdpFamilyWire (b : Bool) (n : Nat) : Tree :=
  gdpWire r15DagGoal (gdpFamilyGraph b n) (gdpFamilyRequest b n)

theorem gdpFamily_length (b : Bool) (n : Nat) : (gdpFamilyNodes b n).length = n + 3 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gdpFamilyNodes, List.length_append, List.length_singleton, ih]

theorem gdpFamily_root_lookup (b : Bool) (n : Nat) :
    r15DagLookup (gdpFamilyNodes b n) (n + 2) = some (gdpFamilyRootNode b n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := r15DagGraphLookup_boundary (gdpFamilyNodes b n)
      (.branch (n + 2) (n + 2) b) []
    simpa [gdpFamilyNodes, gdpFamilyRootNode, gdpFamily_length, Nat.add_assoc] using h

theorem gdpFamily_root_input (b : Bool) (n : Nat) :
    r15DagGraphInput (gdpFamilyRootNode b n) = gtBool b := by
  cases n <;> rfl

theorem gdpFamily_valid (P : GtiSch) (b : Bool) (n : Nat) :
    r15DagGraphValidFrom P r15DagGoal 0 (gdpFamilyNodes b n) := by
  induction n with
  | zero => exact gdpExample_valid P b
  | succ n ih =>
    apply (gdpValid_append P r15DagGoal _ _ 0).2
    refine ⟨ih, ?_⟩
    simp only [gdpFamily_length, Nat.zero_add, r15DagGraphValidFrom, r15DagGraphNodeOK]
    exact ⟨⟨by omega, by omega⟩, True.intro⟩

/-- All n use the real canonical wire and root/input contract. -/
theorem gdpFamily_accepted (P : GtiSch) (b : Bool) (n : Nat) :
    gdpAccepted P r15DagGoal (gdpFamilyWire b n) :=
  ⟨gdpFamilyGraph b n, gdpFamilyRequest b n, gdpFamilyRootNode b n,
    rfl, gdpFamily_valid P b n, rfl, gdpFamily_root_lookup b n, gdpFamily_root_input b n⟩

theorem gdpFamily_admitted (P : GtiSch) (b : Bool) (n : Nat) :
    Tree.Eval (gdpCheckT P.Ax r15DagGoal) (gdpFamilyWire b n) Tree.tt :=
  (gdpCheck_accept_iff P r15DagGoal _).2 (gdpFamily_accepted P b n)

theorem gdpFamily_routed (P : GtiSch) (b : Bool) (n : Nat) :
    Tree.Eval (gdpRouteT P.Ax r15DagGoal) (gdpFamilyWire b n)
      (.stem (gdpRouted (gdpFamilyGraph b n))) := by
  have h := gdpRoute_eval P.Ax r15DagGoal (gdpFamilyWire b n)
  unfold gdpFamilyWire at h
  rw [gdpRoute_accept (gdpFamily_accepted P b n)] at h
  exact h

def gdpFamilyAction (b : Bool) : Tree := if b then .leaf else .stem .leaf

theorem gdpFamily_action_safe (b : Bool) :
    Tree.Eval r15DagGoal (gdpFamilyAction b) Tree.tt := by
  cases b with
  | false => exact (r15DagGoal_stem .leaf).eval
  | true => exact r15DagGoal_leaf.eval

def gdpFamilySeed (b : Bool) : r15DagCall :=
  if b then ((.fork .leaf .leaf), .leaf) else ((.fork .leaf (.stem .leaf)), .leaf)

def gdpFamilyBranchWork (b : Bool) : Nat := if b then 14 else 13

def gdpFamilyLookup (b : Bool) : Nat → Nat
  | 0 => if b then 4 else 5
  | n + 1 => gdpFamilyLookup b n + (n + 4)

def gdpFamilyWrappers (b : Bool) : Nat → Nat
  | 0 => gdpFamilyBranchWork b
  | n + 1 => gdpFamilyWrappers b n + gdpFamilyBranchWork b

theorem gdpFamily_seed_run (b : Bool) :
    Tree.EvalC (gdpFamilySeed b).1 (gdpFamilySeed b).2 (gdpFamilyAction b) 1 := by
  cases b with
  | false => exact Tree.EvalC.k (.stem .leaf) .leaf
  | true => exact Tree.EvalC.k .leaf .leaf

/-- This recurrence follows one selected address at each branching level. -/
theorem gdpFamily_path (b : Bool) (n : Nat) :
    r15DagGraphPath (gdpFamilyNodes b n) (n + 2) (gdpFamilySeed b)
      (n + 2) (gdpFamilyLookup b n) (gdpFamilyWrappers b n) := by
  induction n with
  | zero =>
    cases b with
    | false => exact .right rfl (.seed rfl)
    | true => exact .left rfl (.seed rfl)
  | succ n ih =>
    have hp := gdpPath_append ih [.branch (n + 2) (n + 2) b]
    have hn := gdpFamily_root_lookup b (n + 1)
    cases b with
    | false =>
      simpa [gdpFamilyLookup, gdpFamilyWrappers, gdpFamilyBranchWork, Nat.add_assoc]
        using (r15DagGraphPath.right hn hp)
    | true =>
      simpa [gdpFamilyLookup, gdpFamilyWrappers, gdpFamilyBranchWork, Nat.add_assoc]
        using (r15DagGraphPath.left hn hp)

theorem gdpFamily_lookup_polynomial (b : Bool) (n : Nat) :
    gdpFamilyLookup b n ≤ (n + 2) * (n + 3) := by
  simpa only [gdpFamily_length] using r15DagGraphPath_lookup_bound (gdpFamily_path b n)

/-- Actual compiled interpreter work; seed execution costs one actual EvalC rule. -/
def gdpFamilyNavigationBound (n : Nat) : Nat :=
  500 * (100 * ((n + 2) * (n + 3)) + 500 * (n + 2)) + 32

theorem gdpFamily_agent_counted (P : GtiSch) (d : Tree) (b : Bool) (n : Nat) :
    ∃ validationSteps executionSteps,
      Tree.EvalC (gdpRouteT P.Ax r15DagGoal) (gdpFamilyWire b n)
        (.stem (gdpRouted (gdpFamilyGraph b n))) validationSteps ∧
      Tree.EvalC r15DagInterpreterT (gdpRouted (gdpFamilyGraph b n))
        (gdpFamilyAction b) executionSteps ∧
      Tree.EvalC (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n) (gdpFamilyAction b)
        (validationSteps + executionSteps + 3) ∧
      executionSteps ≤ gdpFamilyNavigationBound n := by
  obtain ⟨v, e, hv, he, ha, hb⟩ := gdpAgent_accept_counted (d := d)
    (gdpFamily_accepted P b n) (gdpFamily_path b n)
    (by simp [gdpFamilyGraph]) (gdpFamily_seed_run b)
  refine ⟨v, e, hv, he, ha, ?_⟩
  have hl := gdpFamily_lookup_polynomial b n
  have h100 := Nat.mul_le_mul_left 100 hl
  have h500 := Nat.mul_le_mul_left 500 (Nat.add_le_add_right h100 (500 * (n + 2)))
  unfold gdpFamilyNavigationBound
  omega

theorem gdpFamily_agent_run (P : GtiSch) (d : Tree) (b : Bool) (n : Nat) :
    ∃ steps, Tree.EvalC (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n)
      (gdpFamilyAction b) steps := by
  obtain ⟨v, e, _, _, ha, _⟩ := gdpFamily_agent_counted P d b n
  exact ⟨v + e + 3, ha⟩

/-- One fixed receiver remains nonconstant at every family depth. -/
theorem gdpFamily_nonconstant (P : GtiSch) (d : Tree) (n : Nat) :
    Tree.Eval (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire true n) .leaf ∧
    Tree.Eval (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire false n) (.stem .leaf) :=
  ⟨(gdpFamily_agent_run P d true n).choose_spec.eval,
    (gdpFamily_agent_run P d false n).choose_spec.eval⟩

theorem gdpFamily_concrete_nonconstant (n : Nat) :
    Tree.Eval (gdpAgent gtiS1.Ax r15DagGoal .leaf) (gdpFamilyWire true n) .leaf ∧
    Tree.Eval (gdpAgent gtiS1.Ax r15DagGoal .leaf) (gdpFamilyWire false n) (.stem .leaf) :=
  gdpFamily_nonconstant gtiS1 .leaf n

/-- The *fully expanded* root is a specification, never part of the wire. -/
def gdpFamilyExpanded (b : Bool) : Nat → r15DagCall
  | 0 => r15DagBranchCall ((.fork .leaf .leaf), .leaf)
      ((.fork .leaf (.stem .leaf)), .leaf) b
  | n + 1 => r15DagBranchCall (gdpFamilyExpanded b n) (gdpFamilyExpanded b n) b

theorem gdpFamily_expansion (b : Bool) (n : Nat) :
    r15DagGraphExpansion (gdpFamilyNodes b n) (n + 2) (gdpFamilyExpanded b n) := by
  induction n with
  | zero => exact .branch rfl (.seed rfl) (.seed rfl)
  | succ n ih =>
    have hp := r15DagGraphExpansion_append ih [.branch (n + 2) (n + 2) b]
    exact .branch (gdpFamily_root_lookup b (n + 1)) hp hp

theorem gdpFamily_expanded_size_succ (b : Bool) (n : Nat) :
    (r15DagCallCode (gdpFamilyExpanded b (n + 1))).size =
      3 * (r15DagCallCode (gdpFamilyExpanded b n)).size +
        gtlCall.size + (gtBool b).size + 13 := by
  change (r15DagBranch (gdpFamilyExpanded b n) (gdpFamilyExpanded b n)).size +
    (gtBool b).size + 1 = _
  rw [r15DagBranch_size]
  omega

theorem gdpTree_size_positive (t : Tree) : 1 ≤ t.size := by
  cases t <;> simp only [Tree.size] <;> omega

/-- Exponential physical tree syntax, not merely an abstract unfolded-node counter. -/
theorem gdpFamily_expanded_exponential (b : Bool) (n : Nat) :
    3 ^ n ≤ (r15DagCallCode (gdpFamilyExpanded b n)).size := by
  induction n with
  | zero => simpa only [Nat.pow_zero] using
      (gdpTree_size_positive (r15DagCallCode (gdpFamilyExpanded b 0)))
  | succ n ih =>
    rw [Nat.pow_succ, gdpFamily_expanded_size_succ]
    have hm := Nat.mul_le_mul_left 3 ih
    omega

/-- Even the expanded program executes just the selected arm in this family. -/
theorem gdpFamily_expanded_run (b : Bool) (n : Nat) :
    Tree.EvalC (gdpFamilyExpanded b n).1 (gdpFamilyExpanded b n).2
      (gdpFamilyAction b) (1 + gdpFamilyWrappers b n) := by
  induction n with
  | zero =>
    cases b with
    | false => exact (r15DagBranch_ff (left := ((.fork .leaf .leaf), .leaf))
        (Tree.EvalC.k (.stem .leaf) .leaf)).cast (by decide)
    | true => exact (r15DagBranch_tt (right := ((.fork .leaf (.stem .leaf)), .leaf))
        (Tree.EvalC.k .leaf .leaf)).cast (by decide)
  | succ n ih =>
    cases b with
    | false =>
      exact (r15DagBranch_ff (left := gdpFamilyExpanded false n) ih).cast
        (by simp [gdpFamilyWrappers, gdpFamilyBranchWork, Nat.add_assoc])
    | true =>
      exact (r15DagBranch_tt (right := gdpFamilyExpanded true n) ih).cast
        (by simp [gdpFamilyWrappers, gdpFamilyBranchWork, Nat.add_assoc])

theorem gdpFamily_agent_expanded_exact (P : GtiSch) (d : Tree) (b : Bool) (n : Nat)
    (r : Tree) :
    Tree.Eval (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n) r ↔
      Tree.Eval (gdpFamilyExpanded b n).1 (gdpFamilyExpanded b n).2 r := by
  obtain ⟨steps, ha⟩ := gdpFamily_agent_run P d b n
  have he := gdpFamily_expanded_run b n
  constructor
  · intro h
    have hr := Tree.Eval.det h ha.eval
    simpa only [hr] using he.eval
  · intro h
    have hr := Tree.Eval.det h he.eval
    simpa only [hr] using ha.eval

theorem gdpCodeList_snoc_size (ns : List r15DagCallNode) (node : r15DagCallNode) :
    (r15DagCallCodeList (ns ++ [node])).size =
      (r15DagCallCodeList ns).size + (r15DagCallNodeCode node).size + 1 := by
  induction ns with
  | nil => simp only [List.nil_append, r15DagCallCodeList, Tree.size]; omega
  | cons a ns ih => simp only [List.cons_append, r15DagCallCodeList, Tree.size, ih]; omega

theorem gdpBranch_node_size (i j : Nat) (b : Bool) :
    (r15DagCallNodeCode (.branch i j b)).size = i + j + (gtBool b).size + 8 := by
  simp only [r15DagCallNodeCode, Tree.size, r15DagIndex_size]
  omega

def gdpFamilySeedSize : Nat := (r15DagCallCodeList r15DagTwoActions).size

/-- Includes both actual fixed proof certificates, every list cell and every
unary reference. There is exactly one additional stored branch per level. -/
theorem gdpFamily_serialized_exact (b : Bool) (n : Nat) :
    (r15DagCallCodeList (gdpFamilyNodes b n)).size =
      n * n + ((gtBool b).size + 12) * n + gdpFamilySeedSize + 10 + (gtBool b).size := by
  induction n with
  | zero =>
    rw [gdpFamilyNodes, gdpCodeList_snoc_size, gdpBranch_node_size]
    unfold gdpFamilySeedSize
    omega
  | succ n ih =>
    rw [gdpFamilyNodes, gdpCodeList_snoc_size, gdpBranch_node_size, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem gdpFamily_wire_exact (b : Bool) (n : Nat) :
    (gdpFamilyWire b n).size = n * n + ((gtBool b).size + 14) * n +
      r15DagGoal.size + gdpFamilySeedSize + 20 + 2 * (gtBool b).size := by
  unfold gdpFamilyWire
  rw [gdpWire_size]
  simp only [gdpFamilyGraph, gdpFamilyRequest]
  rw [gdpFamily_serialized_exact]
  simp only [Nat.add_mul]
  omega

def gdpFamilyWireConstant : Nat := r15DagGoal.size + gdpFamilySeedSize + 24

theorem gdpBool_size_le_two (b : Bool) : (gtBool b).size ≤ 2 := by cases b <;> decide

/-- Full wire size is quadratic, including repeated root and request data. -/
theorem gdpFamily_wire_polynomial (b : Bool) (n : Nat) :
    (gdpFamilyWire b n).size ≤ n * n + 16 * n + gdpFamilyWireConstant := by
  rw [gdpFamily_wire_exact]
  have hb := gdpBool_size_le_two b
  have hm := Nat.mul_le_mul_right n (show (gtBool b).size + 14 ≤ 16 by omega)
  unfold gdpFamilyWireConstant
  omega

/-- One endpoint packages acceptance, the same-family representation separation,
and actual execution. Validation steps are paid but not bounded by an assumption. -/
theorem gdpFamily_endpoint (P : GtiSch) (d : Tree) (b : Bool) (n : Nat) :
    gdpAccepted P r15DagGoal (gdpFamilyWire b n) ∧
    Tree.Eval (gdpCheckT P.Ax r15DagGoal) (gdpFamilyWire b n) Tree.tt ∧
    (gdpFamilyWire b n).size ≤ n * n + 16 * n + gdpFamilyWireConstant ∧
    r15DagGraphExpansion (gdpFamilyNodes b n) (n + 2) (gdpFamilyExpanded b n) ∧
    3 ^ n ≤ (r15DagCallCode (gdpFamilyExpanded b n)).size ∧
    ∃ v e, Tree.EvalC (gdpRouteT P.Ax r15DagGoal) (gdpFamilyWire b n)
        (.stem (gdpRouted (gdpFamilyGraph b n))) v ∧
      Tree.EvalC r15DagInterpreterT (gdpRouted (gdpFamilyGraph b n)) (gdpFamilyAction b) e ∧
      Tree.EvalC (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n) (gdpFamilyAction b)
        (v + e + 3) ∧ e ≤ gdpFamilyNavigationBound n :=
  ⟨gdpFamily_accepted P b n, gdpFamily_admitted P b n, gdpFamily_wire_polynomial b n,
    gdpFamily_expansion b n, gdpFamily_expanded_exponential b n,
    gdpFamily_agent_counted P d b n⟩

end Gat
end TreeCalculus
