/-
# All-n changes of recursively shared stored procedures

Both versions use exactly the same public root/input at each depth. The seed
selection is changed by swapping the first branch's two earlier addresses;
every later node branches twice to the previous root with selector true.
The actual installer produces the retained code/evidence state, the fixed
kernel subsequently observes the changed action, and another checked update
can change back. Both versions remain nonconstant on public queries.

The entire stored state is polynomial, while the fully expanded syntax of
this same graph grows exponentially. Expansion is specification only, never
wire or state data, and is not a runtime lower bound.

Not proved here. The new installer/dispatcher have actual finite runs but no
new numerical polynomial for update histories. There is no checker replacement,
incremental seed recertification, proof search, allocation or peak-space bound.
-/
import TreeCalculus.GatDagPushPersistentExamples

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gdpChangeFamilyNodes (choice : Bool) : Nat → List r15DagCallNode
  | 0 => if choice then gdpBeforeGraph.nodes else gdpAfterGraph.nodes
  | n + 1 => gdpChangeFamilyNodes choice n ++ [.branch (n + 2) (n + 2) true]

def gdpChangeFamilyRootNode (choice : Bool) : Nat → r15DagCallNode
  | 0 => if choice then .branch 0 1 true else .branch 1 0 true
  | n + 1 => .branch (n + 2) (n + 2) true

def gdpChangeFamilyGraph (choice : Bool) (n : Nat) : gdpGraph :=
  ⟨gdpChangeFamilyNodes choice n, n + 2⟩

def gdpChangeFamilyRequest (n : Nat) : gdpRequest := ⟨n + 2, Tree.tt⟩

def gdpChangeFamilyWire (choice : Bool) (n : Nat) : Tree :=
  gdpWire r15DagGoal (gdpChangeFamilyGraph choice n) (gdpChangeFamilyRequest n)

def gdpChangeFamilyState (choice : Bool) (n : Nat) : Tree :=
  gdpStoredState r15DagGoal gdpChangeDefault
    (gdpChangeFamilyGraph choice n) (gdpChangeFamilyRequest n)

theorem gdpChangeFamily_length (choice : Bool) (n : Nat) :
    (gdpChangeFamilyNodes choice n).length = n + 3 := by
  induction n with
  | zero => cases choice <;> rfl
  | succ n ih =>
    simp only [gdpChangeFamilyNodes, List.length_append, List.length_singleton, ih]

theorem gdpChangeFamily_valid (P : GtiSch) (choice : Bool) (n : Nat) :
    r15DagGraphValidFrom P r15DagGoal 0 (gdpChangeFamilyNodes choice n) := by
  induction n with
  | zero =>
    cases choice with
    | false => exact gdpAfter_valid P
    | true => exact gdpExample_valid P true
  | succ n ih =>
    apply (gdpValid_append P r15DagGoal _ _ 0).2
    refine ⟨ih, ?_⟩
    simp only [gdpChangeFamily_length, Nat.zero_add, r15DagGraphValidFrom, r15DagGraphNodeOK]
    exact ⟨⟨by omega, by omega⟩, True.intro⟩

theorem gdpChangeFamily_lookup (choice : Bool) (n : Nat) :
    r15DagLookup (gdpChangeFamilyNodes choice n) (n + 2) =
      some (gdpChangeFamilyRootNode choice n) := by
  cases n with
  | zero => cases choice <;> rfl
  | succ n =>
    have h := r15DagGraphLookup_boundary (gdpChangeFamilyNodes choice n)
      (.branch (n + 2) (n + 2) true) []
    simpa [gdpChangeFamilyNodes, gdpChangeFamilyRootNode, gdpChangeFamily_length,
      Nat.add_assoc] using h

theorem gdpChangeFamily_input (choice : Bool) (n : Nat) :
    r15DagGraphInput (gdpChangeFamilyRootNode choice n) = Tree.tt := by
  cases n with
  | zero => cases choice <;> rfl
  | succ _ => rfl

theorem gdpChangeFamily_accepted (P : GtiSch) (choice : Bool) (n : Nat) :
    gdpAccepted P r15DagGoal (gdpChangeFamilyWire choice n) :=
  ⟨gdpChangeFamilyGraph choice n, gdpChangeFamilyRequest n, gdpChangeFamilyRootNode choice n,
    rfl, gdpChangeFamily_valid P choice n, rfl, gdpChangeFamily_lookup choice n,
      gdpChangeFamily_input choice n⟩

/-- Navigation selects one arm. The validity proof above checks both. -/
theorem gdpChangeFamily_path (choice : Bool) (n : Nat) :
    r15DagGraphPath (gdpChangeFamilyNodes choice n) (n + 2) (gdpFamilySeed choice)
      (n + 2) (gdpFamilyLookup choice n) (14 * (n + 1)) := by
  induction n with
  | zero => cases choice <;> exact .left rfl (.seed rfl)
  | succ n ih =>
    have hp := gdpPath_append ih [.branch (n + 2) (n + 2) true]
    have hn := gdpChangeFamily_lookup choice (n + 1)
    simpa [gdpFamilyLookup, Nat.add_assoc, Nat.mul_add] using (r15DagGraphPath.left hn hp)

theorem gdpChangeFamily_lookup_bound (choice : Bool) (n : Nat) :
    gdpFamilyLookup choice n ≤ (n + 2) * (n + 3) := by
  simpa only [gdpChangeFamily_length] using
    r15DagGraphPath_lookup_bound (gdpChangeFamily_path choice n)

theorem gdpChangeFamily_interpreter (choice : Bool) (n : Nat) :
    ∃ steps, Tree.EvalC r15DagInterpreterT (gdpRouted (gdpChangeFamilyGraph choice n))
      (gdpFamilyAction choice) steps ∧ steps ≤ gdpFamilyNavigationBound n := by
  obtain ⟨steps, he, hb⟩ := r15DagInterpreter_run (gdpChangeFamily_path choice n)
    (by omega : n + 2 ≤ n + 2 + 1) (gdpFamily_seed_run choice)
  have hl := gdpChangeFamily_lookup_bound choice n
  have hm := Nat.mul_le_mul_left 500
    (Nat.add_le_add_right (Nat.mul_le_mul_left 100 hl) (500 * (n + 2)))
  refine ⟨steps, he, ?_⟩
  unfold gdpFamilyNavigationBound
  omega

/-- For every depth, the produced state is an accepted configuration under
the fixed independently stated commitment, from arbitrary old bytes. -/
theorem gdpChangeFamily_install (P : GtiSch) (old : Tree) (choice : Bool) (n : Nat) :
    Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork old (gdpChangeFamilyWire choice n)) (gdpChangeFamilyState choice n) ∧
    gdpRetained P r15DagGoal gdpChangeDefault (gdpChangeFamilyState choice n) ∧
    gdpCommitment r15DagGoal (gdpChangeFamilyState choice n) := by
  have ha := gdpChangeFamily_accepted P choice n
  have hs : gdpRetained P r15DagGoal gdpChangeDefault (gdpChangeFamilyState choice n) :=
    ⟨_, _, rfl, ha⟩
  exact ⟨gdpInstall_accept ha, hs, gdpRetained_commitment hs gdpChangeDefault_safe⟩

theorem gdpChangeFamily_use (choice : Bool) (n : Nat) :
    Tree.Eval gdpUseT
      (.fork (gdpChangeFamilyState choice n) (gdpRequestCode (gdpChangeFamilyRequest n)))
      (gdpFamilyAction choice) :=
  (gdpStored_reuse_spec _ _ _ _ _ _).2
    (Or.inl ⟨rfl, (gdpChangeFamily_interpreter choice n).choose_spec.1.eval⟩)

theorem gdpChangeFamily_default (choice : Bool) (n : Nat) :
    Tree.Eval gdpUseT (.fork (gdpChangeFamilyState choice n) .leaf) gdpChangeDefault := by
  apply (gdpStored_reuse_spec _ _ _ _ _ _).2
  refine Or.inr ⟨?_, rfl⟩
  intro h
  cases h

theorem gdpChangeFamily_nonconstant (choice : Bool) (n : Nat) :
    ∃ q₁ q₂ a₁ a₂,
      Tree.Eval gdpUseT (.fork (gdpChangeFamilyState choice n) q₁) a₁ ∧
      Tree.Eval gdpUseT (.fork (gdpChangeFamilyState choice n) q₂) a₂ ∧ a₁ ≠ a₂ := by
  refine ⟨_, _, _, _, gdpChangeFamily_use choice n, gdpChangeFamily_default choice n, ?_⟩
  cases choice <;> decide

/-- All n admit a genuine changed decision on the SAME public query, and a
further checked update. Future modification still goes through the kernel. -/
theorem gdpChangeFamily_kernel_trace (P : GtiSch) (n : Nat) :
    gdpKernelTrace P.Ax r15DagGoal gdpChangeDefault (gdpChangeFamilyState true n)
      [.stem (gdpRequestCode (gdpChangeFamilyRequest n)),
       .fork .leaf (gdpChangeFamilyWire false n),
       .stem (gdpRequestCode (gdpChangeFamilyRequest n)),
       .fork .leaf (gdpChangeFamilyWire true n)]
      (gdpChangeFamilyState true n) [.stem .leaf, .leaf, .stem (.stem .leaf), .leaf] :=
  .step (gdpKernel_ask (gdpChangeFamily_use true n))
    (.step (gdpKernel_update (gdpChangeFamily_install P _ false n).1)
      (.step (gdpKernel_ask (gdpChangeFamily_use false n))
        (.step (gdpKernel_update (gdpChangeFamily_install P _ true n).1) (.nil _))))

/-! Charge the full retained state, including both literal checked seeds. -/

theorem gdpChangeFamily_code_size (choice : Bool) (n : Nat) :
    (r15DagCallCodeList (gdpChangeFamilyNodes choice n)).size =
      (r15DagCallCodeList (gdpFamilyNodes true n)).size := by
  induction n with
  | zero =>
    cases choice with
    | true => rfl
    | false =>
      change (r15DagCallCodeList (r15DagTwoActions ++ [.branch 1 0 true])).size =
        (r15DagCallCodeList (r15DagTwoActions ++ [.branch 0 1 true])).size
      rw [gdpCodeList_snoc_size, gdpCodeList_snoc_size,
        gdpBranch_node_size, gdpBranch_node_size]
  | succ n ih =>
    rw [gdpChangeFamilyNodes, gdpFamilyNodes, gdpCodeList_snoc_size,
      gdpCodeList_snoc_size, ih]

theorem gdpChangeFamily_wire_size (choice : Bool) (n : Nat) :
    (gdpChangeFamilyWire choice n).size = (gdpFamilyWire true n).size := by
  unfold gdpChangeFamilyWire gdpFamilyWire
  rw [gdpWire_size, gdpWire_size]
  simp only [gdpChangeFamilyGraph, gdpChangeFamilyRequest, gdpFamilyGraph, gdpFamilyRequest]
  rw [gdpChangeFamily_code_size]
  rfl

theorem gdpChangeFamily_state_polynomial (choice : Bool) (n : Nat) :
    (gdpChangeFamilyState choice n).size ≤
      3 * (n * n + 16 * n + gdpFamilyWireConstant) + 2 * gdpChangeDefault.size +
        gdpEqOnlyT.size + r15DagInterpreterT.size + 2 * gtiI.size + 34 := by
  have hs := gdpStored_size r15DagGoal gdpChangeDefault
    (gdpChangeFamilyGraph choice n) (gdpChangeFamilyRequest n) rfl
  have hw : (gdpChangeFamilyWire choice n).size ≤ n * n + 16 * n + gdpFamilyWireConstant := by
    rw [gdpChangeFamily_wire_size]
    exact gdpFamily_wire_polynomial true n
  have hm := Nat.mul_le_mul_left 3 hw
  change (gdpChangeFamilyState choice n).size ≤ _ at hs
  change 3 * (gdpWire r15DagGoal (gdpChangeFamilyGraph choice n)
    (gdpChangeFamilyRequest n)).size ≤ _ at hm
  omega

def gdpChangeFamilyExpanded (choice : Bool) : Nat → r15DagCall
  | 0 => if choice then
      r15DagBranchCall ((.fork .leaf .leaf), .leaf) ((.fork .leaf (.stem .leaf)), .leaf) true
    else r15DagBranchCall ((.fork .leaf (.stem .leaf)), .leaf) ((.fork .leaf .leaf), .leaf) true
  | n + 1 => r15DagBranchCall (gdpChangeFamilyExpanded choice n) (gdpChangeFamilyExpanded choice n) true

theorem gdpChangeFamily_expansion (choice : Bool) (n : Nat) :
    r15DagGraphExpansion (gdpChangeFamilyNodes choice n) (n + 2)
      (gdpChangeFamilyExpanded choice n) := by
  induction n with
  | zero => cases choice <;> exact .branch rfl (.seed rfl) (.seed rfl)
  | succ n ih =>
    have hp := r15DagGraphExpansion_append ih [.branch (n + 2) (n + 2) true]
    exact .branch (gdpChangeFamily_lookup choice (n + 1)) hp hp

theorem gdpChangeFamily_expanded_succ (choice : Bool) (n : Nat) :
    (r15DagCallCode (gdpChangeFamilyExpanded choice (n + 1))).size =
      3 * (r15DagCallCode (gdpChangeFamilyExpanded choice n)).size + gtlCall.size + 15 := by
  change (r15DagBranch (gdpChangeFamilyExpanded choice n) (gdpChangeFamilyExpanded choice n)).size +
    (gtBool true).size + 1 = _
  rw [r15DagBranch_size]
  simp only [gtBool, Tree.size]
  omega

theorem gdpChangeFamily_expanded_exponential (choice : Bool) (n : Nat) :
    3 ^ n ≤ (r15DagCallCode (gdpChangeFamilyExpanded choice n)).size := by
  induction n with
  | zero => exact gdpTree_size_positive _
  | succ n ih =>
    rw [Nat.pow_succ, gdpChangeFamily_expanded_succ]
    have hm := Nat.mul_le_mul_left 3 ih
    omega

/-- A coherent all-n endpoint, still requiring compilation of these new c2
modules. No polynomial for new installation work is smuggled into the scope. -/
theorem gdpPersistentFamily_endpoint (P : GtiSch) (n : Nat) :
    Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork .leaf (gdpChangeFamilyWire true n)) (gdpChangeFamilyState true n) ∧
    gdpCommitment r15DagGoal (gdpChangeFamilyState true n) ∧
    gdpCommitment r15DagGoal (gdpChangeFamilyState false n) ∧
    Tree.Eval gdpUseT
      (.fork (gdpChangeFamilyState true n) (gdpRequestCode (gdpChangeFamilyRequest n))) .leaf ∧
    Tree.Eval gdpUseT
      (.fork (gdpChangeFamilyState false n) (gdpRequestCode (gdpChangeFamilyRequest n))) (.stem .leaf) ∧
    3 ^ n ≤ (r15DagCallCode (gdpChangeFamilyExpanded false n)).size :=
  ⟨(gdpChangeFamily_install P .leaf true n).1,
    (gdpChangeFamily_install P .leaf true n).2.2,
    (gdpChangeFamily_install P .leaf false n).2.2,
    gdpChangeFamily_use true n, gdpChangeFamily_use false n,
    gdpChangeFamily_expanded_exponential false n⟩

end Gat
end TreeCalculus
