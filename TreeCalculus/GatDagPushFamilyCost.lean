/-
# Paid polynomial admission for the same recursively shared family

The frozen validator checks the whole list, both references at every branch,
the two real seed proofs, guard/root equality and the selected node's request.
Unary comparison and root list lookup are charged by counted first-order runs;
the existing exact compiler simulation turns them into actual EvalC counts.
The seed budget is derived from actual runs of the unchanged seed checker on
the two fixed proofs, and is independent of family depth. It is never an
assumed polynomial validation field.

Not proved here. This family bound is not a polynomial bound for arbitrary
raw seed proofs, proof search, physical allocation or peak memory. Expanded
syntax remains a representation measure, not a runtime lower bound.
-/
import TreeCalculus.GatDagPushFamily

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! Small counted helpers for the actual frozen program. -/

syntax "gdp_cost_nav" : tactic
macro_rules
  | `(tactic| gdp_cost_nav) => `(tactic| first
    | exact Tree.gcRunLe.var rfl
    | exact Tree.gcRunLe.leaf
    | (apply Tree.gcRunLe.caseLeaf; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseStem; exact Tree.gcRunLe.var rfl)
    | (apply Tree.gcRunLe.caseFork; exact Tree.gcRunLe.var rfl)
    | apply Tree.gcRunLe.stem
    | apply Tree.gcRunLe.fork)

theorem gdpQuote_cost (P : List Tree.FO) (env : List Tree) : ∀ t : Tree,
    Tree.gcRunLe P env (Tree.quoteFO t) t t.size
  | .leaf => .leaf
  | .stem t => .stem (gdpQuote_cost P env t)
  | .fork a b => .fork (gdpQuote_cost P env a) (gdpQuote_cost P env b)

theorem gdpRunC_to_bound {P : List Tree.FO} {env : List Tree} {e : Tree.FO}
    {r : Tree} {steps weight : Nat} (h : Tree.gcRunC P env e r steps weight) :
    Tree.gcRunLe P env e r steps := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia hf ib

theorem gdpRun_has_bound {P : List Tree.FO} {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run P env e r) : ∃ steps, Tree.gcRunLe P env e r steps := by
  obtain ⟨steps, weight, hc⟩ := Tree.gcRunC_of_run h
  exact ⟨steps, gdpRunC_to_bound hc⟩

theorem gdpEq_cost (Ax G : Tree) : ∀ a b : Tree,
    Tree.gcRunLe (gdpProgram Ax G) [.fork a b] gtEqF
      (gtBool (decide (a = b))) (40 * b.size)
  | .leaf, .leaf => by simp only [Tree.size]; gc_run
  | .leaf, .stem _ => by simp only [Tree.size]; gc_run
  | .leaf, .fork _ _ => by simp only [Tree.size]; gc_run
  | .stem _, .leaf => by simp only [Tree.size]; gc_run
  | .stem a, .stem b => by
    have ih := gdpEq_cost Ax G a b
    simp only [Tree.stem.injEq]
    refine Tree.gcRunLe.weaken (by repeat gc_step) ?_
    simp only [Tree.size]
    omega
  | .stem _, .fork _ _ => by simp only [Tree.size]; gc_run
  | .fork _ _, .leaf => by simp only [Tree.size]; gc_run
  | .fork _ _, .stem _ => by simp only [Tree.size]; gc_run
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gdpEq_cost Ax G a1 b1
    have ih2 := gdpEq_cost Ax G a2 b2
    have he : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [he]
    refine Tree.gcRunLe.weaken (by repeat gc_step) ?_
    simp only [Tree.size, Nat.mul_add, Nat.mul_one]
    omega

/-- Each unary reference is scanned in full through its own comparison run. -/
theorem gdpLess_cost (Ax G : Tree) (i k : Nat) :
    Tree.gcRunLe (gdpProgram Ax G) [.fork (r15DagIndex i) (r15DagIndex k)] gdpLessF
      (gtBool (gdpLess (r15DagIndex i) (r15DagIndex k))) (50 * (i + 1)) := by
  induction i generalizing k with
  | zero => cases k <;> simp only [r15DagIndex, gdpLess] <;> unfold gdpLessF <;> gc_run
  | succ i ih =>
    cases k with
    | zero => simp only [r15DagIndex, gdpLess]; unfold gdpLessF; gc_run
    | succ k =>
      have hr := ih k
      simp only [r15DagIndex, gdpLess]
      unfold gdpLessF
      gc_run

theorem gdpLess_cost_true (Ax G : Tree) (i k : Nat) (hi : i < k) :
    Tree.gcRunLe (gdpProgram Ax G) [.fork (r15DagIndex i) (r15DagIndex k)] gdpLessF
      Tree.tt (50 * (i + 1)) := by
  have h := gdpLess_cost Ax G i k
  have hb : gdpLess (r15DagIndex i) (r15DagIndex k) = true := by
    rw [gdpLess_read, r15DagIndex_read]
    exact decide_eq_true hi
  simpa only [hb, gtBool, Tree.tt] using h

theorem gdpBool_cost (Ax G : Tree) (b : Bool) :
    Tree.gcRunLe (gdpProgram Ax G) [gtBool b] gdpBoolF Tree.tt 20 := by
  cases b <;> unfold gtBool gdpBoolF <;> gc_run

theorem gdpNode_branch_cost (Ax G : Tree) (start i j : Nat) (b : Bool)
    (hi : i < start) (hj : j < start) :
    Tree.gcRunLe (gdpProgram Ax G)
      [.fork (r15DagIndex start) (r15DagCallNodeCode (.branch i j b))] gdpNodeF Tree.tt
      (100 * (i + j + 2) + 200) := by
  have hl := gdpLess_cost_true Ax G i start hi
  have hr := gdpLess_cost_true Ax G j start hj
  have hb := gdpBool_cost Ax G b
  refine Tree.gcRunLe.weaken (by
    unfold gdpNodeF r15DagCallNodeCode
    repeat gdp_cost_nav
    apply Tree.gcRunLe.caseStem
    · apply gcCall rfl hl
      repeat gdp_cost_nav
    · apply Tree.gcRunLe.caseStem
      · apply gcCall rfl hr
        repeat gdp_cost_nav
      · apply gcCall rfl hb
        repeat gdp_cost_nav) ?_
  omega

def gdpNodeValidationWork (seedBudget : Nat) : r15DagCallNode → Nat
  | .seed _ _ _ => seedBudget + 100
  | .forward i => 100 * (i + 1) + 100
  | .branch i j _ => 100 * (i + j + 2) + 200

def gdpListValidationWork (seedBudget : Nat) : List r15DagCallNode → Nat
  | [] => 20
  | node :: ns => gdpNodeValidationWork seedBudget node + 20 +
      gdpListValidationWork seedBudget ns

theorem gdpNode_validation_cost (P : GtiSch) (G : Tree) (start : Nat)
    (node : r15DagCallNode) (seedBudget : Nat)
    (hv : r15DagGraphNodeOK P G start node)
    (hs : ∀ B x p, node = .seed B x p →
      Tree.gcRunLe (gdpProgram P.Ax G) [.fork B (.fork x p)] (gdpSeedF P.Ax G)
        Tree.tt seedBudget) :
    Tree.gcRunLe (gdpProgram P.Ax G)
      [.fork (r15DagIndex start) (r15DagCallNodeCode node)] gdpNodeF Tree.tt
      (gdpNodeValidationWork seedBudget node) := by
  cases node with
  | seed B x p =>
    have hc := hs B x p rfl
    unfold gdpNodeValidationWork r15DagCallNodeCode gdpNodeF
    gc_run
  | forward i =>
    have hc := gdpLess_cost_true P.Ax G i start hv
    unfold gdpNodeValidationWork r15DagCallNodeCode gdpNodeF
    gc_run
  | branch i j b => exact gdpNode_branch_cost P.Ax G start i j b hv.1 hv.2

/-- The list is traversed once; the node budget separately includes both arms. -/
theorem gdpList_validation_cost (P : GtiSch) (G : Tree) (start : Nat)
    (ns : List r15DagCallNode) (seedBudget : Nat)
    (hv : r15DagGraphValidFrom P G start ns)
    (hs : ∀ B x p, .seed B x p ∈ ns →
      Tree.gcRunLe (gdpProgram P.Ax G) [.fork B (.fork x p)] (gdpSeedF P.Ax G)
        Tree.tt seedBudget) :
    Tree.gcRunLe (gdpProgram P.Ax G)
      [.fork (r15DagIndex start) (r15DagCallCodeList ns)] gdpListF Tree.tt
      (gdpListValidationWork seedBudget ns) := by
  induction ns generalizing start with
  | nil => unfold r15DagCallCodeList gdpListF gdpListValidationWork; gc_run
  | cons node ns ih =>
    have hn := gdpNode_validation_cost P G start node seedBudget hv.1
      (by intro B x p he; exact hs B x p (by simp [he]))
    have hr := ih (start + 1) hv.2
      (by intro B x p hm; exact hs B x p (List.mem_cons_of_mem node hm))
    unfold r15DagCallCodeList gdpListF gdpListValidationWork
    change Tree.gcRunLe _ _ _ Tree.tt
      (gdpNodeValidationWork seedBudget node + 20 + gdpListValidationWork seedBudget ns)
    gc_run

theorem gdpListValidationWork_snoc (seedBudget : Nat) (ns : List r15DagCallNode)
    (node : r15DagCallNode) :
    gdpListValidationWork seedBudget (ns ++ [node]) =
      gdpListValidationWork seedBudget ns + gdpNodeValidationWork seedBudget node + 20 := by
  induction ns with
  | nil => simp only [List.nil_append, gdpListValidationWork]; omega
  | cons a ns ih => simp only [List.cons_append, gdpListValidationWork, ih]; omega

/-- Both seed checks occur once. The exact work majorant includes two unary
comparisons per branch, list cells, and no expanded-endpoint construction. -/
theorem gdpFamily_list_work_exact (seedBudget : Nat) (b : Bool) (n : Nat) :
    gdpListValidationWork seedBudget (gdpFamilyNodes b n) =
      100 * (n * n) + 720 * n + 2 * seedBudget + 780 := by
  induction n with
  | zero =>
    simp only [gdpFamilyNodes, r15DagTwoActions, List.cons_append, List.nil_append,
      gdpListValidationWork, gdpNodeValidationWork]
    omega
  | succ n ih =>
    rw [gdpFamilyNodes, gdpListValidationWork_snoc, ih]
    simp only [gdpNodeValidationWork, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem gdpFamily_seed_member (b : Bool) (n : Nat) (B x p : Tree)
    (h : .seed B x p ∈ gdpFamilyNodes b n) :
    .seed B x p = r15DagCallNode.seed (.fork .leaf .leaf) .leaf r15DagLeafProof ∨
      .seed B x p = r15DagCallNode.seed (.fork .leaf (.stem .leaf)) .leaf r15DagStemProof := by
  revert h
  induction n with
  | zero => intro h; simpa [gdpFamilyNodes, r15DagTwoActions] using h
  | succ n ih =>
    intro h
    change .seed B x p ∈ gdpFamilyNodes b n ++ [.branch (n + 2) (n + 2) b] at h
    rcases List.mem_append.1 h with hm | hm
    · exact ih hm
    · simp at hm

/-- Strict root lookup is a genuine linear serialized list scan. -/
theorem gdpNth_cost (Ax G : Tree) (ns : List r15DagCallNode) (i : Nat) :
    Tree.gcRunLe (gdpProgram Ax G)
      [.fork (r15DagCallCodeList ns) (r15DagIndex i)] gdpNthF
      (gtOpt r15DagCallNodeCode (r15DagLookup ns i)) (50 * (i + 1)) := by
  induction ns generalizing i with
  | nil =>
    cases i <;> simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup, gtOpt]
    all_goals unfold gdpNthF; gc_run
  | cons node ns ih =>
    cases i with
    | zero =>
      simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup, gtOpt]
      unfold gdpNthF
      gc_run
    | succ i =>
      have hr := ih i
      simp only [r15DagCallCodeList, r15DagIndex, r15DagLookup]
      unfold gdpNthF
      gc_run

theorem gdpInput_branch_cost (Ax G : Tree) (i j : Nat) (b : Bool) :
    Tree.gcRunLe (gdpProgram Ax G)
      [.fork (r15DagCallNodeCode (.branch i j b)) (gtBool b)] gdpInputF Tree.tt 1000 := by
  have he := gdpEq_cost Ax G (gtBool b) (gtBool b)
  rw [decide_eq_true (Eq.refl (gtBool b))] at he
  have hb := gdpBool_size_le_two b
  unfold r15DagCallNodeCode gdpInputF
  gc_run

theorem gdpFamily_root_cost (Ax : Tree) (b : Bool) (n : Nat) :
    Tree.gcRunLe (gdpProgram Ax r15DagGoal)
      [.fork (r15DagCallCodeList (gdpFamilyNodes b n))
        (.fork (r15DagIndex (n + 2)) (gtBool b))] gdpRootF Tree.tt
      (50 * (n + 3) + 1100) := by
  have hn := gdpNth_cost Ax r15DagGoal (gdpFamilyNodes b n) (n + 2)
  rw [gdpFamily_root_lookup] at hn
  simp only [gtOpt] at hn
  have hi : Tree.gcRunLe (gdpProgram Ax r15DagGoal)
      [.fork (r15DagCallNodeCode (gdpFamilyRootNode b n)) (gtBool b)] gdpInputF Tree.tt 1000 := by
    cases n <;> exact gdpInput_branch_cost _ _ _ _ _
  unfold gdpRootF
  gc_run

/-! The actual whole-query and routing costs. -/

theorem gdpFamily_check_cost (P : GtiSch) (b : Bool) (n seedBudget : Nat)
    (hs : ∀ B x p, .seed B x p ∈ gdpFamilyNodes b n →
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal) [.fork B (.fork x p)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget) :
    Tree.gcRunLe (gdpProgram P.Ax r15DagGoal) [gdpFamilyWire b n]
      (gdpCheckF r15DagGoal) Tree.tt
      (gdpListValidationWork seedBudget (gdpFamilyNodes b n) +
        100 * (n + 3) + 50 * r15DagGoal.size + 2000) := by
  have hg := gdpEq_cost P.Ax r15DagGoal r15DagGoal r15DagGoal
  have he := gdpEq_cost P.Ax r15DagGoal (r15DagIndex (n + 2)) (r15DagIndex (n + 2))
  rw [decide_eq_true (Eq.refl r15DagGoal)] at hg
  rw [decide_eq_true (Eq.refl (r15DagIndex (n + 2)))] at he
  simp only [r15DagIndex_size] at he
  have hl := gdpList_validation_cost P r15DagGoal 0 (gdpFamilyNodes b n) seedBudget
    (gdpFamily_valid P b n) hs
  have hr := gdpFamily_root_cost P.Ax b n
  refine Tree.gcRunLe.weaken (by
    unfold gdpFamilyWire gdpWire gdpCertificate gdpRequestCode
    simp only [gdpFamilyGraph, gdpFamilyRequest]
    unfold gdpCheckF
    repeat gdp_cost_nav
    apply Tree.gcRunLe.caseStem
    · apply gcCall rfl hg
      repeat first | exact gdpQuote_cost _ _ _ | gdp_cost_nav
    · apply Tree.gcRunLe.caseStem
      · apply gcCall rfl he
        repeat gdp_cost_nav
      · apply Tree.gcRunLe.caseStem
        · apply gcCall rfl hl
          repeat gdp_cost_nav
        · apply gcCall rfl hr
          repeat gdp_cost_nav) ?_
  omega

def gdpFamilyValidationFOBound (seedBudget n : Nat) : Nat :=
  100 * (n * n) + 820 * n + 2 * seedBudget + 50 * r15DagGoal.size + 3200

theorem gdpFamily_route_cost (P : GtiSch) (b : Bool) (n seedBudget : Nat)
    (hs : ∀ B x p, .seed B x p ∈ gdpFamilyNodes b n →
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal) [.fork B (.fork x p)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget) :
    Tree.gcRunLe (gdpProgram P.Ax r15DagGoal) [gdpFamilyWire b n] gdpRouteF
      (.stem (gdpRouted (gdpFamilyGraph b n))) (gdpFamilyValidationFOBound seedBudget n) := by
  have hc := gdpFamily_check_cost P b n seedBudget hs
  refine Tree.gcRunLe.weaken (by
    unfold gdpFamilyWire gdpWire gdpCertificate gdpRequestCode gdpRouted r15DagInterpreterInput
    simp only [gdpFamilyGraph, gdpFamilyRequest, r15DagIndex]
    unfold gdpRouteF
    repeat gdp_cost_nav
    apply Tree.gcRunLe.caseStem
    · apply gcCall rfl hc
      repeat gdp_cost_nav
    · repeat gdp_cost_nav) ?_
  rw [gdpFamily_list_work_exact]
  unfold gdpFamilyValidationFOBound
  omega

/-! Compiler simulation: constants are properties of code, not hypotheses. -/

theorem gdpQuote_vars (V : Nat) (t : Tree) :
    Tree.gcVarsLe V (Tree.quoteFO t) = true := by
  induction t with
  | leaf => rfl
  | stem t ih => exact ih
  | fork a b ia ib => simp only [Tree.quoteFO, Tree.gcVarsLe, ia, ib, Bool.true_and]

theorem gdpProgram_vars (Ax G : Tree) {f : Nat} {body : Tree.FO}
    (h : (gdpProgram Ax G)[f]? = some body) : Tree.gcVarsLe 30 body = true := by
  have hold : gpwProg.all (Tree.gcVarsLe 30) = true := by decide +kernel
  have hseed : Tree.gcVarsLe 30 (gdpSeedF Ax G) = true := by
    simp [gdpSeedF, Tree.gcVarsLe, gdpQuote_vars]
  have hcheck : Tree.gcVarsLe 30 (gdpCheckF G) = true := by
    simp [gdpCheckF, Tree.gcVarsLe, gdpQuote_vars]
  have hall : (gdpProgram Ax G).all (Tree.gcVarsLe 30) = true := by
    simp only [gdpProgram, List.all_append, hold, Bool.true_and, List.all_cons,
      List.all_nil, hseed, hcheck]
    decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

theorem gdpRoute_compiled_bound (Ax G raw result : Tree) (bound : Nat)
    (h : Tree.gcRunLe (gdpProgram Ax G) [raw] gdpRouteF result bound) :
    ∃ steps, Tree.EvalC (gdpRouteT Ax G) raw result steps ∧ steps ≤ 500 * bound + 18 := by
  obtain ⟨k, weight, hc, hk⟩ := h.toRunC
  have hw := (Tree.gcRunC_le (P := gdpProgram Ax G) (V := 30) (W := 500)
    (by decide) (by decide) (by change 31 + 162 ≤ 500; decide)
    (fun _ _ h => gdpProgram_vars Ax G h) hc
    (by decide +kernel : Tree.gcVarsLe 30 gdpRouteF = true)).2
  have he := gcEntry_sim (show (gdpProgram Ax G)[30]? = some gdpRouteF from rfl) hc
  refine ⟨weight + 18, he, ?_⟩
  have hm := Nat.mul_le_mul_left 500 hk
  omega

/-- The two real seed-checker runs supply a fixed, finite paid constant.
No runtime bound for arbitrary certificates is assumed in obtaining it. -/
theorem gdpFamily_seed_budget (P : GtiSch) :
    ∃ seedBudget,
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf .leaf) (.fork .leaf r15DagLeafProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget ∧
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf (.stem .leaf)) (.fork .leaf r15DagStemProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget := by
  have hl := gdpSeed_run P.Ax r15DagGoal (.fork .leaf .leaf) .leaf r15DagLeafProof
  have hr := gdpSeed_run P.Ax r15DagGoal (.fork .leaf (.stem .leaf)) .leaf r15DagStemProof
  rw [gdpSeedB_eq P, r15DagLeafProof_checked P] at hl
  rw [gdpSeedB_eq P, r15DagStemProof_checked P] at hr
  obtain ⟨kl, hkl⟩ := gdpRun_has_bound hl
  obtain ⟨kr, hkr⟩ := gdpRun_has_bound hr
  exact ⟨kl + kr, .weaken hkl (by omega), .weaken hkr (by omega)⟩

/-- Explicit polynomial *compiled* validation for every member of this same
family. The existential constant comes with actual counted seed-check evidence. -/
theorem gdpFamily_validation_polynomial (P : GtiSch) :
    ∃ seedBudget,
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf .leaf) (.fork .leaf r15DagLeafProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget ∧
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf (.stem .leaf)) (.fork .leaf r15DagStemProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget ∧
      ∀ b n, ∃ validationSteps,
        Tree.EvalC (gdpRouteT P.Ax r15DagGoal) (gdpFamilyWire b n)
          (.stem (gdpRouted (gdpFamilyGraph b n))) validationSteps ∧
        validationSteps ≤ 500 * gdpFamilyValidationFOBound seedBudget n + 18 := by
  obtain ⟨seedBudget, hl, hr⟩ := gdpFamily_seed_budget P
  refine ⟨seedBudget, hl, hr, ?_⟩
  intro b n
  apply gdpRoute_compiled_bound
  apply gdpFamily_route_cost
  intro B x p hm
  rcases gdpFamily_seed_member b n B x p hm with he | he
  · cases he; exact hl
  · cases he; exact hr

def gdpFamilyTotalBound (seedBudget n : Nat) : Nat :=
  500 * gdpFamilyValidationFOBound seedBudget n + gdpFamilyNavigationBound n + 21

theorem gdpFamilyTotalBound_exact (seedBudget n : Nat) :
    gdpFamilyTotalBound seedBudget n = 100000 * (n * n) + 910000 * n +
      1000 * seedBudget + 25000 * r15DagGoal.size + 2400053 := by
  simp only [gdpFamilyTotalBound, gdpFamilyValidationFOBound, gdpFamilyNavigationBound,
    Nat.add_mul, Nat.mul_add]
  omega

/-- Same family, same actual runs: polynomial full admission and execution,
quadratic wire, exponential fully expanded syntax, and paid fixed seed checks.
The total count includes validation once, selected navigation, the selected
seed's execution and the three-rule outer composition. -/
theorem gdpFamily_whole_process (P : GtiSch) (d : Tree) :
    ∃ seedBudget,
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf .leaf) (.fork .leaf r15DagLeafProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget ∧
      Tree.gcRunLe (gdpProgram P.Ax r15DagGoal)
        [.fork (.fork .leaf (.stem .leaf)) (.fork .leaf r15DagStemProof)]
        (gdpSeedF P.Ax r15DagGoal) Tree.tt seedBudget ∧
      ∀ b n,
        gdpAccepted P r15DagGoal (gdpFamilyWire b n) ∧
        Tree.Eval r15DagGoal (gdpFamilyAction b) Tree.tt ∧
        (gdpFamilyWire b n).size ≤ n * n + 16 * n + gdpFamilyWireConstant ∧
        r15DagGraphExpansion (gdpFamilyNodes b n) (n + 2) (gdpFamilyExpanded b n) ∧
        3 ^ n ≤ (r15DagCallCode (gdpFamilyExpanded b n)).size ∧
        ∃ validationSteps executionSteps,
          Tree.EvalC (gdpRouteT P.Ax r15DagGoal) (gdpFamilyWire b n)
            (.stem (gdpRouted (gdpFamilyGraph b n))) validationSteps ∧
          validationSteps ≤ 500 * gdpFamilyValidationFOBound seedBudget n + 18 ∧
          Tree.EvalC r15DagInterpreterT (gdpRouted (gdpFamilyGraph b n))
            (gdpFamilyAction b) executionSteps ∧
          executionSteps ≤ gdpFamilyNavigationBound n ∧
          Tree.EvalC (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n) (gdpFamilyAction b)
            (validationSteps + executionSteps + 3) ∧
          validationSteps + executionSteps + 3 ≤ gdpFamilyTotalBound seedBudget n := by
  obtain ⟨seedBudget, hleaf, hstem, hvalidation⟩ := gdpFamily_validation_polynomial P
  refine ⟨seedBudget, hleaf, hstem, ?_⟩
  intro b n
  obtain ⟨v, hv, hvbound⟩ := hvalidation b n
  obtain ⟨_, e, _, he, _, hebound⟩ := gdpFamily_agent_counted P d b n
  have ha : Tree.EvalC (gdpAgent P.Ax r15DagGoal d) (gdpFamilyWire b n) (gdpFamilyAction b)
      (v + e + 3) :=
    (Tree.EvalC.s (Tree.EvalC.k (gdpApply d) (gdpFamilyWire b n)) hv
      (Tree.EvalC.tstem he)).cast (by omega)
  refine ⟨gdpFamily_accepted P b n, gdpFamily_action_safe b, gdpFamily_wire_polynomial b n,
    gdpFamily_expansion b n, gdpFamily_expanded_exponential b n,
    v, e, hv, hvbound, he, hebound, ha, ?_⟩
  unfold gdpFamilyTotalBound
  omega

end Gat
end TreeCalculus
