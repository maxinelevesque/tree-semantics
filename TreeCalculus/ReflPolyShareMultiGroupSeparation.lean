/-
# One accepted combined-language program separates ordinary and memo execution

**`rps14MultiGroupDouble_ordinary`** gives an actual ordinary execution of
this final tuple-update compiler costing at least `2^j`. Its proof forces
both literal compiled recursive calls, rather than transferring a cost from
the earlier one-root compiler. **`rps14MultiGroup_fixed_separation`** combines
that run with the derived linear memo bound, a graph with `j+1` new nodes,
and the exponential expanded result-size equation, for every safe root.

Not proved here. Application counts do not price hashing, lookup, equality,
heap allocation or serialization. The reused finite graph is a mathematical
representation of the output, not an implementation of a graph allocator.
-/
import TreeCalculus.ReflPolyShareMultiGraph
import TreeCalculus.ReflPolyShareExamplesDisp

namespace TreeCalculus
namespace Tree

def rps14MultiGroupDoubleExpr : rps14MultiGroupExpr :=
  .fork (.coordinate 0 0 .safe) (.coordinate 0 0 .safe)

def rps14MultiGroupDouble : rps14MultiGroupModule :=
  .group .empty 1 [rps14MultiGroupDoubleExpr]

def rps14MultiGroupDoubleBody : FO := rps14MultiGroupBody 0 rps14MultiGroupDoubleExpr

def rps14MultiGroupDoubleP : List FO := rps14MultiGroupProgram rps14MultiGroupDouble

def rps14MultiGroupDoubleArg (j : Nat) (s : Tree) : Tree := .fork (encEnv [num j]) s

theorem rps14MultiGroupDouble_checked : rps14MultiGroupCheck rps14MultiGroupDouble=true := rfl

/-- Both repeated expressions compile literally; the recursive call rebuilds
only the normal tuple spine and retains the full safe root. -/
theorem rps14MultiGroupDouble_code : rps14MultiGroupDoubleBody=
    .case (.var 0) .leaf .leaf
      (.fork (rps14MultiGroupExprFO 0 1 0 (.coordinate 0 0 .safe))
        (rps14MultiGroupExprFO 0 1 0 (.coordinate 0 0 .safe))) := rfl

theorem rps14MultiGroupDouble_values (j : Nat) (s : Tree) :
    (rps14MultiGroupValues [rps14MultiGroupDoubleExpr] (rps14MultiGroupValue .empty)
      [num j] s)[0]?.getD .leaf=rps14Doubled s (j+1) := by
  induction j with
  | zero =>
    rw [rps14MultiGroupValue_get (show [rps14MultiGroupDoubleExpr][0]?=some rps14MultiGroupDoubleExpr from rfl)]
    rfl
  | succ j ih =>
    rw [rps14MultiGroupValue_get (show [rps14MultiGroupDoubleExpr][0]?=some rps14MultiGroupDoubleExpr from rfl)]
    change Tree.fork
      ((rps14MultiGroupValues [rps14MultiGroupDoubleExpr] (rps14MultiGroupValue .empty) [num j] s)[0]?.getD .leaf)
      ((rps14MultiGroupValues [rps14MultiGroupDoubleExpr] (rps14MultiGroupValue .empty) [num j] s)[0]?.getD .leaf)=
      Tree.fork (rps14Doubled s (j+1)) (rps14Doubled s (j+1))
    rw [ih]

theorem rps14MultiGroupDouble_value (j : Nat) (s : Tree) :
    rps14MultiGroupValue rps14MultiGroupDouble 0 [num j] s=rps14Doubled s (j+1) :=
  rps14MultiGroupDouble_values j s

/-- An actual recursive application is retained through the literal tuple
update and coordinate case wrappers. -/
theorem rps14MultiGroupDouble_disp_step (j : Nat) (s : Tree) {n : Nat}
    (h : EvalDisp (comp rps14MultiGroupDoubleBody)
      (.fork (fxCompile rps14MultiGroupDoubleP) (encEnv [rps14MultiGroupDoubleArg j s]))
      (rps14Doubled s (j+1)) n) :
    ∃ m, EvalDisp (comp rps14MultiGroupDoubleBody)
      (.fork (fxCompile rps14MultiGroupDoubleP) (encEnv [rps14MultiGroupDoubleArg (j+1) s]))
      (rps14Doubled s (j+2)) m ∧ 2*n+1≤m := by
  let P := rps14MultiGroupDoubleP
  let arg := rps14MultiGroupDoubleArg (j+1) s
  let env := [num j,s,encEnv [num (j+1)],arg]
  have hu := rps14MultiUpdate_segment (P := P) (env := env) (ns := [num (j+1)])
    (i := 0) (ti := 2) (ui := 0) (u := num j) (t := num (j+1)) (C := []) rfl rfl rfl
  have hs := rps14Segment_var P (env := env) (i := 1) (t := s) rfl []
  obtain ⟨k,ha⟩ := rps14Segment_eval (rps14Segment_fork hu hs)
  obtain ⟨c,hc,hwc⟩ := rps14Disp_call
    (show P[0]?=some rps14MultiGroupDoubleBody from rfl) ha h
  let outer := [s,encEnv [num (j+1)],arg]
  have ht := rps14Segment_var P (env := outer) (i := 1) (t := encEnv [num (j+1)]) rfl []
  obtain ⟨kt,hnt⟩ := rps14Segment_eval (rps14MultiNth_segment ht
    (show [num (j+1)][0]?=some (num (j+1)) from rfl))
  obtain ⟨d,hd,hwd⟩ := rps14Disp_caseStem (e0 := .var 0)
    (e2 := .fork (rps14MultiGroupCallFO 0 0 3 2 1) (rps14MultiGroupCallFO 0 0 3 2 0)) hnt hc
  obtain ⟨b,hb,hwb⟩ := rps14Disp_fork hd hd
  have ho : EvalC (comp (.var 0)) (.fork (fxCompile P) (encEnv [arg])) arg 17 := gcSim (gcRunC.var rfl)
  obtain ⟨m,hm,hwm⟩ := rps14Disp_caseFork (e0 := .leaf) (e1 := .leaf) ho hb
  exact ⟨m,hm,by omega⟩

/-- The base also forces both constructor arguments; no generic positivity
claim about an opaque compiled tree is needed. -/
theorem rps14MultiGroupDouble_disp_base (s : Tree) :
    ∃ n, EvalDisp (comp rps14MultiGroupDoubleBody)
      (.fork (fxCompile rps14MultiGroupDoubleP) (encEnv [rps14MultiGroupDoubleArg 0 s]))
      (rps14Doubled s 1) n ∧ 1≤n := by
  let P := rps14MultiGroupDoubleP
  let arg := rps14MultiGroupDoubleArg 0 s
  let outer := [s,encEnv [num 0],arg]
  have hr : Run P outer (rps14MultiGroupExprFO 0 1 0 (.coordinate 0 0 .safe)) s :=
    .caseLeaf (.caseFork (.var rfl) (.var rfl)) (.var rfl)
  obtain ⟨k,w,hk⟩ := gcRunC_of_run hr
  obtain ⟨n,hn,_⟩ := LaterStep.evalC_disp_le (gcSim hk)
  obtain ⟨b,hb,hwb⟩ := rps14Disp_fork hn hn
  have ho : EvalC (comp (.var 0)) (.fork (fxCompile P) (encEnv [arg])) arg 17 := gcSim (gcRunC.var rfl)
  obtain ⟨m,hm,hwm⟩ := rps14Disp_caseFork (e0 := .leaf) (e1 := .leaf) ho hb
  exact ⟨m,hm,by omega⟩

theorem rps14MultiGroupDouble_body_ordinary (j : Nat) (s : Tree) :
    ∃ n, EvalDisp (comp rps14MultiGroupDoubleBody)
      (.fork (fxCompile rps14MultiGroupDoubleP) (encEnv [rps14MultiGroupDoubleArg j s]))
      (rps14Doubled s (j+1)) n ∧ 2^j≤n := by
  induction j with
  | zero => exact rps14MultiGroupDouble_disp_base s
  | succ j ih =>
    obtain ⟨n,hn,hw⟩ := ih
    obtain ⟨m,hm,hwm⟩ := rps14MultiGroupDouble_disp_step j s hn
    refine ⟨m,hm,?_⟩
    rw [Nat.pow_succ]
    omega

/-- Actual final-compiler ordinary cost, independent of its memo proof. -/
theorem rps14MultiGroupDouble_ordinary (j : Nat) (s : Tree) :
    ∃ n, EvalDisp (rps14MultiGroupCompile rps14MultiGroupDouble 0)
      (rps14MultiGroupDoubleArg j s) (rps14Doubled s (j+1)) n ∧ 2^j≤n := by
  obtain ⟨n,hn,hw⟩ := rps14MultiGroupDouble_body_ordinary j s
  obtain ⟨m,hm,hwm⟩ := rps14Disp_entry hn
  exact ⟨m,hm,Nat.le_trans hw hwm⟩

def rps14MultiGroupDoubleCoefficient : Nat := (rps14MultiTierRuntimePoly rps14MultiGroupDouble).coef

theorem rps14MultiGroupDouble_degree : (rps14MultiTierRuntimePoly rps14MultiGroupDouble).deg=1 := rfl

theorem rps14MultiGroupDouble_num_size (j : Nat) : (num j).size=j+1 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [num,Tree.size,ih,Nat.add_assoc]

theorem rps14MultiGroupDouble_memo (j : Nat) (s : Tree) {M : Memo} (hM : MemoOK M) :
    (∃ k M', EvalMS .app M (rps14MultiGroupCompile rps14MultiGroupDouble 0)
      (rps14MultiGroupDoubleArg j s) (rps14Doubled s (j+1)) k M') ∧
    ∀ r k M', EvalMS .app M (rps14MultiGroupCompile rps14MultiGroupDouble 0)
      (rps14MultiGroupDoubleArg j s) r k M' → r=rps14Doubled s (j+1) ∧ k≤rps14MultiGroupDoubleCoefficient*(j+2) := by
  have hm := rps14MultiTier_memo_poly rps14MultiGroupDouble rps14MultiGroupDouble_checked
    0 (by decide +kernel) [num j] rfl s hM
  simpa only [rps14MultiGroupDouble_value,rps14MultiGroupDoubleArg,rps14MultiGroupDouble_degree,
    rps14MultiMeasure,rps14MultiGroupDouble_num_size,Nat.add_zero,Nat.pow_one,rps14MultiGroupDoubleCoefficient,Nat.add_assoc] using hm

/-- The accepted program, both actual evaluator bounds, and shared output
representation all refer to the same independently identified result. -/
theorem rps14MultiGroup_fixed_separation (j : Nat) (s : Tree) {M : Memo} (hM : MemoOK M) :
    rps14MultiGroupCheck rps14MultiGroupDouble=true ∧
    (∃ k M', EvalMS .app M (rps14MultiGroupCompile rps14MultiGroupDouble 0)
      (rps14MultiGroupDoubleArg j s) (rps14Doubled s (j+1)) k M' ∧ k≤rps14MultiGroupDoubleCoefficient*(j+2)) ∧
    (∃ n, EvalDisp (rps14MultiGroupCompile rps14MultiGroupDouble 0)
      (rps14MultiGroupDoubleArg j s) (rps14Doubled s (j+1)) n ∧ 2^j≤n) ∧
    rps14GraphOK (rps14DoubleGraph (j+1)) ∧ rps14GraphNodes (rps14DoubleGraph (j+1))=j+1 ∧
    rps14GraphValue s (rps14DoubleGraph (j+1)) (j+1)=rps14Doubled s (j+1) ∧
    (rps14Doubled s (j+1)).size+1=2^(j+1)*(s.size+1) := by
  obtain ⟨hex,hall⟩ := rps14MultiGroupDouble_memo j s hM
  obtain ⟨k,M',hk⟩ := hex
  exact ⟨rps14MultiGroupDouble_checked,⟨k,M',hk,(hall _ _ _ hk).2⟩,
    rps14MultiGroupDouble_ordinary j s,rps14DoubleGraph_ok (j+1),
    rps14DoubleGraph_nodes (j+1),rps14DoubleGraph_value s (j+1),rps14Doubled_size s (j+1)⟩

end Tree
end TreeCalculus
