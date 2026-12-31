/-
# Fixed-program ordinary exponential versus memo-polynomial execution

The ordinary lower bound refers to the same literal `fxEntry` program as
the memo upper bound. **`rps14Double_disp_step`** forces two actual recursive
compiled demands and one further dispatch; it does not infer time from the
source equations or from output expansion. **`rps14Double_ordinary`** gives
an actual ordinary run costing at least `2^j`.

The separate graph representation uses backward indices and one external
safe root. Its new constructor nodes are linear in `j`; the denoted unshared
Tree has the previously proved exponential size. This is the standard
sharing distinction of Dal Lago–Martini–Zorzi (2010) and Avanzini–Dal Lago
(2015), instantiated for this evaluator [disp].

Not proved here. This fixed example does not establish the general checked
ramified-language theorem or an implementation bound for graph allocation,
table lookup, hashing, equality or expanded output serialization.
-/
import TreeCalculus.ReflPolyShareExamples
import TreeCalculus.ReflPolyShareTraceDisp

namespace TreeCalculus
namespace Tree

/-- The literal compiled step forces both complete recursive applications. -/
theorem rps14Double_disp_step (j : Nat) (s : Tree) {n : Nat}
    (h : EvalDisp (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num j) s]))
      (rps14Doubled s j) n) :
    ∃ m, EvalDisp (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num (j+1)) s]))
      (rps14Doubled s (j+1)) m ∧ 2*n+1 ≤ m := by
  let P := rps14Prog rps14Double
  let env := [num j,s,num (j+1),.fork (num (j+1)) s]
  have ha : EvalC (comp (.fork (.var 0) (.var 1))) (.fork (fxCompile P) (encEnv env))
      (.fork (num j) s) (17+31+17) :=
    gcSim (gcRunC.fork (gcRunC.var rfl) (gcRunC.var rfl))
  obtain ⟨c,hc,hwc⟩ := rps14Disp_call
    (show P[0]? = some (rps14Body 0 rps14Double) from rfl) ha h
  obtain ⟨f,hf,hwf⟩ := rps14Disp_fork hc hc
  have hs1 : EvalC (comp (.var 1))
      (.fork (fxCompile P) (encEnv [s,num (j+1),.fork (num (j+1)) s]))
      (.stem (num j)) 31 := gcSim (gcRunC.var rfl)
  obtain ⟨i,hi,hwi⟩ := rps14Disp_caseStem
    (e0 := rps14ExprFO 0 1 0 1 1 rps14Double.zero)
    (e2 := rps14ExprFO 0 3 2 1 0 rps14Double.binary) hs1 hf
  have hs0 : EvalC (comp (.var 0))
      (.fork (fxCompile P) (encEnv [.fork (num (j+1)) s])) (.fork (num (j+1)) s) 17 :=
    gcSim (gcRunC.var rfl)
  obtain ⟨m,hm,hwm⟩ := rps14Disp_caseFork (e0 := .leaf) (e1 := .leaf) hs0 hi
  exact ⟨m,hm,by omega⟩

/-- The same fixed compiled body has ordinary exponential dispatch cost. -/
theorem rps14Double_body_ordinary (j : Nat) (s : Tree) :
    ∃ n, EvalDisp (comp (rps14Body 0 rps14Double))
      (.fork (fxCompile (rps14Prog rps14Double)) (encEnv [.fork (num j) s]))
      (rps14Doubled s j) n ∧ 2^j ≤ n := by
  induction j with
  | zero =>
    obtain ⟨k,w,hr⟩ := gcRunC_of_run (rps14Double_run 0 s)
    obtain ⟨n,hn,_⟩ := LaterStep.evalC_disp_le (gcSim hr)
    exact ⟨n,hn,LaterStep.fork_pos hn⟩
  | succ j ih =>
    obtain ⟨n,hn,hw⟩ := ih
    obtain ⟨m,hm,hmw⟩ := rps14Double_disp_step j s hn
    refine ⟨m,hm,?_⟩
    rw [Nat.pow_succ]
    omega

/-- An actual ordinary `fxEntry` run, independent of the memo upper proof. -/
theorem rps14Double_ordinary (j : Nat) (s : Tree) :
    ∃ n, EvalDisp (rps14Compile rps14Double) (.fork (num j) s) (rps14Doubled s j) n ∧ 2^j ≤ n := by
  obtain ⟨n,hn,hw⟩ := rps14Double_body_ordinary j s
  obtain ⟨m,hm,hwm⟩ := rps14Disp_entry hn
  exact ⟨m,hm,Nat.le_trans hw hwm⟩

/-- A finite constructor graph with one external safe-root pointer at index0.
Every new fork appends one node; indices refer only to earlier nodes. -/
inductive rps14Graph where
  | empty
  | fork : rps14Graph → Nat → Nat → rps14Graph
  deriving DecidableEq, Repr

def rps14GraphNodes : rps14Graph → Nat
  | .empty => 0
  | .fork g _ _ => rps14GraphNodes g+1

def rps14GraphOK : rps14Graph → Prop
  | .empty => True
  | .fork g i j => rps14GraphOK g ∧ i ≤ rps14GraphNodes g ∧ j ≤ rps14GraphNodes g

def rps14GraphValue (s : Tree) : rps14Graph → Nat → Tree
  | .empty, _ => s
  | .fork g i j, k => if k=rps14GraphNodes g+1 then
      .fork (rps14GraphValue s g i) (rps14GraphValue s g j) else rps14GraphValue s g k

def rps14DoubleGraph : Nat → rps14Graph
  | 0 => .empty
  | j+1 => .fork (rps14DoubleGraph j) j j

theorem rps14DoubleGraph_nodes (j : Nat) : rps14GraphNodes (rps14DoubleGraph j)=j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [rps14DoubleGraph,rps14GraphNodes,ih]

theorem rps14DoubleGraph_ok (j : Nat) : rps14GraphOK (rps14DoubleGraph j) := by
  induction j with
  | zero => trivial
  | succ j ih => exact ⟨ih,by simp only [rps14DoubleGraph_nodes,Nat.le_refl],by simp only [rps14DoubleGraph_nodes,Nat.le_refl]⟩

/-- Exactly j new graph nodes denote the exponentially expanded output.
The external safe graph is inherited, not traversed or silently charged. -/
theorem rps14DoubleGraph_value (s : Tree) (j : Nat) :
    rps14GraphValue s (rps14DoubleGraph j) j = rps14Doubled s j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [rps14DoubleGraph,rps14GraphValue,rps14DoubleGraph_nodes,ite_true,ih,rps14Doubled]

/-- The complete fixed-program separation at every unary input and safe root. -/
theorem rps14Fixed_separation (j : Nat) (s : Tree) {M : Memo} (hM : MemoOK M) :
    rps14Check rps14Double=true ∧
    (∃ n M', EvalMS .app M (rps14Compile rps14Double) (.fork (num j) s) (rps14Doubled s j) n M' ∧
      n ≤ 534+1076*j) ∧
    (∃ n, EvalDisp (rps14Compile rps14Double) (.fork (num j) s) (rps14Doubled s j) n ∧ 2^j ≤ n) ∧
    rps14GraphOK (rps14DoubleGraph j) ∧ rps14GraphNodes (rps14DoubleGraph j)=j ∧
    rps14GraphValue s (rps14DoubleGraph j) j=rps14Doubled s j ∧
    (rps14Doubled s j).size+1=2^j*(s.size+1) := by
  obtain ⟨hm,hb⟩ := rps14Double_memo j s hM
  obtain ⟨n,M',hn⟩ := hm
  exact ⟨rps14Double_checked,⟨n,M',hn,(hb _ _ _ hn).2⟩,rps14Double_ordinary j s,
    rps14DoubleGraph_ok j,rps14DoubleGraph_nodes j,rps14DoubleGraph_value s j,rps14Doubled_size s j⟩

end Tree
end TreeCalculus
