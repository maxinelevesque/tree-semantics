/-
# One compiled retained search controller

Build a store, query it, and after failure extend that same store and query
again, for a runtime number of rounds. The terminal output retains its actual
state and first witness. The cold control explicitly rebuilds from zero after
failure. No old bot code is changed. Uncompiled continuation.
-/
import TreeCalculus.GatSearch15Costs
import TreeCalculus.GatSearch15Examples

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def r15SearchControllerLoopF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 9) (.fork (.var 2) (.call 29 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.case (.call 29 (.fork (.var 8) (.fork (.var 6) (.fork (.var 4) (.var 1))))) (.call 30 (.fork (.var 0) (.fork (.var 8) (.fork (.call 1 (.var 6)) (.fork (.var 4) (.call 24 (.var 3))))))) (.fork (.var 4) (.stem (.var 0))) .leaf) .leaf))))))

def r15SearchControllerEntryF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 30 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.call 25 (.fork (.var 0) (.fork .leaf (.fork .leaf .leaf)))))))))))))

def r15SearchControllerColdLoopF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 9) (.fork (.var 2) (.call 29 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))) (.case (.call 29 (.fork (.var 8) (.fork (.var 6) (.fork (.var 4) (.var 1))))) (.call 32 (.fork (.var 0) (.fork (.var 8) (.fork (.call 1 (.var 6)) (.fork (.var 4) (.call 25 (.fork (.stem (.var 2)) (.fork .leaf (.fork .leaf .leaf))))))))) (.fork (.var 4) (.stem (.var 0))) .leaf) .leaf))))))

def r15SearchControllerColdEntryF : Tree.FO :=
  (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.case (.var 0) .leaf .leaf (.call 32 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.fork (.var 1) (.call 25 (.fork (.var 0) (.fork .leaf (.fork .leaf .leaf)))))))))))))

def r15SearchControllerProgram : List Tree.FO := r15SearchProgram ++
  [r15SearchControllerLoopF,r15SearchControllerEntryF,
    r15SearchControllerColdLoopF,r15SearchControllerColdEntryF]

theorem r15SearchControllerLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe r15SearchProgram env e r k) :
    Tree.gcRunLe r15SearchControllerProgram env e r k := by
  induction h with
  | var hv => exact .var hv
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    have hi := (List.getElem?_eq_some_iff.mp hf).1
    exact .call ia (by unfold r15SearchControllerProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def r15SearchControllerWitness (Ax s : Tree) (n : Nat) : Option Tree :=
  r15SearchFirst (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n))

def r15SearchControllerSpec (Ax s : Tree) (n : Nat) : Nat → Nat × Option Tree
  | 0 => (n,r15SearchControllerWitness Ax s n)
  | d+1 => match r15SearchControllerWitness Ax s n with
    | none => r15SearchControllerSpec Ax s (n+1) d
    | some t => (n,some t)

def r15SearchControllerOutput (p : Nat × Option Tree) : Tree :=
  .fork (r15SearchStateTree p.1 (r15SearchRows p.1)) (gtOpt id p.2)

def r15SearchControllerLoopInput (Ax kN s : Tree) (d n : Nat) : Tree :=
  .fork (Tree.num d) (.fork Ax (.fork kN (.fork s (r15SearchStateTree n (r15SearchRows n)))))

/-- No retained data is accepted by the entry: it constructs every initial row. -/
def r15SearchControllerInput (Ax kN s : Tree) (d n : Nat) : Tree :=
  .fork (Tree.num d) (.fork Ax (.fork kN (.fork s (Tree.num n))))

def r15SearchControllerQueryBudget (Ax kN : Tree) (n : Nat) : Nat :=
  r15SearchQueryCost (gsc14AcceptBound Ax.size kN.size n) (r15SearchRows n)

/-- Includes checks, flattening, extension, grade increment and loop overhead.
Both branches are budgeted; successful early termination may cost less. -/
def r15SearchControllerLoopBudget (Ax kN : Tree) (n : Nat) : Nat → Nat
  | 0 => r15SearchControllerQueryBudget Ax kN n+2000
  | d+1 => r15SearchControllerQueryBudget Ax kN n+r15SearchStepBudget n+
    100*(Tree.gcSz kN+1)+r15SearchControllerLoopBudget Ax (gpwInc kN) (n+1) d+2000

def r15SearchControllerBudget (Ax kN : Tree) (d n : Nat) : Nat :=
  r15SearchGenerateBudget 0 n+r15SearchControllerLoopBudget Ax kN n d+2000

theorem r15SearchControllerLoop_run (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe r15SearchControllerProgram [r15SearchControllerLoopInput Ax kN s d n]
      r15SearchControllerLoopF (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d))
      (r15SearchControllerLoopBudget Ax kN n d) := by
  induction d generalizing n kN with
  | zero =>
    have iq := r15SearchControllerLift (r15SearchFirstQuery_run Ax kN s n hk)
    simp only [r15SearchControllerLoopInput,r15SearchControllerOutput,r15SearchControllerSpec,
      r15SearchControllerWitness,r15SearchControllerLoopBudget,r15SearchControllerQueryBudget,
      r15SearchStateTree,Tree.num]
    gc_run
  | succ d ih =>
    have iq := r15SearchControllerLift (r15SearchFirstQuery_run Ax kN s n hk)
    change Tree.gcRunLe _ _ _ (gtOpt id (r15SearchControllerWitness Ax s n)) _ at iq
    have is := r15SearchControllerLift (r15SearchStep_run n (r15SearchRows n))
    rw [r15SearchStep_correct,r15SearchStepCost_rows] at is
    have ii := r15SearchControllerLift (r15SearchLift (gsuInc_cost kN))
    have ir := ih (gpwInc kN) (n+1) (by rw [gpwInc_val,hk])
    cases hw : r15SearchControllerWitness Ax s n with
    | none =>
      rw [hw] at iq
      simp only [r15SearchControllerLoopInput,r15SearchControllerOutput,r15SearchControllerSpec,hw,
        r15SearchControllerLoopBudget,r15SearchControllerQueryBudget,r15SearchStateTree,Tree.num]
      gc_run
    | some t =>
      rw [hw] at iq
      simp only [r15SearchControllerLoopInput,r15SearchControllerOutput,r15SearchControllerSpec,hw,
        r15SearchControllerLoopBudget,r15SearchControllerQueryBudget,r15SearchStateTree,Tree.num]
      gc_run

theorem r15SearchController_run (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe r15SearchControllerProgram [r15SearchControllerInput Ax kN s d n]
      r15SearchControllerEntryF (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d))
      (r15SearchControllerBudget Ax kN d n) := by
  have ib := r15SearchControllerLift (r15SearchIter_run n 0 (r15SearchRows 0))
  rw [r15SearchExtend_correct,r15SearchIterCost_rows] at ib
  simp only [Nat.zero_add,r15SearchRows] at ib
  have il := r15SearchControllerLoop_run Ax kN s d n hk
  simp only [r15SearchControllerInput,r15SearchControllerBudget]
  gc_run

theorem r15SearchController_vars : ∀ (f : Nat) (body : Tree.FO),
    r15SearchControllerProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : r15SearchControllerProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def r15SearchControllerT : Tree := Tree.fxEntry r15SearchControllerProgram 31
def r15SearchControllerColdT : Tree := Tree.fxEntry r15SearchControllerProgram 33

theorem r15SearchController_tree (Ax kN s : Tree) (d n : Nat) (hk : gpwVal kN=n) : ∃ m,
    Tree.EvalC r15SearchControllerT (r15SearchControllerInput Ax kN s d n)
      (r15SearchControllerOutput (r15SearchControllerSpec Ax s n d)) m ∧
      m ≤ 437*r15SearchControllerBudget Ax kN d n+18 := by
  obtain ⟨k,w,hc,hk⟩ := (r15SearchController_run Ax kN s d n hk).toRunC
  have hw := (Tree.gcRunC_le (P := r15SearchControllerProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15SearchController_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r15SearchControllerProgram) (f := 31)
    (body := r15SearchControllerEntryF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem r15SearchController_exact (Ax kN s r : Tree) (d n : Nat) (hk : gpwVal kN=n) :
    Tree.Eval r15SearchControllerT (r15SearchControllerInput Ax kN s d n) r ↔
      r=r15SearchControllerOutput (r15SearchControllerSpec Ax s n d) := by
  obtain ⟨m,hm,_⟩ := r15SearchController_tree Ax kN s d n hk
  constructor
  · intro h; exact Tree.Eval.det h hm.eval
  · intro h; rw [h]; exact hm.eval

theorem r15SearchController_cost {Ax kN s r : Tree} {d n m : Nat} (hk : gpwVal kN=n)
    (h : Tree.EvalC r15SearchControllerT (r15SearchControllerInput Ax kN s d n) r m) :
    m ≤ 437*r15SearchControllerBudget Ax kN d n+18 := by
  obtain ⟨j,hj,hb⟩ := r15SearchController_tree Ax kN s d n hk
  obtain ⟨_,hm⟩ := Tree.EvalC.det h hj
  omega

end Gat
end TreeCalculus
