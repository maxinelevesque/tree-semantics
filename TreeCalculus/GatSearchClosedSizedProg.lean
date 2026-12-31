/-
# A compiled generator for exact-size proof strata

The new first-order functions directly generate stems and size splits. They
reuse the old program's list primitives but never call its height generator.
The cumulative generator takes a unary size bound. The replacement search
also receives the original binary grade numeral; their numeric budgets are
related in the correctness theorem.

* **`gsc14Sized_run`** and **`gsc14Split_run`** bound actual generator runs.
* **`gsc14SizedAll_run`** bounds cumulative generation.

Not proved here. Unary and binary budget inputs are distinct representations;
this is not a claim that changing only the original search entry preserves
its input encoding.
-/
import TreeCalculus.GatSearchClosedSized
import TreeCalculus.GatSearchClosedBound

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gsc14SizedF : Tree.FO :=
  .case (.var 0) .leaf
    (.case (.var 0) (.fork .leaf .leaf)
      (.call 14 (.fork
        (.call 13 (.call 21 (.var 1)))
        (.call 22 (.fork (.var 0) .leaf))))
      .leaf)
    .leaf

def gsc14SplitF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf
      (.call 14 (.fork
        (.call 16 (.fork (.call 21 (.var 2)) (.call 21 (.stem (.var 1)))))
        (.call 22 (.fork (.var 0) (.stem (.var 1))))))
      .leaf)

def gsc14SizedAllF : Tree.FO :=
  .case (.var 0) .leaf
    (.call 14 (.fork (.call 21 (.var 1)) (.call 23 (.var 0))))
    .leaf

def gsc14SizedSearchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 19 (.fork (.var 5) (.fork (.var 3)
          (.fork (.var 0) (.call 23 (.var 1))))))))

def gsc14SizedProgram : List Tree.FO :=
  gpwProg ++ [gsc14SizedF,gsc14SplitF,gsc14SizedAllF,gsc14SizedSearchF]

theorem gsc14Lift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe gsc14SizedProgram env e r k := by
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
    exact .call ia (by unfold gsc14SizedProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

mutual
def gsc14SizedCost : Nat → Nat
  | 0 => 100
  | 1 => 100
  | n+2 => gsc14SizedCost (n+1)+gsc14SplitCost n 0+200*(gsc14SizedCount (n+1)+1)+1000
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

def gsc14SplitCost : Nat → Nat → Nat
  | 0,_ => 100
  | i+1,j => gsc14SizedCost (i+1)+gsc14SizedCost (j+1)+gsc14SplitCost i (j+1)+
    gsuPairsCost (gsc14SizedCount (j+1)) (gsc14SizedCount (i+1))+
    100*(gsc14SizedCount (i+1)*gsc14SizedCount (j+1)+1)+1000
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

mutual
theorem gsc14Sized_run : ∀ n,
    Tree.gcRunLe gsc14SizedProgram [Tree.num n] gsc14SizedF (Tree.encEnv (gsc14Sized n)) (gsc14SizedCost n)
  | 0 => by simp only [Tree.num,gsc14Sized,gsc14SizedCost]; gc_run
  | 1 => by simp only [Tree.num,gsc14Sized,gsc14SizedCost]; gc_run
  | n+2 => by
    have ie := gsc14Sized_run (n+1)
    have im := gsc14Lift (gsuMap_cost (gsc14Sized (n+1)))
    have isp := gsc14Split_run n 0
    have ia := gsc14Lift (gsuApp_cost ((gsc14Sized (n+1)).map Tree.stem) (gsc14Split n 0))
    simp only [List.length_map,gsc14Sized_length] at im ia
    simp only [Tree.num,gsc14Sized,gsc14SizedCost]
    gc_run
termination_by n => (n,0)
decreasing_by all_goals exact Prod.Lex.left _ _ (by omega)

theorem gsc14Split_run : ∀ i j,
    Tree.gcRunLe gsc14SizedProgram [.fork (Tree.num i) (Tree.num j)] gsc14SplitF
      (Tree.encEnv (gsc14Split i j)) (gsc14SplitCost i j)
  | 0,j => by simp only [Tree.num,gsc14Split,gsc14SplitCost]; gc_run
  | i+1,j => by
    have ie := gsc14Sized_run (i+1)
    have je := gsc14Sized_run (j+1)
    have isp := gsc14Split_run i (j+1)
    have ip := gsc14Lift (gsuPairs_cost (gsc14Sized (j+1)) (gsc14Sized (i+1)))
    have ia := gsc14Lift (gsuApp_cost
      ((gsc14Sized (i+1)).flatMap (fun a => (gsc14Sized (j+1)).map (fun b => Tree.fork a b)))
      (gsc14Split i (j+1)))
    simp only [gsuPairs_length,gsc14Sized_length] at ip ia
    simp only [Tree.num,gsc14Split,gsc14SplitCost]
    gc_run
termination_by i j => (i+j+1,i+1)
decreasing_by
  all_goals simp only [Nat.succ_eq_add_one,Nat.add_left_comm,Nat.add_comm]
  all_goals first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)
end

def gsc14SizedAllCost : Nat → Nat
  | 0 => 100
  | n+1 => gsc14SizedCost (n+1)+gsc14SizedAllCost n+100*(gsc14SizedCount (n+1)+1)+1000

theorem gsc14SizedAll_run : ∀ n,
    Tree.gcRunLe gsc14SizedProgram [Tree.num n] gsc14SizedAllF
      (Tree.encEnv (gsc14SizedAll n)) (gsc14SizedAllCost n)
  | 0 => by simp only [Tree.num,gsc14SizedAll,gsc14SizedAllCost]; gc_run
  | n+1 => by
    have ie := gsc14Sized_run (n+1)
    have ih := gsc14SizedAll_run n
    have ia := gsc14Lift (gsuApp_cost (gsc14Sized (n+1)) (gsc14SizedAll n))
    rw [gsc14Sized_length] at ia
    simp only [Tree.num,gsc14SizedAll,gsc14SizedAllCost]
    gc_run

theorem gsc14Sized_vars : ∀ (f : Nat) (body : Tree.FO), gsc14SizedProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gsc14SizedProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gsc14SizedAllT : Tree := Tree.fxEntry gsc14SizedProgram 23

theorem gsc14SizedAll_tree (n : Nat) : ∃ m,
    Tree.EvalC gsc14SizedAllT (Tree.num n) (Tree.encEnv (gsc14SizedAll n)) m ∧
      m ≤ 437*gsc14SizedAllCost n+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gsc14SizedAll_run n).toRunC
  have hw := (Tree.gcRunC_le (P := gsc14SizedProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsc14Sized_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := gsc14SizedProgram) (f := 23) (body := gsc14SizedAllF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

end Gat
end TreeCalculus
