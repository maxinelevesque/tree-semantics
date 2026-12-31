/-
# Cumulative work without recursive stratum regeneration

The numerical recurrence below prices retained lookup, Cartesian products,
list copying, and table-spine copying. It contains no `gsc14SizedCost` calls.
The separate generation counter counts candidate roots, not evaluation steps
or allocation. Every extension generates exactly the new retained candidates.

Not proved here: polynomial search time, heap allocation/live/peak bounds,
a universal strict speedup, or a funded-bot improvement. Uncompiled source.
-/
import TreeCalculus.GatSearch15Runtime

namespace TreeCalculus
namespace Gat

def r15SearchCachedSplitCost : Nat → Nat → Nat
  | 0, _ => 100
  | i+1,j => r15SearchLookupCost (i+1)+r15SearchLookupCost (j+1)+
    r15SearchCachedSplitCost i (j+1)+
    gsuPairsCost (gsc14SizedCount (j+1)) (gsc14SizedCount (i+1))+
    100*(gsc14SizedCount (i+1)*gsc14SizedCount (j+1)+1)+1000

theorem r15SearchSplitCost_rows (n i j : Nat) (h : i+j+1 ≤ n) :
    r15SearchSplitCost (r15SearchRows n) i j = r15SearchCachedSplitCost i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    simp only [r15SearchSplitCost,r15SearchCachedSplitCost,
      r15SearchRows_lookup n (i+1) (by omega),r15SearchRows_lookup n (j+1) (by omega),
      gsc14Sized_length,ih (j+1) (by omega)]

/-- Generate row `n+1`; every recursive size request is a charged lookup. -/
def r15SearchRowBudget : Nat → Nat
  | 0 => 100
  | n+1 => r15SearchLookupCost (n+1)+r15SearchCachedSplitCost n 0+
    200*(gsc14SizedCount (n+1)+1)+1000

theorem r15SearchNextCost_rows (n : Nat) :
    r15SearchNextCost (r15SearchRows n) n = r15SearchRowBudget n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [r15SearchNextCost,r15SearchRowBudget,
      r15SearchRows_lookup (n+1) (n+1) (by omega),gsc14Sized_length,
      r15SearchSplitCost_rows (n+1) n 0 (by omega)]

def r15SearchStepBudget (n : Nat) : Nat := r15SearchRowBudget n+100*(n+2)+1000

theorem r15SearchStepCost_rows (n : Nat) :
    r15SearchStepCost n (r15SearchRows n) = r15SearchStepBudget n := by
  simp only [r15SearchStepCost,r15SearchStepBudget,r15SearchNextCost_rows,r15SearchRows_length]

def r15SearchGenerateBudget (n : Nat) : Nat → Nat
  | 0 => 100
  | d+1 => r15SearchStepBudget n+r15SearchGenerateBudget (n+1) d+1000

theorem r15SearchIterCost_rows (d n : Nat) :
    r15SearchIterCost n (r15SearchRows n) d = r15SearchGenerateBudget n d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp only [r15SearchIterCost,r15SearchGenerateBudget,
      r15SearchStepCost_rows,r15SearchStep_correct,ih]

theorem r15SearchIncrement_tree (n d : Nat) : ∃ m,
    Tree.EvalC r15SearchIterT (.fork (Tree.num d) (r15SearchStateTree n (r15SearchRows n)))
      (r15SearchStateTree (n+d) (r15SearchRows (n+d))) m ∧
      m ≤ 437*r15SearchGenerateBudget n d+18 := by
  simpa only [r15SearchExtend_correct,r15SearchIterCost_rows] using
    r15SearchIter_tree d n (r15SearchRows n)

theorem r15SearchCandidates_length (n : Nat) :
    (r15SearchCandidates (r15SearchRows n)).length = gsc14AllCount n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [r15SearchCandidates_rows_succ,List.length_append,gsc14Sized_length,ih,gsc14AllCount]
    omega

def r15SearchGenerationCount (n : Nat) (rows : List (List Tree)) : Nat → Nat
  | 0 => 0
  | d+1 => (r15SearchNext rows n).length+
    r15SearchGenerationCount (n+1) (r15SearchStep n rows) d

/-- A conservation equation for actual generated candidate roots, on arbitrary stores. -/
theorem r15SearchGeneration_conservation (d n : Nat) (rows : List (List Tree)) :
    (r15SearchCandidates (r15SearchExtendRows n rows d)).length =
      (r15SearchCandidates rows).length+r15SearchGenerationCount n rows d := by
  induction d generalizing n rows with
  | zero => simp only [r15SearchExtendRows,r15SearchGenerationCount,Nat.add_zero]
  | succ d ih =>
    simp only [r15SearchExtendRows,r15SearchGenerationCount,ih,
      r15SearchCandidates_step,List.length_append]
    omega

/-- Across any interval, each candidate in the final prefix is generated once. -/
theorem r15SearchGeneration_exact (n d : Nat) :
    gsc14AllCount n+r15SearchGenerationCount n (r15SearchRows n) d = gsc14AllCount (n+d) := by
  have h := r15SearchGeneration_conservation d n (r15SearchRows n)
  rw [r15SearchExtend_correct,r15SearchCandidates_length,r15SearchCandidates_length] at h
  exact h.symm

/-- Splitting a workload at a retained checkpoint does not regenerate any candidate. -/
theorem r15SearchGeneration_resume (n d e : Nat) (rows : List (List Tree)) :
    r15SearchGenerationCount n rows (d+e) =
      r15SearchGenerationCount n rows d+
      r15SearchGenerationCount (n+d) (r15SearchExtendRows n rows d) e := by
  have h1 := r15SearchGeneration_conservation (d+e) n rows
  have h2 := r15SearchGeneration_conservation d n rows
  have h3 := r15SearchGeneration_conservation e (n+d) (r15SearchExtendRows n rows d)
  rw [r15SearchExtend_resume] at h1
  omega

/-- Existing counted runs inherit the same numerical bound by determinism. -/
theorem r15SearchIncrement_cost {n d m : Nat} {r : Tree}
    (h : Tree.EvalC r15SearchIterT
      (.fork (Tree.num d) (r15SearchStateTree n (r15SearchRows n))) r m) :
    m ≤ 437*r15SearchGenerateBudget n d+18 := by
  obtain ⟨j,hj,hb⟩ := r15SearchIncrement_tree n d
  obtain ⟨_,hm⟩ := Tree.EvalC.det h hj
  omega

end Gat
end TreeCalculus
