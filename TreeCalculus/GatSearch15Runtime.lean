/-
# Serialized incremental generation, with charged linear lookup

Functions 21--27 extend the actual checker program. No new generator function
calls the old height generator or the recursively regenerating size generator.
`Iter` receives a serialized state, uses it, and returns its extension.

Costs below count first-order run nodes. The tree-level theorems count actual
`EvalC` steps with the compiler's factor 437. Expanded store size is measured
separately in `r15SearchEncode_size`; allocation/live/peak heap claims are not
made. These sources have not yet been remotely compiled.
-/
import TreeCalculus.GatSearch15

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Input: unary address paired with an encoded table; absent rows yield `[]`. -/
def r15SearchLookupF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) .leaf .leaf (.var 1))
      (.case (.var 1) .leaf .leaf (.call 21 (.fork (.var 2) (.var 0))))
      .leaf)

/-- Input: table paired with `(i,j)`. Both children are retained-row lookups. -/
def r15SearchSplitF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf
        (.call 14 (.fork
          (.call 16 (.fork
            (.call 21 (.fork (.var 2) (.var 4)))
            (.call 21 (.fork (.stem (.var 1)) (.var 4)))))
          (.call 22 (.fork (.var 4) (.fork (.var 0) (.stem (.var 1)))))))
        .leaf))

/-- Input: `(old bound, table)`. Output: precisely the next row. -/
def r15SearchNextF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.fork .leaf .leaf)
      (.call 14 (.fork
        (.call 13 (.call 21 (.fork (.var 2) (.var 1))))
        (.call 22 (.fork (.var 1) (.fork (.var 0) .leaf)))))
      .leaf)

def r15SearchStepF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.fork (.stem (.var 1))
      (.call 14 (.fork (.var 0) (.fork (.call 23 (.var 2)) .leaf))))

/-- Input: `(number of additional strata, state)`. A fork counter is rejected. -/
def r15SearchIterF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.var 0)
      (.call 25 (.fork (.var 0) (.call 24 (.var 1)))) .leaf)

def r15SearchCollectF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 14 (.fork (.var 1) (.call 26 (.var 0))))

/-- The original Boolean acceptance loop, now fed by the retained table. -/
def r15SearchQueryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 19 (.fork (.var 5) (.fork (.var 3)
          (.fork (.var 1) (.call 26 (.var 0))))))))

/-- Same short-circuit order as `gpwAnyF`, retaining the first actual witness. -/
def r15SearchFirstF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.call 11 (.fork (.var 7) (.fork (.var 5) (.fork (.var 1) (.var 3)))))
            (.call 28 (.fork (.var 7) (.fork (.var 5) (.fork (.var 3) (.var 0)))))
            (.stem (.var 2)) .leaf))))

def r15SearchFirstQueryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 28 (.fork (.var 5) (.fork (.var 3)
          (.fork (.var 1) (.call 26 (.var 0))))))))

def r15SearchProgram : List Tree.FO := gpwProg ++
  [r15SearchLookupF,r15SearchSplitF,r15SearchNextF,r15SearchStepF,
    r15SearchIterF,r15SearchCollectF,r15SearchQueryF,r15SearchFirstF,r15SearchFirstQueryF]

theorem r15SearchLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gpwProg env e r k) : Tree.gcRunLe r15SearchProgram env e r k := by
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
    exact .call ia (by unfold r15SearchProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def r15SearchLookupCost (i : Nat) : Nat := 100*(i+1)

theorem r15SearchLookup_run : ∀ (rows : List (List Tree)) (i : Nat),
    Tree.gcRunLe r15SearchProgram [.fork (Tree.num i) (r15SearchEncode rows)] r15SearchLookupF
      (Tree.encEnv (r15SearchLookup rows i)) (r15SearchLookupCost i)
  | [], 0 => by simp only [r15SearchEncode,r15SearchLookup,r15SearchLookupCost,Tree.num]; gc_run
  | [], i+1 => by simp only [r15SearchEncode,r15SearchLookup,r15SearchLookupCost,Tree.num]; gc_run
  | row::rows, 0 => by simp only [r15SearchEncode,r15SearchLookup,r15SearchLookupCost,Tree.num]; gc_run
  | row::rows, i+1 => by
    have ih := r15SearchLookup_run rows i
    simp only [r15SearchEncode,List.map_cons,Tree.encEnv] at ih ⊢
    simp only [r15SearchLookup,r15SearchLookupCost,Tree.num] at *
    gc_run

def r15SearchSplitCost (rows : List (List Tree)) : Nat → Nat → Nat
  | 0, _ => 100
  | i+1,j => r15SearchLookupCost (i+1)+r15SearchLookupCost (j+1)+
    r15SearchSplitCost rows i (j+1)+
    gsuPairsCost (r15SearchLookup rows (j+1)).length (r15SearchLookup rows (i+1)).length+
    100*((r15SearchLookup rows (i+1)).length*(r15SearchLookup rows (j+1)).length+1)+1000

theorem r15SearchSplit_run (rows : List (List Tree)) : ∀ i j,
    Tree.gcRunLe r15SearchProgram
      [.fork (r15SearchEncode rows) (.fork (Tree.num i) (Tree.num j))] r15SearchSplitF
      (Tree.encEnv (r15SearchSplit rows i j)) (r15SearchSplitCost rows i j)
  | 0,j => by simp only [Tree.num,r15SearchSplit,r15SearchSplitCost]; gc_run
  | i+1,j => by
    have il := r15SearchLookup_run rows (i+1)
    have ir := r15SearchLookup_run rows (j+1)
    have ih := r15SearchSplit_run rows i (j+1)
    have ip := r15SearchLift (gsuPairs_cost (r15SearchLookup rows (j+1)) (r15SearchLookup rows (i+1)))
    have ia := r15SearchLift (gsuApp_cost
      ((r15SearchLookup rows (i+1)).flatMap (fun a =>
        (r15SearchLookup rows (j+1)).map (fun b => Tree.fork a b)))
      (r15SearchSplit rows i (j+1)))
    rw [gsuPairs_length] at ia
    simp only [Tree.num,r15SearchSplit,r15SearchSplitCost]
    gc_run

def r15SearchNextCost (rows : List (List Tree)) : Nat → Nat
  | 0 => 100
  | n+1 => r15SearchLookupCost (n+1)+r15SearchSplitCost rows n 0+
    200*((r15SearchLookup rows (n+1)).length+1)+1000

theorem r15SearchNext_run (rows : List (List Tree)) (n : Nat) :
    Tree.gcRunLe r15SearchProgram [r15SearchStateTree n rows] r15SearchNextF
      (Tree.encEnv (r15SearchNext rows n)) (r15SearchNextCost rows n) := by
  cases n with
  | zero => simp only [r15SearchStateTree,Tree.num,r15SearchNext,r15SearchNextCost]; gc_run
  | succ n =>
    have il := r15SearchLookup_run rows (n+1)
    have is := r15SearchSplit_run rows n 0
    have im := r15SearchLift (gsuMap_cost (r15SearchLookup rows (n+1)))
    have ia := r15SearchLift (gsuApp_cost ((r15SearchLookup rows (n+1)).map Tree.stem)
      (r15SearchSplit rows n 0))
    rw [List.length_map] at ia
    simp only [r15SearchStateTree,Tree.num,r15SearchNext,r15SearchNextCost]
    gc_run

def r15SearchStepCost (n : Nat) (rows : List (List Tree)) : Nat :=
  r15SearchNextCost rows n+100*(rows.length+1)+1000

theorem r15SearchStep_run (n : Nat) (rows : List (List Tree)) :
    Tree.gcRunLe r15SearchProgram [r15SearchStateTree n rows] r15SearchStepF
      (r15SearchStateTree (n+1) (r15SearchStep n rows)) (r15SearchStepCost n rows) := by
  have ine := r15SearchNext_run rows n
  have ia := r15SearchLift (gsuApp_cost (rows.map Tree.encEnv) [Tree.encEnv (r15SearchNext rows n)])
  simp only [List.length_map] at ia
  simp only [r15SearchStateTree,r15SearchStep,r15SearchEncode,List.map_append,List.map_cons,List.map_nil,
    r15SearchStepCost,Tree.num]
  gc_run

def r15SearchIterCost (n : Nat) (rows : List (List Tree)) : Nat → Nat
  | 0 => 100
  | d+1 => r15SearchStepCost n rows+r15SearchIterCost (n+1) (r15SearchStep n rows) d+1000

theorem r15SearchIter_run (d : Nat) (n : Nat) (rows : List (List Tree)) :
    Tree.gcRunLe r15SearchProgram [.fork (Tree.num d) (r15SearchStateTree n rows)] r15SearchIterF
      (r15SearchStateTree (n+d) (r15SearchExtendRows n rows d)) (r15SearchIterCost n rows d) := by
  induction d generalizing n rows with
  | zero => simp only [Tree.num,r15SearchExtendRows,r15SearchIterCost,Nat.add_zero]; gc_run
  | succ d ih =>
    have ist := r15SearchStep_run n rows
    have ii := ih (n+1) (r15SearchStep n rows)
    have he : n+(d+1)=(n+1)+d := by omega
    simp only [r15SearchExtendRows,r15SearchIterCost,he,Tree.num]
    gc_run

def r15SearchCollectCost : List (List Tree) → Nat
  | [] => 100
  | row::rows => r15SearchCollectCost rows+100*(row.length+1)+1000

theorem r15SearchCollect_run : ∀ rows : List (List Tree),
    Tree.gcRunLe r15SearchProgram [r15SearchEncode rows] r15SearchCollectF
      (Tree.encEnv (r15SearchCandidates rows)) (r15SearchCollectCost rows)
  | [] => by simp only [r15SearchEncode,r15SearchCandidates,r15SearchCollectCost]; gc_run
  | row::rows => by
    have ih := r15SearchCollect_run rows
    have ia := r15SearchLift (gsuApp_cost row (r15SearchCandidates rows))
    simp only [r15SearchEncode,r15SearchCandidates,List.map_cons,Tree.encEnv,List.flatten_cons,
      r15SearchCollectCost]
    gc_run

def r15SearchQueryInput (Ax kN s : Tree) (rows : List (List Tree)) : Tree :=
  .fork Ax (.fork kN (.fork s (r15SearchEncode rows)))

def r15SearchQueryCost (c : Nat) (rows : List (List Tree)) : Nat :=
  r15SearchCollectCost rows+gsuAnyCost c (r15SearchCandidates rows).length+1000

theorem r15SearchQuery_run_of_check (Ax kN s : Tree) (rows : List (List Tree)) (c : Nat)
    (hc : ∀ t ∈ r15SearchCandidates rows,
      Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
        (gtBool (gpwAccB Ax kN t s)) c) :
    Tree.gcRunLe r15SearchProgram [r15SearchQueryInput Ax kN s rows] r15SearchQueryF
      (gtBool ((r15SearchCandidates rows).any (fun t => gpwAccB Ax kN t s)))
      (r15SearchQueryCost c rows) := by
  have ic := r15SearchCollect_run rows
  have ia := r15SearchLift (gsuAny_cost Ax kN s c (r15SearchCandidates rows) hc)
  simp only [r15SearchQueryInput,r15SearchQueryCost]
  gc_run

theorem r15SearchQuery_run (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe r15SearchProgram [r15SearchQueryInput Ax kN s (r15SearchRows n)] r15SearchQueryF
      (gtBool (gpwSearch Ax n s))
      (r15SearchQueryCost (gsc14AcceptBound Ax.size kN.size n) (r15SearchRows n)) := by
  have h := r15SearchQuery_run_of_check Ax kN s (r15SearchRows n)
    (gsc14AcceptBound Ax.size kN.size n) (by
      intro t ht
      exact gsc14Accept_bound Ax kN t s _ _ (Nat.le_refl _)
        ((r15SearchCandidates_mem n t).1 ht))
  simpa only [gsc14Acc_eq,hk,r15Search_answer] using h

theorem r15SearchFirst_run (Ax kN s : Tree) (c : Nat) : ∀ ts : List Tree,
    (∀ t ∈ ts, Tree.gcRunLe gpwProg [.fork Ax (.fork kN (.fork t s))] gpwAccF
      (gtBool (gpwAccB Ax kN t s)) c) →
    Tree.gcRunLe r15SearchProgram [.fork Ax (.fork kN (.fork s (Tree.encEnv ts)))] r15SearchFirstF
      (gtOpt id (r15SearchFirst (fun t => gpwAccB Ax kN t s) ts)) (gsuAnyCost c ts.length)
  | [], _ => by simp only [r15SearchFirst,List.length_nil,gsuAnyCost]; gc_run
  | t::ts, hc => by
    have ia := r15SearchLift (hc t (by simp))
    have ih := r15SearchFirst_run Ax kN s c ts (by intro u hu; exact hc u (by simp [hu]))
    cases hb : gpwAccB Ax kN t s
    · rw [hb] at ia
      simp only [r15SearchFirst,hb,Bool.false_eq_true,↓reduceIte,List.length_cons,gsuAnyCost]
      gc_run
    · rw [hb] at ia
      simp only [r15SearchFirst,hb,↓reduceIte,List.length_cons,gsuAnyCost]
      gc_run

theorem r15SearchFirstQuery_run (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) :
    Tree.gcRunLe r15SearchProgram [r15SearchQueryInput Ax kN s (r15SearchRows n)] r15SearchFirstQueryF
      (gtOpt id (r15SearchFirst (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n))))
      (r15SearchQueryCost (gsc14AcceptBound Ax.size kN.size n) (r15SearchRows n)) := by
  have ic := r15SearchCollect_run (r15SearchRows n)
  have ia := r15SearchFirst_run Ax kN s (gsc14AcceptBound Ax.size kN.size n)
    (r15SearchCandidates (r15SearchRows n)) (by
      intro t ht
      exact gsc14Accept_bound Ax kN t s _ _ (Nat.le_refl _)
        ((r15SearchCandidates_mem n t).1 ht))
  simp only [gsc14Acc_eq,hk] at ia
  simp only [r15SearchQueryInput,r15SearchQueryCost]
  gc_run

theorem r15SearchProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    r15SearchProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : r15SearchProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def r15SearchIterT : Tree := Tree.fxEntry r15SearchProgram 25
def r15SearchQueryT : Tree := Tree.fxEntry r15SearchProgram 27
def r15SearchLookupT : Tree := Tree.fxEntry r15SearchProgram 21
def r15SearchFirstQueryT : Tree := Tree.fxEntry r15SearchProgram 29

theorem r15SearchIter_tree (d n : Nat) (rows : List (List Tree)) : ∃ m,
    Tree.EvalC r15SearchIterT (.fork (Tree.num d) (r15SearchStateTree n rows))
      (r15SearchStateTree (n+d) (r15SearchExtendRows n rows d)) m ∧
      m ≤ 437*r15SearchIterCost n rows d+18 := by
  obtain ⟨k,w,hc,hk⟩ := (r15SearchIter_run d n rows).toRunC
  have hw := (Tree.gcRunC_le (P := r15SearchProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15SearchProgram_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r15SearchProgram) (f := 25) (body := r15SearchIterF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem r15SearchLookup_tree (rows : List (List Tree)) (i : Nat) : ∃ m,
    Tree.EvalC r15SearchLookupT (.fork (Tree.num i) (r15SearchEncode rows))
      (Tree.encEnv (r15SearchLookup rows i)) m ∧ m ≤ 437*r15SearchLookupCost i+18 := by
  obtain ⟨k,w,hc,hk⟩ := (r15SearchLookup_run rows i).toRunC
  have hw := (Tree.gcRunC_le (P := r15SearchProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15SearchProgram_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r15SearchProgram) (f := 21) (body := r15SearchLookupF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem r15SearchQuery_tree (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) : ∃ m,
    Tree.EvalC r15SearchQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n))
      (gtBool (gpwSearch Ax n s)) m ∧
      m ≤ 437*r15SearchQueryCost (gsc14AcceptBound Ax.size kN.size n) (r15SearchRows n)+18 := by
  obtain ⟨k,w,hc,hk⟩ := (r15SearchQuery_run Ax kN s n hk).toRunC
  have hw := (Tree.gcRunC_le (P := r15SearchProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15SearchProgram_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r15SearchProgram) (f := 27) (body := r15SearchQueryF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem r15SearchFirstQuery_tree (Ax kN s : Tree) (n : Nat) (hk : gpwVal kN=n) : ∃ m,
    Tree.EvalC r15SearchFirstQueryT (r15SearchQueryInput Ax kN s (r15SearchRows n))
      (gtOpt id (r15SearchFirst (gpwAccept Ax n s) (r15SearchCandidates (r15SearchRows n)))) m ∧
      m ≤ 437*r15SearchQueryCost (gsc14AcceptBound Ax.size kN.size n) (r15SearchRows n)+18 := by
  obtain ⟨k,w,hc,hk⟩ := (r15SearchFirstQuery_run Ax kN s n hk).toRunC
  have hw := (Tree.gcRunC_le (P := r15SearchProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) r15SearchProgram_vars hc (by decide +kernel)).2
  have he := gcEntry_sim (P := r15SearchProgram) (f := 29) (body := r15SearchFirstQueryF) rfl hc
  exact ⟨_,he,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

/-- Constructing the canonical store is an execution, rather than an oracle premise. -/
theorem r15SearchBuild_tree (n : Nat) : ∃ m,
    Tree.EvalC r15SearchIterT (.fork (Tree.num n) (r15SearchStateTree 0 [[]]))
      (r15SearchStateTree n (r15SearchRows n)) m ∧
      m ≤ 437*r15SearchIterCost 0 [[]] n+18 := by
  have h := r15SearchIter_tree n 0 (r15SearchRows 0)
  rw [r15SearchExtend_correct] at h
  simpa only [Nat.zero_add,r15SearchRows] using h

theorem r15SearchIter_malformed (state a b : Tree) :
    Tree.gcRunLe r15SearchProgram [.fork (.fork a b) state] r15SearchIterF .leaf 100 := by gc_run

end Gat
end TreeCalculus
