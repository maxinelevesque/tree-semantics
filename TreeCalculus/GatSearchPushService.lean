/-
# Growing retained rows and cached checker results in one paid service

Requests interleave one-stratum extensions (`none`) and new bounded queries
(`some (grade,target)`). Extension generates its next row once from retained
rows, populates results only for that row, and pays both append traversals.
Queries pass the actual returned joint state to the next request. The closed
entry constructs the canonical empty store itself, with exact Ax/empty context.

Not proved here: external checkpoint authentication, theory migration, suspended
mid-check continuation, heap sharing/allocation, a strategic improvement, or a
physical-machine refinement. Source-only until separately remotely checked.
-/
import TreeCalculus.GatSearchPushHistory

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def gspServiceState (Ax : Tree) (n : Nat) : Tree :=
  .fork (r15SearchStateTree n (r15SearchRows n))
    (gspCacheState Ax n (gspCache Ax (r15SearchCandidates (r15SearchRows n))))

/-- Calls Next once, then supplies its actual row to Pack. -/
def gspServiceStepF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 43 (.fork (.var 2) (.call 23 (.var 1))))

def gspServicePackF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 2) .leaf .leaf
          (.case (.var 0) .leaf .leaf
            (.fork
              (.fork (.stem (.var 5))
                (.call 14 (.fork (.var 4) (.fork (.var 8) .leaf))))
              (.fork (.var 3) (.fork (.stem (.var 5))
                (.call 14 (.fork (.var 0) (.call 33 (.fork (.var 3) (.var 8))))))))))))

/-- Ask supplies the exact returned cache state, alongside the retained rows. -/
def gspServiceAskF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.call 37 (.fork (.var 5) (.fork (.var 3) (.var 0))))
          .leaf .leaf (.fork (.fork (.var 3) (.var 1)) (.var 0)))))

def gspServiceRunF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.fork (.var 0) .leaf) .leaf
      (.case (.var 1)
        (.call 45 (.fork (.var 0) (.call 42 (.var 2))))
        (.case (.var 0) .leaf .leaf
          (.call 46 (.fork (.var 3)
            (.call 44 (.fork (.var 1) (.fork (.var 0) (.var 5))))))) .leaf))

def gspServiceBindF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 47 (.fork (.var 0) (.call 45 (.fork (.var 3) (.var 1))))))

def gspServiceJoinF : Tree.FO := gspHistoryJoinF

/-- No arbitrary store or correctness flag is accepted by this closed entry. -/
def gspServiceEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.call 45 (.fork (.var 0)
      (.fork (.fork .leaf (.fork .leaf .leaf))
        (.fork (.var 1) (.fork .leaf .leaf)))))

def gspServiceProgram : List Tree.FO := gspHistoryProgram ++
  [gspServiceStepF,gspServicePackF,gspServiceAskF,gspServiceRunF,
    gspServiceBindF,gspServiceJoinF,gspServiceEntryF]

theorem gspServiceLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gspHistoryProgram env e r k) :
    Tree.gcRunLe gspServiceProgram env e r k := by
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
    exact .call ia (by unfold gspServiceProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gspServicePackBudget (Ax : Tree) (n : Nat) : Nat :=
  100*(n+2)+100*(gsc14AllCount n+1)+gspPopulateBudget Ax (gsc14Sized (n+1))+4000

theorem gspServicePack_run (Ax : Tree) (n : Nat) :
    Tree.gcRunLe gspServiceProgram
      [.fork (gspServiceState Ax n) (Tree.encEnv (gsc14Sized (n+1)))] gspServicePackF
      (gspServiceState Ax (n+1)) (gspServicePackBudget Ax n) := by
  have ia := gspServiceLift (gspHistoryLift (gspCacheLift (gspLift
    (r15SearchLift (gsuApp_cost ((r15SearchRows n).map Tree.encEnv)
      [Tree.encEnv (gsc14Sized (n+1))])))))
  simp only [List.length_map,r15SearchRows_length] at ia
  have ip := gspServiceLift (gspHistoryLift (gspCachePopulate_run Ax (gsc14Sized (n+1))))
  have ic := gspServiceLift (gspHistoryLift (gspCacheLift (gspLift
    (r15SearchLift (gsuApp_cost
      ((gspCache Ax (r15SearchCandidates (r15SearchRows n))).map
        (fun pr => Tree.fork pr.1 pr.2))
      ((gspCache Ax (gsc14Sized (n+1))).map (fun pr => Tree.fork pr.1 pr.2)))))))
  simp only [List.length_map,gspCache,List.length_map,r15SearchCandidates_length] at ic
  simp only [gspServiceState,gspCacheState,r15SearchCandidates_rows_succ,gspCache_append]
  simp only [gspCacheEncode,r15SearchStateTree,r15SearchEncode,
    r15SearchRows,List.map_append,List.map_cons,List.map_nil,Tree.num,gspServicePackBudget]
  gc_run

def gspServiceStepBudget (Ax : Tree) (n : Nat) : Nat :=
  r15SearchRowBudget n+gspServicePackBudget Ax n+1000

theorem gspServiceStep_run (Ax : Tree) (n : Nat) :
    Tree.gcRunLe gspServiceProgram [gspServiceState Ax n] gspServiceStepF
      (gspServiceState Ax (n+1)) (gspServiceStepBudget Ax n) := by
  have ig := gspServiceLift (gspHistoryLift (gspCacheLift (gspLift
    (r15SearchNext_run (r15SearchRows n) n))))
  rw [r15SearchNext_correct,r15SearchNextCost_rows] at ig
  have ip := gspServicePack_run Ax n
  simp only [gspServiceState,gspServiceStepBudget]
  gc_run

theorem gspServiceAsk_run (Ax kN s : Tree) (n : Nat) :
    Tree.gcRunLe gspServiceProgram [gspCacheAskInput kN s (gspServiceState Ax n)] gspServiceAskF
      (.fork (gspServiceState Ax n)
        (gtOpt id (gspCacheFirst kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n))))))
      (gspCacheFirstBudget kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n)))+2000) := by
  have iq := gspServiceLift (gspHistoryLift
    (gspCacheAsk_run Ax kN s n (gspCache Ax (r15SearchCandidates (r15SearchRows n)))))
  simp only [gspCacheAskInput,gspServiceState]
  gc_run

def gspRequestsEncode (rs : List (Option (Tree × Tree))) : Tree :=
  Tree.encEnv (rs.map (fun r => match r with
    | none => .leaf
    | some (kN,s) => .stem (.fork kN s)))

def gspServiceSpec (Ax : Tree) (n : Nat) : List (Option (Tree × Tree)) → Nat × List (Option Tree)
  | [] => (n,[])
  | none::rs => gspServiceSpec Ax (n+1) rs
  | some (kN,s)::rs =>
    let p := gspServiceSpec Ax n rs
    (p.1,gspCacheFirst kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n))) :: p.2)

def gspServiceBudget (Ax : Tree) (n : Nat) : List (Option (Tree × Tree)) → Nat
  | [] => 1000
  | none::rs => gspServiceStepBudget Ax n+gspServiceBudget Ax (n+1) rs+2000
  | some (kN,s)::rs =>
    gspCacheFirstBudget kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n)))+
      gspServiceBudget Ax n rs+5000

theorem gspServiceJoin_run (state answer : Tree) (answers : List (Option Tree)) :
    Tree.gcRunLe gspServiceProgram [.fork answer (.fork state (gspAnswersEncode answers))]
      gspServiceJoinF (.fork state (.fork answer (gspAnswersEncode answers))) 1000 := by
  gc_run

theorem gspServiceRun_run (Ax : Tree) : ∀ (rs : List (Option (Tree × Tree))) (n : Nat),
    Tree.gcRunLe gspServiceProgram [.fork (gspRequestsEncode rs) (gspServiceState Ax n)]
      gspServiceRunF
      (.fork (gspServiceState Ax (gspServiceSpec Ax n rs).1)
        (gspAnswersEncode (gspServiceSpec Ax n rs).2)) (gspServiceBudget Ax n rs)
  | [],n => by
    simp only [gspRequestsEncode,gspServiceSpec,gspServiceBudget,gspAnswersEncode,
      List.map_nil,Tree.encEnv]
    gc_run
  | none::rs,n => by
    have is := gspServiceStep_run Ax n
    have ir := gspServiceRun_run Ax rs (n+1)
    simp only [gspRequestsEncode,gspServiceSpec,gspServiceBudget,List.map_cons,Tree.encEnv]
    gc_run
  | some (kN,s)::rs,n => by
    have iq := gspServiceAsk_run Ax kN s n
    have ir := gspServiceRun_run Ax rs n
    have ij := gspServiceJoin_run (gspServiceState Ax (gspServiceSpec Ax n rs).1)
      (gtOpt id (gspCacheFirst kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n)))))
      (gspServiceSpec Ax n rs).2
    have ib : Tree.gcRunLe gspServiceProgram
        [.fork (gspRequestsEncode rs) (.fork (gspServiceState Ax n)
          (gtOpt id (gspCacheFirst kN s (gspCache Ax (r15SearchCandidates (r15SearchRows n))))))]
        gspServiceBindF
        (.fork (gspServiceState Ax (gspServiceSpec Ax n rs).1)
          (gspAnswersEncode (gspServiceSpec Ax n (some (kN,s)::rs)).2))
        (gspServiceBudget Ax n rs+2000) := by
      simp only [gspServiceSpec,gspAnswersEncode,List.map_cons,Tree.encEnv]
      gc_run
    simp only [gspRequestsEncode,gspServiceSpec,gspServiceBudget,List.map_cons,Tree.encEnv]
    gc_run

def gspServiceInput (Ax : Tree) (rs : List (Option (Tree × Tree))) : Tree :=
  .fork Ax (gspRequestsEncode rs)

def gspServiceOutput (Ax : Tree) (rs : List (Option (Tree × Tree))) : Tree :=
  .fork (gspServiceState Ax (gspServiceSpec Ax 0 rs).1)
    (gspAnswersEncode (gspServiceSpec Ax 0 rs).2)

theorem gspServiceEntry_run (Ax : Tree) (rs : List (Option (Tree × Tree))) :
    Tree.gcRunLe gspServiceProgram [gspServiceInput Ax rs] gspServiceEntryF
      (gspServiceOutput Ax rs) (gspServiceBudget Ax 0 rs+1000) := by
  have ir := gspServiceRun_run Ax rs 0
  simp only [gspServiceState,r15SearchStateTree,r15SearchRows,r15SearchEncode,gspCacheState,
    gspCache,gspCacheEncode,r15SearchCandidates,List.flatten_cons,List.flatten_nil,
    List.nil_append,List.map_cons,List.map_nil,Tree.num,Tree.encEnv] at ir
  simp only [gspServiceInput,gspServiceOutput]
  gc_run

theorem gspServiceProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspServiceProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspServiceProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspServiceT : Tree := Tree.fxEntry gspServiceProgram 48

theorem gspService_tree (Ax : Tree) (rs : List (Option (Tree × Tree))) : ∃ m,
    Tree.EvalC gspServiceT (gspServiceInput Ax rs) (gspServiceOutput Ax rs) m ∧
      m ≤ 437*(gspServiceBudget Ax 0 rs+1000)+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspServiceEntry_run Ax rs).toRunC
  have hw := (Tree.gcRunC_le (P := gspServiceProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspServiceProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspServiceProgram) (f := 48) (body := gspServiceEntryF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

/-- Actual closed-entry outputs contain both canonical stores under unchanged
Ax. This is derived from construction and returned-state threading. -/
theorem gspService_exact (Ax r : Tree) (rs : List (Option (Tree × Tree))) :
    Tree.Eval gspServiceT (gspServiceInput Ax rs) r ↔ r=gspServiceOutput Ax rs := by
  obtain ⟨m,hm,_⟩ := gspService_tree Ax rs
  constructor
  · intro h; exact Tree.Eval.det h hm.eval
  · intro h; rw [h]; exact hm.eval

def gspServiceValid (n : Nat) : List (Option (Tree × Tree)) → Prop
  | [] => True
  | none::rs => gspServiceValid (n+1) rs
  | some (kN,_)::rs => gpwVal kN≤n ∧ gspServiceValid n rs

def gspServiceCorrect (Ax : Tree) (n : Nat) :
    List (Option (Tree × Tree)) → List (Option Tree) → Prop
  | [],[] => True
  | none::rs,answers => gspServiceCorrect Ax (n+1) rs answers
  | some (kN,s)::rs,answer::answers =>
    (answer.isSome=true ↔ gpwPrv Ax (gpwVal kN) s) ∧ gspServiceCorrect Ax n rs answers
  | _,_ => False

theorem gspService_complete (Ax : Tree) : ∀ (rs : List (Option (Tree × Tree))) (n : Nat),
    gspServiceValid n rs → gspServiceCorrect Ax n rs (gspServiceSpec Ax n rs).2
  | [],n,_ => True.intro
  | none::rs,n,h => gspService_complete Ax rs (n+1) h
  | some (kN,s)::rs,n,h =>
    ⟨gspCacheFirst_complete Ax kN s n h.1,gspService_complete Ax rs n h.2⟩

/-- Root certificates supplied to Populate, in actual request order. Queries
contribute no checker population. This is separate from total paid rule count. -/
def gspServiceChecked (n : Nat) : List (Option (Tree × Tree)) → List Tree
  | [] => []
  | none::rs => gsc14Sized (n+1)++gspServiceChecked (n+1) rs
  | some _::rs => gspServiceChecked n rs

theorem gspServiceChecked_prefix (Ax : Tree) :
    ∀ (rs : List (Option (Tree × Tree))) (n : Nat),
    r15SearchCandidates (r15SearchRows n)++gspServiceChecked n rs =
      r15SearchCandidates (r15SearchRows (gspServiceSpec Ax n rs).1)
  | [],n => by simp only [gspServiceChecked,gspServiceSpec,List.append_nil]
  | none::rs,n => by
    simpa only [gspServiceChecked,gspServiceSpec,← List.append_assoc,
      ← r15SearchCandidates_rows_succ] using gspServiceChecked_prefix Ax rs (n+1)
  | some (kN,s)::rs,n => gspServiceChecked_prefix Ax rs n

theorem gspServiceChecked_nodup (rs : List (Option (Tree × Tree))) :
    (gspServiceChecked 0 rs).Nodup := by
  have he := gspServiceChecked_prefix .leaf rs 0
  have hn := r15SearchCandidates_nodup (gspServiceSpec .leaf 0 rs).1
  rw [← he] at hn
  exact (List.nodup_append.1 hn).2.1

theorem gspServiceChecked_count (rs : List (Option (Tree × Tree))) :
    (gspServiceChecked 0 rs).length=gsc14AllCount (gspServiceSpec .leaf 0 rs).1 := by
  have he := congrArg List.length (gspServiceChecked_prefix .leaf rs 0)
  simpa only [List.length_append,r15SearchCandidates_length,gsc14AllCount,
    Nat.zero_add] using he

def gspServiceExampleRequests : List (Option (Tree × Tree)) :=
  [none,none,none,none,some (gpwN 4,r15SearchKTarget),none,
    some (gpwN 5,r15SearchKTarget),some (gpwN 5,.leaf)]

theorem gspService_example_valid : gspServiceValid 0 gspServiceExampleRequests := by
  simp [gspServiceValid,gspServiceExampleRequests,gpwVal_N]

theorem gspService_example_spec :
    gspServiceSpec .leaf 0 gspServiceExampleRequests=(5,[none,some (gpwPK .leaf .leaf),none]) := by
  simp [gspServiceSpec,gspServiceExampleRequests,gspCacheFirst,gspCache,gspCachedAccept,
    r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

def gspServiceExampleOutput : Tree :=
  .fork (gspServiceState .leaf 5) (gspAnswersEncode [none,some (gpwPK .leaf .leaf),none])

set_option maxHeartbeats 20000000 in
theorem gspService_example_weighted :
    Tree.gcFOW gspServiceProgram 200 [gspServiceInput .leaf gspServiceExampleRequests]
      gspServiceEntryF=some (gspServiceExampleOutput,4076,483697) := by
  simp [gspServiceExampleOutput,gspServiceState,gspCacheState,gspCacheEncode,gspCache,
    r15SearchStateTree,r15SearchEncode,gspAnswersEncode,r15SearchCandidates,r15SearchRows,
    gsc14Sized,gsc14Split] <;> decide +kernel

/-- A negative query at bound4, extension, positive query at5 and another
negative target. All answers come from one closed paid threaded execution. -/
theorem gspService_example_paid : ∃ m,
    Tree.EvalC gspServiceT (gspServiceInput .leaf gspServiceExampleRequests)
      (.fork (gspServiceState .leaf 5)
        (gspAnswersEncode [none,some (gpwPK .leaf .leaf),none])) m ∧
      m ≤ 437*(gspServiceBudget .leaf 0 gspServiceExampleRequests+1000)+18 := by
  simpa only [gspServiceOutput,gspService_example_spec] using
    gspService_tree .leaf gspServiceExampleRequests

theorem gspService_example_exact_paid :
    Tree.EvalC gspServiceT (gspServiceInput .leaf gspServiceExampleRequests)
      gspServiceExampleOutput 483715 := by
  have h := Tree.gcFOW_sound gspServiceProgram 200
    [gspServiceInput .leaf gspServiceExampleRequests] gspServiceEntryF
    gspServiceExampleOutput 4076 483697 gspService_example_weighted
  exact gcEntry_sim (P := gspServiceProgram) (f := 48) (body := gspServiceEntryF) rfl h

end Gat
end TreeCalculus
