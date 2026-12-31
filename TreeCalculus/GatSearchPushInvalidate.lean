/-
# Paid theory replacement by invalidation and native rechecking

The actual old service result supplies retained generation rows. Replacing Ax
discards its checking results, collects the retained candidates with paid list
traversals and runs the original checker under the new Ax. A closed switch entry
runs an old-theory request history, consumes its actual returned state, performs
this paid invalidation, then runs a new-theory history. Answers are separated by
the theory that checked them. A concrete negative-prefix counterexample shows
why old negative answers cannot in general survive replacement.

Not proved here: cheaper positive proof transport, partial dependency-based
invalidation, arbitrary external-state authentication, in-check suspension,
strategic improvement, or physical allocation/refinement. Source-only pending
a separately granted remote check.
-/
import TreeCalculus.GatSearchPushService

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def gspInvalidateF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.fork (.var 3) (.fork (.var 5) (.fork (.var 1)
          (.call 33 (.fork (.var 5) (.call 26 (.var 0)))))))))

/-- Input includes the actual old service output, not a supplied invariant. -/
def gspSwitchF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.fork (.var 0) (.call 45 (.fork (.var 3)
          (.call 49 (.fork (.var 5) (.var 1))))))))

def gspSwitchEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.call 50 (.fork (.var 3) (.fork (.var 0)
          (.call 48 (.fork (.var 5) (.var 1))))))))

def gspInvalidateProgram : List Tree.FO := gspServiceProgram ++
  [gspInvalidateF,gspSwitchF,gspSwitchEntryF]

theorem gspInvalidateLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gspServiceProgram env e r k) :
    Tree.gcRunLe gspInvalidateProgram env e r k := by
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
    exact .call ia (by unfold gspInvalidateProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gspInvalidateBudget (newAx : Tree) (n : Nat) : Nat :=
  r15SearchCollectCost (r15SearchRows n)+
    gspPopulateBudget newAx (r15SearchCandidates (r15SearchRows n))+2000

/-- The new cache is established by actual rechecking, without any transport
assumption about the discarded cache. Row generation is retained. -/
theorem gspInvalidate_run (oldAx newAx : Tree) (n : Nat) :
    Tree.gcRunLe gspInvalidateProgram [.fork newAx (gspServiceState oldAx n)] gspInvalidateF
      (gspServiceState newAx n) (gspInvalidateBudget newAx n) := by
  have ic := gspInvalidateLift (gspServiceLift (gspHistoryLift (gspCacheLift (gspLift
    (r15SearchCollect_run (r15SearchRows n))))))
  have ip := gspInvalidateLift (gspServiceLift (gspHistoryLift
    (gspCachePopulate_run newAx (r15SearchCandidates (r15SearchRows n)))))
  simp only [gspServiceState,r15SearchStateTree,gspCacheState,gspInvalidateBudget]
  gc_run

theorem gspSwitch_run (oldAx newAx : Tree) (n : Nat) (beforeAnswers : List (Option Tree))
    (afterRequests : List (Option (Tree × Tree))) :
    Tree.gcRunLe gspInvalidateProgram
      [.fork newAx (.fork (gspRequestsEncode afterRequests)
        (.fork (gspServiceState oldAx n) (gspAnswersEncode beforeAnswers)))] gspSwitchF
      (.fork (gspAnswersEncode beforeAnswers)
        (.fork (gspServiceState newAx (gspServiceSpec newAx n afterRequests).1)
          (gspAnswersEncode (gspServiceSpec newAx n afterRequests).2)))
      (gspInvalidateBudget newAx n+gspServiceBudget newAx n afterRequests+2000) := by
  have ii := gspInvalidate_run oldAx newAx n
  have ir := gspInvalidateLift (gspServiceRun_run newAx afterRequests n)
  gc_run

def gspSwitchInput (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree))) : Tree :=
  .fork oldAx (.fork newAx (.fork (gspRequestsEncode beforeRequests) (gspRequestsEncode afterRequests)))

def gspSwitchOutput (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree))) : Tree :=
  let before := gspServiceSpec oldAx 0 beforeRequests
  let after := gspServiceSpec newAx before.1 afterRequests
  .fork (gspAnswersEncode before.2)
    (.fork (gspServiceState newAx after.1) (gspAnswersEncode after.2))

def gspSwitchBudget (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree))) : Nat :=
  let n := (gspServiceSpec oldAx 0 beforeRequests).1
  gspServiceBudget oldAx 0 beforeRequests+gspInvalidateBudget newAx n+
    gspServiceBudget newAx n afterRequests+5000

theorem gspSwitchEntry_run (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree))) :
    Tree.gcRunLe gspInvalidateProgram [gspSwitchInput oldAx newAx beforeRequests afterRequests]
      gspSwitchEntryF (gspSwitchOutput oldAx newAx beforeRequests afterRequests)
      (gspSwitchBudget oldAx newAx beforeRequests afterRequests) := by
  have ib := gspInvalidateLift (gspServiceEntry_run oldAx beforeRequests)
  have is := gspSwitch_run oldAx newAx (gspServiceSpec oldAx 0 beforeRequests).1
    (gspServiceSpec oldAx 0 beforeRequests).2 afterRequests
  simp only [gspServiceOutput] at ib
  simp only [gspSwitchInput,gspSwitchOutput,gspSwitchBudget]
  gc_run

theorem gspInvalidateProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspInvalidateProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspInvalidateProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspInvalidateT : Tree := Tree.fxEntry gspInvalidateProgram 49
def gspSwitchT : Tree := Tree.fxEntry gspInvalidateProgram 51

theorem gspInvalidate_tree (oldAx newAx : Tree) (n : Nat) : ∃ m,
    Tree.EvalC gspInvalidateT (.fork newAx (gspServiceState oldAx n)) (gspServiceState newAx n) m ∧
      m ≤ 437*gspInvalidateBudget newAx n+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspInvalidate_run oldAx newAx n).toRunC
  have hw := (Tree.gcRunC_le (P := gspInvalidateProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspInvalidateProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspInvalidateProgram) (f := 49) (body := gspInvalidateF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspSwitch_tree (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree))) : ∃ m,
    Tree.EvalC gspSwitchT (gspSwitchInput oldAx newAx beforeRequests afterRequests)
      (gspSwitchOutput oldAx newAx beforeRequests afterRequests) m ∧
      m ≤ 437*gspSwitchBudget oldAx newAx beforeRequests afterRequests+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspSwitchEntry_run oldAx newAx beforeRequests afterRequests).toRunC
  have hw := (Tree.gcRunC_le (P := gspInvalidateProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspInvalidateProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspInvalidateProgram) (f := 51) (body := gspSwitchEntryF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspSwitch_complete (oldAx newAx : Tree)
    (beforeRequests afterRequests : List (Option (Tree × Tree)))
    (hb : gspServiceValid 0 beforeRequests)
    (ha : gspServiceValid (gspServiceSpec oldAx 0 beforeRequests).1 afterRequests) :
    gspServiceCorrect oldAx 0 beforeRequests (gspServiceSpec oldAx 0 beforeRequests).2 ∧
    gspServiceCorrect newAx (gspServiceSpec oldAx 0 beforeRequests).1 afterRequests
      (gspServiceSpec newAx (gspServiceSpec oldAx 0 beforeRequests).1 afterRequests).2 :=
  ⟨gspService_complete oldAx beforeRequests 0 hb,
    gspService_complete newAx afterRequests (gspServiceSpec oldAx 0 beforeRequests).1 ha⟩

/-- An actual negative bounded-provability answer can become positive after
replacing Ax, at the SAME grade. No low-grade-rejection issue is involved. -/
theorem gspInvalidate_negative_counterexample :
    let oldAx := Tree.fork .leaf (gpwImp .leaf .leaf)
    let newAx := Tree.fork .leaf .leaf
    let p := gpwPAx (Tree.num 2) .leaf
    ¬gpwPrv oldAx p.size .leaf ∧ gpwPrv newAx p.size .leaf := by
  dsimp only
  have ht : GpwAxTrue (.fork .leaf (gpwImp .leaf .leaf)) := by
    intro n Y s h
    have he := Tree.Eval.det (Tree.ap_sound _ _ _ _ h) (Tree.Eval.k (gpwImp .leaf .leaf) Y)
    subst s
    exact fun h => h
  refine ⟨fun hp => gpwSound_prv ht hp,?_⟩
  let p := gpwPAx (Tree.num 2) .leaf
  have hc : gpwChk (.fork .leaf .leaf) .leaf p=some (.leaf,p.size) := by decide +kernel
  exact ⟨p,p.size,gpwChk_iff.1 hc,Nat.le_refl _⟩

/-- These are internally populated native caches, not arbitrary stale data.
Keeping the old negative answer across this replacement would be incorrect. -/
theorem gspInvalidate_cached_negative_counterexample :
    let oldAx := Tree.fork .leaf (gpwImp .leaf .leaf)
    let newAx := Tree.fork .leaf .leaf
    let n := (gpwPAx (Tree.num 2) .leaf).size
    (gspCacheFirst (gpwN n) .leaf
      (gspCache oldAx (r15SearchCandidates (r15SearchRows n)))).isSome=false ∧
    (gspCacheFirst (gpwN n) .leaf
      (gspCache newAx (r15SearchCandidates (r15SearchRows n)))).isSome=true := by
  dsimp only
  let n := (gpwPAx (Tree.num 2) .leaf).size
  have h := gspInvalidate_negative_counterexample
  have ho := gspCacheFirst_complete (.fork .leaf (gpwImp .leaf .leaf)) (gpwN n) .leaf n
    (by rw [gpwVal_N]; exact Nat.le_refl _)
  have hn := gspCacheFirst_complete (.fork .leaf .leaf) (gpwN n) .leaf n
    (by rw [gpwVal_N]; exact Nat.le_refl _)
  rw [gpwVal_N] at ho hn
  refine ⟨?_,hn.2 h.2⟩
  cases he : (gspCacheFirst (gpwN n) .leaf
      (gspCache (.fork .leaf (gpwImp .leaf .leaf)) (r15SearchCandidates (r15SearchRows n)))).isSome with
  | false => rfl
  | true => exact False.elim (h.1 (ho.1 he))

end Gat
end TreeCalculus
