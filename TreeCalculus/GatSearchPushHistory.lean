/-
# One closed paid cache service for a finite changing-query history

The entry constructs all canonical rows and checker results, then executes the
queries in order. Each actual Ask result supplies the state used by the next
query. A request supplies grade and target only, retaining the literal stored
Ax/empty-context identity. Query execution calls equality and grade comparison,
not the proof checker. Target comparisons, state routing and packaging are paid.

Not proved here: arbitrary external-state authentication, cache extension across
larger bounds, theory transport/invalidation, suspended checks, an intensional
strategic agent, or heap/physical-machine resource bounds. Remote check pending.
-/
import TreeCalculus.GatSearchPushCache

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gspQueriesEncode (qs : List (Tree × Tree)) : Tree :=
  Tree.encEnv (qs.map (fun q => Tree.fork q.1 q.2))

def gspHistory (cs : List (Tree × Tree)) : List (Tree × Tree) → List (Option Tree)
  | [] => []
  | (kN,s)::qs => gspCacheFirst kN s cs :: gspHistory cs qs

def gspAnswersEncode (rs : List (Option Tree)) : Tree := Tree.encEnv (rs.map (gtOpt id))

/-- History calls Ask first, then gives its actual returned state to Bind. -/
def gspHistoryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) (.fork (.var 0) .leaf) .leaf
      (.case (.var 1) .leaf .leaf
        (.call 39 (.fork (.var 2)
          (.call 37 (.fork (.var 1) (.fork (.var 0) (.var 4))))))))

def gspHistoryBindF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 40 (.fork (.var 0) (.call 38 (.fork (.var 3) (.var 1))))))

def gspHistoryJoinF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf (.fork (.var 1) (.fork (.var 3) (.var 0))))

def gspHistoryEntryF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.call 38 (.fork (.var 0) (.call 36 (.fork (.var 3) (.var 1))))))

def gspHistoryProgram : List Tree.FO := gspCacheProgram ++
  [gspHistoryF,gspHistoryBindF,gspHistoryJoinF,gspHistoryEntryF]

theorem gspHistoryLift {env : List Tree} {e : Tree.FO} {r : Tree} {k : Nat}
    (h : Tree.gcRunLe gspCacheProgram env e r k) : Tree.gcRunLe gspHistoryProgram env e r k := by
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
    exact .call ia (by unfold gspHistoryProgram; rw [List.getElem?_append_left hi]; exact hf) ib
  | weaken _ hk ih => exact .weaken ih hk

def gspHistoryBudget (cs : List (Tree × Tree)) : List (Tree × Tree) → Nat
  | [] => 1000
  | (kN,s)::qs => gspCacheFirstBudget kN s cs+gspHistoryBudget cs qs+4000

theorem gspHistoryJoin_run (state answer : Tree) (answers : List (Option Tree)) :
    Tree.gcRunLe gspHistoryProgram [.fork answer (.fork state (gspAnswersEncode answers))]
      gspHistoryJoinF (.fork state (.fork answer (gspAnswersEncode answers))) 1000 := by
  gc_run

theorem gspHistory_run (Ax : Tree) (n : Nat) (cs : List (Tree × Tree)) : ∀ qs : List (Tree × Tree),
    Tree.gcRunLe gspHistoryProgram [.fork (gspQueriesEncode qs) (gspCacheState Ax n cs)] gspHistoryF
      (.fork (gspCacheState Ax n cs) (gspAnswersEncode (gspHistory cs qs))) (gspHistoryBudget cs qs)
  | [] => by
    simp only [gspQueriesEncode,gspHistory,gspHistoryBudget,gspAnswersEncode,List.map_nil,Tree.encEnv]
    gc_run
  | (kN,s)::qs => by
    have iq := gspHistoryLift (gspCacheAsk_run Ax kN s n cs)
    have ir := gspHistory_run Ax n cs qs
    have ij := gspHistoryJoin_run (gspCacheState Ax n cs) (gtOpt id (gspCacheFirst kN s cs))
      (gspHistory cs qs)
    have ib : Tree.gcRunLe gspHistoryProgram
        [.fork (gspQueriesEncode qs) (.fork (gspCacheState Ax n cs) (gtOpt id (gspCacheFirst kN s cs)))]
        gspHistoryBindF
        (.fork (gspCacheState Ax n cs)
          (gspAnswersEncode (gspCacheFirst kN s cs :: gspHistory cs qs)))
        (gspHistoryBudget cs qs+2000) := by
      simp only [gspAnswersEncode,List.map_cons,Tree.encEnv]
      gc_run
    simp only [gspQueriesEncode,gspHistory,gspHistoryBudget,List.map_cons,Tree.encEnv]
    gc_run

def gspHistoryInput (Ax : Tree) (n : Nat) (qs : List (Tree × Tree)) : Tree :=
  .fork Ax (.fork (Tree.num n) (gspQueriesEncode qs))

def gspHistoryServiceBudget (Ax : Tree) (n : Nat) (qs : List (Tree × Tree)) : Nat :=
  gspCacheBuildBudget Ax n+
    gspHistoryBudget (gspCache Ax (r15SearchCandidates (r15SearchRows n))) qs+1000

def gspHistoryOutput (Ax : Tree) (n : Nat) (qs : List (Tree × Tree)) : Tree :=
  let cs := gspCache Ax (r15SearchCandidates (r15SearchRows n))
  .fork (gspCacheState Ax n cs) (gspAnswersEncode (gspHistory cs qs))

theorem gspHistoryEntry_run (Ax : Tree) (n : Nat) (qs : List (Tree × Tree)) :
    Tree.gcRunLe gspHistoryProgram [gspHistoryInput Ax n qs] gspHistoryEntryF
      (gspHistoryOutput Ax n qs) (gspHistoryServiceBudget Ax n qs) := by
  have ib := gspHistoryLift (gspCacheBuild_run Ax n)
  have ih := gspHistory_run Ax n (gspCache Ax (r15SearchCandidates (r15SearchRows n))) qs
  simp only [gspHistoryInput,gspHistoryOutput,gspHistoryServiceBudget]
  gc_run

theorem gspHistoryProgram_vars : ∀ (f : Nat) (body : Tree.FO),
    gspHistoryProgram[f]?=some body → Tree.gcVarsLe 30 body=true := by
  intro f body h
  have hall : gspHistoryProgram.all (Tree.gcVarsLe 30)=true := by decide +kernel
  exact List.all_eq_true.1 hall body (List.mem_of_getElem? h)

def gspHistoryT : Tree := Tree.fxEntry gspHistoryProgram 41

theorem gspHistory_tree (Ax : Tree) (n : Nat) (qs : List (Tree × Tree)) : ∃ m,
    Tree.EvalC gspHistoryT (gspHistoryInput Ax n qs) (gspHistoryOutput Ax n qs) m ∧
      m ≤ 437*gspHistoryServiceBudget Ax n qs+18 := by
  obtain ⟨k,w,hc,hk⟩ := (gspHistoryEntry_run Ax n qs).toRunC
  have hw := (Tree.gcRunC_le (P := gspHistoryProgram) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gspHistoryProgram_vars hc (by decide +kernel)).2
  have ht := gcEntry_sim (P := gspHistoryProgram) (f := 41) (body := gspHistoryEntryF) rfl hc
  exact ⟨_,ht,by have hm := Nat.mul_le_mul_left 437 hk; omega⟩

theorem gspHistory_exact (Ax r : Tree) (n : Nat) (qs : List (Tree × Tree)) :
    Tree.Eval gspHistoryT (gspHistoryInput Ax n qs) r ↔ r=gspHistoryOutput Ax n qs := by
  obtain ⟨m,hm,_⟩ := gspHistory_tree Ax n qs
  constructor
  · intro h; exact Tree.Eval.det h hm.eval
  · intro h; rw [h]; exact hm.eval

def gspHistoryCorrect (Ax : Tree) : List (Tree × Tree) → List (Option Tree) → Prop
  | [],[] => True
  | (kN,s)::qs,answer::answers =>
      (answer.isSome=true ↔ gpwPrv Ax (gpwVal kN) s) ∧ gspHistoryCorrect Ax qs answers
  | _,_ => False

/-- Every query answer in a bounded history is complete for its own literal
target; no prior target's negative exhaustion answer is reused. -/
theorem gspHistory_complete (Ax : Tree) (n : Nat) (qs : List (Tree × Tree))
    (hq : ∀ q ∈ qs, gpwVal q.1 ≤ n) :
    gspHistoryCorrect Ax qs
      (gspHistory (gspCache Ax (r15SearchCandidates (r15SearchRows n))) qs) := by
  revert hq
  induction qs with
  | nil => intro _; exact True.intro
  | cons q qs ih =>
    intro hq
    obtain ⟨kN,s⟩ := q
    exact ⟨gspCacheFirst_complete Ax kN s n (hq (kN,s) (by simp)),
      ih (by intro q h; exact hq q (by simp [h]))⟩

/-- Query execution has no direct call to checker 10 or population 33; its
reachable helper declarations are exactly audited, including recursive calls. -/
def gspCacheCalls (allowed : List Nat) : Tree.FO → Bool
  | .var _ | .leaf => true
  | .stem e => gspCacheCalls allowed e
  | .fork a b => gspCacheCalls allowed a && gspCacheCalls allowed b
  | .case e a b c => gspCacheCalls allowed e && gspCacheCalls allowed a &&
      gspCacheCalls allowed b && gspCacheCalls allowed c
  | .call f e => allowed.contains f && gspCacheCalls allowed e

theorem gspHistory_no_recheck :
    gspCacheCalls [0] gtEqF=true ∧
    gspCacheCalls [4] gpwZeroF=true ∧
    gspCacheCalls [4,5,6] gpwLeF=true ∧
    gspCacheCalls [4,5,6] gpwLtF=true ∧
    gspCacheCalls [0,5] gspCacheAcceptF=true ∧
    gspCacheCalls [34,35] gspCacheFirstF=true ∧
    gspCacheCalls [35] gspCacheAskF=true ∧
    gspCacheCalls [37,39] gspHistoryF=true ∧
    gspCacheCalls [38,40] gspHistoryBindF=true ∧
    gspCacheCalls [] gspHistoryJoinF=true := by decide +kernel

def gspHistoryExampleQueries : List (Tree × Tree) :=
  [(gpwN 5,r15SearchKTarget),(gpwN 5,.leaf)]

def gspHistoryExampleOutput : Tree :=
  .fork (gspCacheState .leaf 5
    (gspCache .leaf (r15SearchCandidates (r15SearchRows 5))))
    (gspAnswersEncode [some (gpwPK .leaf .leaf),none])

set_option maxHeartbeats 20000000 in
theorem gspHistory_weighted_example :
    Tree.gcFOW gspHistoryProgram 200 [gspHistoryInput .leaf 5 gspHistoryExampleQueries]
      gspHistoryEntryF = some (gspHistoryExampleOutput,3659,428444) := by
  simp [gspHistoryExampleOutput,gspCacheState,gspCacheEncode,gspCache,gspAnswersEncode,
    r15SearchCandidates,r15SearchRows,gsc14Sized,gsc14Split] <;> decide +kernel

/-- Two genuinely different questions, opposite answers, the same returned
populated cache, and an exact paid closed-entry execution including preparation. -/
theorem gspHistory_example_paid :
    Tree.EvalC gspHistoryT (gspHistoryInput .leaf 5 gspHistoryExampleQueries)
      gspHistoryExampleOutput 428462 := by
  have h := Tree.gcFOW_sound gspHistoryProgram 200
    [gspHistoryInput .leaf 5 gspHistoryExampleQueries] gspHistoryEntryF
    gspHistoryExampleOutput 3659 428444 gspHistory_weighted_example
  exact gcEntry_sim (P := gspHistoryProgram) (f := 41) (body := gspHistoryEntryF) rfl h

end Gat
end TreeCalculus
