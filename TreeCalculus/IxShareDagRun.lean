/-
# Charged execution of one copy on a shared binary heap

**`dag_eval_trace`** composes three short actual evaluator calls and the
outer S dispatcher, retaining the complete store and reverse chronological
trace. **`dag_run_counts`** computes one dispatch, 10*n*n+225*n+925 charged
steps, 42*n+256 allocated unary words, and the two fresh result cells.

Not proved here. The store is preencoded and measurement starts with empty
memo and ghost trace. Input construction and graph delivery are excluded.
Constant copying refers to address reuse: charged steps are quadratic and
allocated unary words are linear in this family.
-/
import TreeCalculus.IxShareDagCharge

namespace TreeCalculus.Ix.Share

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
/-- A real successful heap evaluation, valid for every incoming ghost trace
and dispatch counter; no costs are supplied as assumed postconditions. -/
theorem dag_eval_trace (n d : Nat) (tr : Tree.r15HeapTrace) :
    Tree.r15HeapEval 2 .app 2 (n + 3) (heapState (dagStore n) [] tr d) =
      some (n + 5, heapState (dagResultStore n) (dagMemoDone n) (dagLog n ++ tr) (d + 1)) := by
  rw [Tree.r15HeapEval]
  simp [Tree.r15HeapPrepareM, Tree.r15HeapPushM,
    Tree.r15HeapReadM, Tree.r15HeapKRootM, Tree.r15HeapConsultM, Tree.r15HeapMemoM,
    Tree.r15HeapBodyM, Tree.r15HeapSCombineM, Tree.r15HeapHoldM, Tree.r15HeapDropM,
    Tree.r15HeapRecordM, Tree.r15HeapReturnM, Tree.r15HeapPay, Tree.r15HeapCharge,
    Tree.r15HeapFixture_bind_result, Tree.r15HeapFixture_pure, heap_map_result,
    dag_leaf_fresh, dag_leaf_hit, dag_stem_fresh,
    dag_read_two, dag_read_one, dag_read_top, dag_stem_new,
    heapState, dagPrepareLog, dagLog, dagMemoDone, dagMemoOne,
    heapReturnEvent, heapRecordEvent, heapReadEvent, heapMemoEvent, heapPushEvent,
    heapHoldEvent, heapDropEvent, Tree.r15HeapMemoRead, List.append_assoc]

/-- All measured fields retain the actual constructor store. -/
structure DagObservation where
  root : Nat
  store : Tree.r15HeapStore
  dispatches : Nat
  steps : Nat
  allocatedWords : Nat
  deriving DecidableEq, Repr

def dagRunObservation (n : Nat) : Option DagObservation := do
  let (r, T) ← Tree.r15HeapEval 2 .app 2 (n + 3) { store := dagStore n }
  return ⟨r, T.store, T.dispatches,
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps T.traceRev,
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated T.traceRev⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000 in
/-- Exact evaluator charges and the two freshly allocated result constructors. -/
theorem dag_run_counts (n : Nat) :
    dagRunObservation n = some ⟨n + 5,
      .fork (n + 3) (n + 4) :: .stem (n + 3) :: dagStore n,
      1, 10 * n * n + 225 * n + 925, 42 * n + 256⟩ := by
  change dagRunObservation n = some ⟨n + 5, dagResultStore n,
    1, 10 * n * n + 225 * n + 925, 42 * n + 256⟩
  have he := dag_eval_trace n 0 []
  simp only [List.append_nil] at he
  change Tree.r15HeapEval 2 .app 2 (n + 3) { store := dagStore n } = _ at he
  unfold dagRunObservation
  rw [he]
  change some (DagObservation.mk (n + 5) (dagResultStore n) 1
    (Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagLog n))
    (Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated (dagLog n))) = _
  rw [dag_log_steps, dag_log_allocated]

end TreeCalculus.Ix.Share
