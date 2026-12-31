/-
# Exact sums of the copying application's emitted trace

**`dag_log_steps`** sums the actual reverse chronological events to
10*n*n+225*n+925 charged steps. **`dag_log_allocated`** sums allocations to
42*n+256 unary words. The event lists are composed from the three proved
inner calls and the outer dispatcher; no cost is assumed as a runtime field.

Not proved here. These sums alone do not establish that the trace executes;
IxShareDagRun proves the complete machine equation. Conversion, output
serialization, and physical peak storage are outside these counters.
-/
import TreeCalculus.IxShareDagCalls

namespace TreeCalculus.Ix.Share

def dagPrepareLog (n : Nat) : Tree.r15HeapTrace :=
  [heapMemoEvent [] 2 (n + 3), heapReadEvent (dagStore n) 1 (.stem 0),
    heapReadEvent (dagStore n) 2 (.fork 1 0),
    heapReadEvent (dagStore n) (n + 3) (dagHead n),
    heapReadEvent (dagStore n) 2 (.fork 1 0), heapPushEvent 2 (n + 3)]

/-- The reverse chronological trace of the complete actual application. -/
def dagLog (n : Nat) : Tree.r15HeapTrace :=
  [heapReturnEvent 2 (n + 3) (n + 5), heapRecordEvent 2 (n + 3) (n + 5) 1,
    heapDropEvent (n + 4), heapDropEvent (n + 4)] ++
  dagStemFreshLog n ++ [heapHoldEvent (n + 4)] ++ dagLeafHitLog n ++
  [heapReadEvent (dagStemStore n) (n + 4) (.stem (n + 3)), heapHoldEvent (n + 4)] ++
  dagLeafFreshLog n ++ [heapReadEvent (dagStore n) 1 (.stem 0)] ++ dagPrepareLog n

private theorem dag_prepare_steps (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagPrepareLog n) = 3 * tri n + 34 * n + 106 := by
  simp [dagPrepareLog, heapReadEvent, heapPushEvent, heapMemoEvent,
    Tree.r15HeapTrace_sum, dag_read_one,
    dag_read_two, dag_read_top,
    Tree.r15HeapMemoRead, Tree.r15HeapKey_words, Tree.r15HeapFrame_words, Nat.mul_add] <;> omega

private theorem dag_leaf_fresh_steps (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagLeafFreshLog n) = 2 * n * n + 3 * tri n + 58 * n + 202 := by
  simp [dagLeafFreshLog, heapReadEvent, heapPushEvent, heapMemoEvent, heapRecordEvent, heapReturnEvent,
    dagStemEvent, Tree.r15HeapTrace_sum, dag_read_zero, dag_read_top,
    Tree.r15HeapMemoRead, Tree.r15HeapKey_words, Tree.r15HeapFrame_words, dagStemCost, dagScan,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc] <;> omega

private theorem dag_leaf_hit_steps (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagLeafHitLog n) = 2 * tri n + 36 * n + 165 := by
  simp [dagLeafHitLog, heapReadEvent, heapPushEvent, heapMemoEvent, heapReturnEvent,
    Tree.r15HeapTrace_sum, dag_stem_zero, dag_stem_top,
    Tree.r15HeapMemoRead, Tree.r15HeapKey_words, Tree.r15HeapFrame_words,
    dagMemoOne, Nat.mul_add] <;> omega

private theorem dag_stem_fresh_steps (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagStemFreshLog n) = 3 * n * n + tri n + 79 * n + 329 := by
  simp [dagStemFreshLog, heapReadEvent, heapPushEvent, heapMemoEvent, heapRecordEvent,
    heapReturnEvent, dagForkEvent, Tree.r15HeapTrace_sum, dag_stem_new,
    Tree.r15HeapMemoRead, Tree.r15HeapKey_words, Tree.r15HeapFrame_words,
    dagMemoOne, Tree.r15HeapKey.mk.injEq, dagForkCost, dagScan,
    Nat.add_mul, Nat.mul_add, Nat.mul_assoc] <;> omega

/-- Exact charged-step sum, without expanding the represented tree. -/
theorem dag_log_steps (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps (dagLog n) = 10 * n * n + 225 * n + 925 := by
  have ht := tri_double n
  simp only [dagLog, Tree.r15HeapTrace_sum_append, dag_prepare_steps,
    dag_leaf_fresh_steps, dag_leaf_hit_steps, dag_stem_fresh_steps,
    Tree.r15HeapTrace_sum, heapReturnEvent, heapRecordEvent, heapDropEvent, heapHoldEvent,
    heapReadEvent, dag_stem_new, dag_read_one,
    Tree.r15HeapFrame_words, Tree.r15HeapKey_words]
  simp only [Nat.mul_assoc]
  omega

/-- Cumulative allocated unary words, including frames, memo rows, and holds. -/
theorem dag_log_allocated (n : Nat) :
    Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated (dagLog n) = 42 * n + 256 := by
  simp [dagLog, dagPrepareLog, dagLeafFreshLog, dagLeafHitLog, dagStemFreshLog,
    heapReadEvent, heapPushEvent, heapMemoEvent, heapRecordEvent, heapReturnEvent,
    heapHoldEvent, heapDropEvent, dagStemEvent, dagForkEvent,
    Tree.r15HeapTrace_sum,
    Tree.r15HeapKey_words, Tree.r15HeapFrame_words] <;> omega

end TreeCalculus.Ix.Share
