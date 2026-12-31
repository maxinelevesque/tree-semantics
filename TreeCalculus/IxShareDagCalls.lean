/-
# Three short actual evaluator calls inside the common copying application

**`dag_leaf_fresh`** builds the first leaf-application result,
**`dag_leaf_hit`** answers the identical second branch from its memo, and
**`dag_stem_fresh`** builds the final fork. Each equation retains the complete
store, memo, incoming dispatch counter, and reverse chronological ghost trace.
Their explicit logs are emitted by the actual charged round-15 evaluator.

Not proved here. These calls alone are not the complete S application; its
outer dispatch and chronological composition are provided by IxShareDagRun.
-/
import TreeCalculus.IxShareDagPrimitives

namespace TreeCalculus.Ix.Share

def dagMemoOne (n : Nat) : Tree.r15HeapMemo := [(⟨0, n + 3⟩, n + 4)]
def dagMemoTwo (n : Nat) : Tree.r15HeapMemo := (⟨n + 4, n + 4⟩, n + 5) :: dagMemoOne n
def dagMemoDone (n : Nat) : Tree.r15HeapMemo := (⟨2, n + 3⟩, n + 5) :: dagMemoTwo n

def dagLeafFreshLog (n : Nat) : Tree.r15HeapTrace :=
  [heapReturnEvent 0 (n + 3) (n + 4), heapRecordEvent 0 (n + 3) (n + 4) 0,
    dagStemEvent n, heapMemoEvent [] 0 (n + 3), heapReadEvent (dagStore n) 0 .leaf,
    heapReadEvent (dagStore n) (n + 3) (dagHead n), heapReadEvent (dagStore n) 0 .leaf,
    heapPushEvent 0 (n + 3)]

def dagLeafHitLog (n : Nat) : Tree.r15HeapTrace :=
  [heapReturnEvent 0 (n + 3) (n + 4), heapMemoEvent (dagMemoOne n) 0 (n + 3),
    heapReadEvent (dagStemStore n) 0 .leaf,
    heapReadEvent (dagStemStore n) (n + 3) (dagHead n),
    heapReadEvent (dagStemStore n) 0 .leaf, heapPushEvent 0 (n + 3)]

def dagStemFreshLog (n : Nat) : Tree.r15HeapTrace :=
  [heapReturnEvent (n + 4) (n + 4) (n + 5), heapRecordEvent (n + 4) (n + 4) (n + 5) 0,
    dagForkEvent n, heapMemoEvent (dagMemoOne n) (n + 4) (n + 4),
    heapReadEvent (dagStemStore n) (n + 4) (.stem (n + 3)),
    heapReadEvent (dagStemStore n) (n + 4) (.stem (n + 3)),
    heapReadEvent (dagStemStore n) (n + 4) (.stem (n + 3)), heapPushEvent (n + 4) (n + 4)]

theorem dag_leaf_fresh (n d : Nat) (tr : Tree.r15HeapTrace) :
    Tree.r15HeapEval 1 .branch 0 (n + 3)
      { store := dagStore n, memo := [], traceRev := tr, dispatches := d } =
      some (n + 4, heapState (dagStemStore n) (dagMemoOne n) (dagLeafFreshLog n ++ tr) d) := by
  rw [Tree.r15HeapEval]
  simp [Tree.r15HeapPrepareM, Tree.r15HeapPushM,
    Tree.r15HeapReadM, Tree.r15HeapKRootM, Tree.r15HeapConsultM, Tree.r15HeapMemoM,
    Tree.r15HeapBodyM, Tree.r15HeapInternM, dag_intern_stem, Tree.r15HeapRecordM,
    Tree.r15HeapReturnM, Tree.r15HeapPay, Tree.r15HeapCharge,
    Tree.r15HeapFixture_bind_result, Tree.r15HeapFixture_pure, heap_map_result,
    dag_read_zero, dag_read_top, heapState, dagMemoOne, dagLeafFreshLog,
    heapReturnEvent, heapRecordEvent, heapMemoEvent, heapReadEvent, heapPushEvent,
    dagStemEvent, Tree.r15HeapMemoRead, dag_length, Tree.r15HeapCell_words]

theorem dag_leaf_hit (n d : Nat) (tr : Tree.r15HeapTrace) :
    Tree.r15HeapEval 1 .branch 0 (n + 3)
      { store := dagStemStore n, memo := [(⟨0, n + 3⟩, n + 4)], traceRev := tr, dispatches := d } =
      some (n + 4, heapState (dagStemStore n) (dagMemoOne n) (dagLeafHitLog n ++ tr) d) := by
  rw [Tree.r15HeapEval]
  simp [Tree.r15HeapPrepareM, Tree.r15HeapPushM,
    Tree.r15HeapReadM, Tree.r15HeapKRootM, Tree.r15HeapConsultM, Tree.r15HeapMemoM,
    Tree.r15HeapReturnM, Tree.r15HeapPay, Tree.r15HeapCharge,
    Tree.r15HeapFixture_bind_result, Tree.r15HeapFixture_pure, heap_map_result,
    dag_stem_zero, dag_stem_top, heapState, dagMemoOne, dagLeafHitLog,
    heapReturnEvent, heapMemoEvent, heapReadEvent, heapPushEvent, Tree.r15HeapMemoRead]

theorem dag_stem_fresh (n d : Nat) (tr : Tree.r15HeapTrace) :
    Tree.r15HeapEval 1 .app (n + 4) (n + 4)
      { store := dagStemStore n, memo := [(⟨0, n + 3⟩, n + 4)], traceRev := tr, dispatches := d } =
      some (n + 5, heapState (dagResultStore n) (dagMemoTwo n) (dagStemFreshLog n ++ tr) d) := by
  rw [Tree.r15HeapEval]
  simp [Tree.r15HeapPrepareM, Tree.r15HeapPushM,
    Tree.r15HeapReadM, Tree.r15HeapKRootM, Tree.r15HeapConsultM, Tree.r15HeapMemoM,
    Tree.r15HeapBodyM, Tree.r15HeapInternM, dag_intern_fork, Tree.r15HeapRecordM,
    Tree.r15HeapReturnM, Tree.r15HeapPay, Tree.r15HeapCharge,
    Tree.r15HeapFixture_bind_result, Tree.r15HeapFixture_pure, heap_map_result,
    dag_stem_new, heapState, dagMemoOne, dagMemoTwo, dagStemFreshLog,
    heapReturnEvent, heapRecordEvent, heapMemoEvent, heapReadEvent, heapPushEvent,
    dagForkEvent, Tree.r15HeapMemoRead, Tree.r15HeapKey.mk.injEq,
    dag_stem_length, Tree.r15HeapCell_words, Nat.add_assoc]

end TreeCalculus.Ix.Share
