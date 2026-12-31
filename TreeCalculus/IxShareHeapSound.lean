/-
# The computed heap observations come from valid addressed runs

**`heapObservation_sound`** extracts the successful actual evaluation run
from any computed observation. Both roots expand to the common source inputs,
the initial heap is canonical with empty memo and zero dispatches, and all
five reported fields are the actual evaluator's output and resource counters.
The conversion field theorem justifies clearing its old ghost trace without
assuming that conversion installed a memo or performed charged dispatches.

Not proved here. The observation still excludes input conversion and delivery.
This soundness theorem does not equate heap steps, allocated unary words,
constructor cells, or memo dispatches with one another or with net events.
-/
import TreeCalculus.IxShareModels
import TreeCalculus.ReflHeap15Cost

namespace TreeCalculus.Ix.Share

/-- A computed report certifies an actual run on valid canonical inputs. -/
theorem heapObservation_sound {fuel : Nat} {f x : Tree} {o : HeapObservation}
    (h : heapObservation fuel f x = some o) :
    ∃ S T : Tree.r15HeapMachine, ∃ a b r : Nat,
      Tree.r15HeapModel S [] ∧ Tree.r15HeapExpand S.store a = some f ∧
      Tree.r15HeapExpand S.store b = some x ∧ S.traceRev = [] ∧ S.dispatches = 0 ∧
      Tree.r15HeapRun fuel .app S a b r T ∧
      o.value = Tree.r15HeapExpand T.store r ∧ o.dispatches = T.dispatches ∧
      o.steps = Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps T.traceRev ∧
      o.allocatedWords = Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated T.traceRev ∧
      o.constructorCells = T.store.length - S.store.length := by
  unfold heapObservation at h
  obtain ⟨⟨a, U⟩, hf, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, V⟩, hx, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨r, T⟩, hr, ho⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a', U', hf', hu, huc, hvalf, _, _⟩ :=
    Tree.r15HeapEncode_correct f {} trivial Tree.r15Heap_empty_canonical
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hf.symm.trans hf'))
  obtain ⟨b', V', hx', hv, hvc, hvalx, huv, _⟩ :=
    Tree.r15HeapEncode_correct x U hu huc
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hx.symm.trans hx'))
  have ff := Tree.r15HeapEncode_fields f hf
  have fx := Tree.r15HeapEncode_fields x hx
  have model : Tree.r15HeapModel { V with traceRev := [] } [] := by
    refine ⟨hv, hvc, ?_, Tree.MemoOK.nil⟩
    change Tree.r15HeapMemoExpand V.store V.memo = some []
    rw [fx.1, ff.1]
    rfl
  have eq := Option.some.inj ho
  refine ⟨{ V with traceRev := [] }, T, a, b, r, model,
    Tree.r15HeapExtends_value huv hvalf, hvalx, rfl, ?_, hr,
    congrArg HeapObservation.value eq.symm,
    congrArg HeapObservation.dispatches eq.symm,
    congrArg HeapObservation.steps eq.symm,
    congrArg HeapObservation.allocatedWords eq.symm,
    congrArg HeapObservation.constructorCells eq.symm⟩
  exact fx.2.trans ff.2

end TreeCalculus.Ix.Share
