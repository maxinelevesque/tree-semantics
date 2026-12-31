/-
# A growing heap-versus-net separation on the same copying program

**`dag_heap_certificate`** supplies a real round-15 run, correct output,
one dispatch, 10*n*n+225*n+925 charged steps, 42*n+256 allocated unary words,
and exactly two fresh constructor cells. **`heap_beats_eager`** compares it
with the eager compiled application of the same S leaf leaf to `wide (k+11)`.
The eager count is 2^(k+13)+4, the heap step count is the displayed quadratic,
and the gap is at least k+1. Thus this family has an unbounded strict gap.

Not proved here. These compare evaluator phases on preencoded inputs and
graph outputs. Heap input conversion and serialization are excluded; fully
expanding the delivered graph would itself take exponential output space.
This theorem compares eager nets with heap steps, not general need programs.
No counters from different models are summed into an invented total cost.
-/
import TreeCalculus.IxShareDagRun
import TreeCalculus.IxShareDagInvariant
import TreeCalculus.IxShareMemo

namespace TreeCalculus.Ix.Share

/-- The numerical observation comes from an actual successful heap run with
the common expanded result; constructor growth is exactly two. -/
theorem dag_heap_certificate (n : Nat) :
    ∃ T : Tree.r15HeapMachine,
      Tree.r15HeapRun 2 .app { store := dagStore n } 2 (n + 3) (n + 5) T ∧
      Tree.r15HeapExpand T.store (n + 5) = some (copyValue (wide n)) ∧
      T.dispatches = 1 ∧
      Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps T.traceRev = 10 * n * n + 225 * n + 925 ∧
      Tree.r15HeapTrace_sum Tree.r15HeapEvent.allocated T.traceRev = 42 * n + 256 ∧
      T.store.length = (dagStore n).length + 2 := by
  have h := dag_run_counts n
  unfold dagRunObservation at h
  obtain ⟨⟨r, T⟩, hr, he⟩ := Option.bind_eq_some_iff.mp h
  have eq := Option.some.inj he
  have er : r = n + 5 := congrArg DagObservation.root eq
  have es : T.store = .fork (n + 3) (n + 4) :: .stem (n + 3) :: dagStore n :=
    congrArg DagObservation.store eq
  refine ⟨T, ?_, ?_, congrArg DagObservation.dispatches eq,
    congrArg DagObservation.steps eq, congrArg DagObservation.allocatedWords eq, ?_⟩
  · exact er ▸ hr
  · rw [es]
    exact dag_final_value n
  · rw [es]
    simp only [List.length_cons]

set_option maxRecDepth 8192 in
/-- A quantitative lower bound on the separation, proved without expanding trees. -/
theorem dag_gap (k : Nat) :
    (10 * (k + 11) * (k + 11) + 225 * (k + 11) + 925) + (k + 1) ≤
      2 ^ (k + 13) + 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hd := Nat.mul_le_mul_left 2 ih
    have e : k + 1 + 13 = (k + 13) + 1 := by omega
    rw [e, Nat.pow_succ]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hd ⊢
    omega

/-- Heap time and eager interactions are both computed, with an unbounded gap. -/
theorem heap_beats_eager (k : Nat) :
    TC.Cost.EvalNet copyFunction (wide (k + 11)) (copyValue (wide (k + 11)))
      (2 ^ (k + 13) + 4) ∧
    (∃ T : Tree.r15HeapMachine,
      Tree.r15HeapRun 2 .app { store := dagStore (k + 11) } 2 (k + 14) (k + 16) T ∧
      Tree.r15HeapExpand T.store (k + 16) = some (copyValue (wide (k + 11))) ∧
      Tree.r15HeapTrace_sum Tree.r15HeapEvent.steps T.traceRev =
        10 * (k + 11) * (k + 11) + 225 * (k + 11) + 925) ∧
    (10 * (k + 11) * (k + 11) + 225 * (k + 11) + 925) + (k + 1) ≤
      2 ^ (k + 13) + 4 ∧
    10 * (k + 11) * (k + 11) + 225 * (k + 11) + 925 < 2 ^ (k + 13) + 4 := by
  have he := copy_eager (wide (k + 11))
  have hv := wide_size (k + 11)
  have hc : (wide (k + 11)).size + 5 = 2 ^ (k + 13) + 4 := by
    have ep : k + 11 + 2 = k + 13 := by omega
    rw [ep] at hv
    omega
  obtain ⟨T, hr, hout, _, ht, _, _⟩ := dag_heap_certificate (k + 11)
  exact ⟨he.cast hc, ⟨T, hr, hout, ht⟩, dag_gap k, by have h := dag_gap k; omega⟩

end TreeCalculus.Ix.Share
