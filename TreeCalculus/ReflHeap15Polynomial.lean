/-+# A uniform-fuel same-code pipeline and polynomial allocated graph

The original paid pipeline is executed at an explicit computable fuel. Its
actual store, memo occurrences and new-event count are bounded in the original
input sizes. New chronological events are release-valid and have exact payload
flow. The old arbitrary ghost history is never charged again.

Not proved here: total step/allocation/full-peak polynomials, complete physical
operation/stack/source adequacy, paid failures, or a wire parser/emitter theorem.
An event-count polynomial is not a concrete runtime polynomial.
-/
import TreeCalculus.ReflHeap15Flow

namespace TreeCalculus
namespace Tree

theorem r15HeapEncode_progress (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncode t S = some (a, T)) :
    r15HeapProgress S T t.size 0 t.size := by
  induction t generalizing S T a with
  | leaf => exact r15HeapIntern_progress h
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨u, U, h1, h2⟩ := h
    have hp := r15HeapProgress_trans (ih h1) (r15HeapIntern_progress h2)
    exact r15HeapProgress_mono hp (by simp [Tree.size]) (by omega) (by simp [Tree.size])
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨x, U, h1, y, V, h2, h3⟩ := h
    have hp := r15HeapProgress_trans (r15HeapProgress_trans (iht h1) (ihu h2))
      (r15HeapIntern_progress h3)
    exact r15HeapProgress_mono hp (by simp [Tree.size]) (by omega) (by simp [Tree.size])

theorem r15HeapEncodePaid_progress (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncodePaid t S = some (a, T)) :
    r15HeapProgress S T t.size 0 (t.size + 2) := by
  let arena := (S.store.length + t.size + 1 + 3) * t.size
  let P := r15HeapCharge S
    { steps := t.size + arena + 1, allocated := arena, retained := arena, workspace := t.size + 1 }
  change (match r15HeapEncode t P with
    | none => none
    | some (x, U) => some (x, r15HeapCharge U
        { steps := arena + x + 2, released := arena, workspace := x + 1 })) = some (a, T) at h
  cases he : r15HeapEncode t P with
  | none => rw [he] at h; cases h
  | some pair =>
    obtain ⟨x, U⟩ := pair
    rw [he] at h
    cases h
    have hp : r15HeapProgress S P 0 0 1 :=
      r15HeapProgress_update _ _ _ _ 0 0 _
        (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)
    have hi := r15HeapEncode_progress t he
    have ht : r15HeapProgress U
        (r15HeapCharge U
          { steps := arena + a + 2, released := arena, workspace := a + 1 }) 0 0 1 :=
      r15HeapProgress_update _ _ _ _ 0 0 _
        (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)
    exact r15HeapProgress_mono (r15HeapProgress_trans (r15HeapProgress_trans hp hi) ht)
      (by omega) (by omega) (by omega)

theorem r15HeapDeliverGraph_progress {S T : r15HeapMachine} {a : Nat}
    {out : List r15HeapWire} (h : r15HeapDeliverGraphM a S = some (out, T)) :
    r15HeapProgress S T 0 0 1 := by
  unfold r15HeapDeliverGraphM at h
  split at h
  · cases h
    exact r15HeapProgress_update _ _ _ _ 0 0 _
      (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _)
  · cases h

/-- An actual reverse-prefix uniquely determines its chronological delta. -/
theorem r15HeapDelta_unique {S T : r15HeapMachine} {xs ys : r15HeapTrace}
    (hx : T.traceRev = xs.reverse ++ S.traceRev)
    (hy : T.traceRev = ys.reverse ++ S.traceRev) : xs = ys :=
  List.reverse_inj.1 (List.append_cancel_right (hx.symm.trans hy))

theorem r15HeapProgress_flow {S T : r15HeapMachine} {c m k b a : Nat}
    (hp : r15HeapProgress S T c m k) (hf : r15HeapFlow S T b a) :
    ∃ es, T.traceRev = es.reverse ++ S.traceRev ∧ es.length ≤ k ∧
      (∀ e ∈ es, e.retained ≤ e.allocated) ∧
      ∀ live, r15HeapTrace_valid (live + r15HeapPayload S + b) es ∧
        r15HeapTrace_final (live + r15HeapPayload S + b) es = live + r15HeapPayload T + a := by
  obtain ⟨_, _, _, _, xs, hx, hn, ha⟩ := hp
  obtain ⟨ys, hy, hb⟩ := hf
  have he := r15HeapDelta_unique hx hy
  subst ys
  exact ⟨xs, hx, hn, ha, hb⟩

def r15HeapFixedBudget (j : Nat) : Nat := rps14MultiGroupDoubleCoefficient * (j + 2)

def r15HeapFixedInputSize (j : Nat) (s : Tree) : Nat :=
  r15HeapFixedCode.size + (r15HeapFixedArg j s).size

def r15HeapFixedCapacity (j : Nat) (s : Tree) : Nat :=
  r15HeapFixedInputSize j s + 3 * r15HeapFixedBudget j + 1

theorem r15HeapFixedArg_size (j : Nat) (s : Tree) :
    (r15HeapFixedArg j s).size = j + s.size + 4 := by
  simp only [r15HeapFixedArg, rps14MultiGroupDoubleArg, encEnv, Tree.size,
    rps14MultiGroupDouble_num_size]
  omega

theorem r15HeapFixedCapacity_formula (j : Nat) (s : Tree) :
    r15HeapFixedCapacity j s = r15HeapFixedCode.size + j + s.size +
      3 * (rps14MultiGroupDoubleCoefficient * (j + 2)) + 5 := by
  simp only [r15HeapFixedCapacity, r15HeapFixedInputSize, r15HeapFixedBudget,
    r15HeapFixedArg_size]
  generalize r15HeapFixedCode.size = c
  generalize (3 * (rps14MultiGroupDoubleCoefficient * (j + 2))) = q
  omega

theorem r15HeapPipeline_event_arithmetic (c a n : Nat) :
    c + 2 + (a + 2) + 16 * (3 * n + 1) + 1 = c + a + 16 * (3 * n + 1) + 5 := by
  omega

/-- Explicit fuel, actual states and the exact ordered memo of the SAME
program. The graph bound is now in original inputs, not an unbounded final
store parameter. The trace assertion is valid new numerical storage flow. -/
theorem r15HeapFixed_polynomial_graph (j : Nat) (s : Tree) :
    ∃ n r out T N,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      n ≤ r15HeapFixedBudget j ∧ T.dispatches = n ∧
      T.store.length ≤ r15HeapFixedCapacity j s ∧
      T.memo.length ≤ 3 * r15HeapFixedBudget j + 1 ∧
      out = r15HeapWireGraph T.store r ∧
      out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      (∃ es, T.traceRev = es.reverse ∧
        es.length ≤ r15HeapFixedInputSize j s + 16 * (3 * r15HeapFixedBudget j + 1) + 5 ∧
        (∀ e ∈ es, e.retained ≤ e.allocated) ∧
        ∀ live, r15HeapTrace_valid live es ∧
          r15HeapTrace_final live es = live + r15HeapPayload T + out.length) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨a, S1, henc1, hm1, hcode1, hExt1, hlen1, hc1⟩ :=
    r15HeapEncodePaid_correct r15HeapFixedCode {} [] r15HeapModel_empty
  obtain ⟨b, S2, henc2, hm2, harg2, hExt2, hlen2, hc2⟩ :=
    r15HeapEncodePaid_correct (r15HeapFixedArg j s) S1 [] hm1
  have hcode2 := r15HeapExtends_value hExt2 hcode1
  obtain ⟨hex, hall⟩ := rps14MultiGroupDouble_memo j s MemoOK.nil
  obtain ⟨n, N, he⟩ := hex
  have hn : n ≤ r15HeapFixedBudget j := (hall _ _ _ he).2
  obtain ⟨r, U, hrun, hmU, hvU, hExtU, hcU⟩ :=
    r15HeapEval_complete (r15HeapFixedBudget j + 1) .app S2 [] N
      r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n a b
      he (by omega) hm2 hcode2 harg2
  obtain ⟨out, T, hout, heOut, hstable⟩ :=
    r15HeapDeliverGraph_exists U r (r15HeapExpand_address hvU)
  have hmT := r15HeapStable_model hstable hmU
  have hpipe : r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) := by
    simp only [r15HeapFixedPipeline, r15HeapBind_iff, r15HeapPure_iff]
    exact ⟨a, S1, henc1, b, S2, henc2, r, U, hrun, out, T, hout, rfl, rfl⟩
  have hp1 := r15HeapEncodePaid_progress r15HeapFixedCode henc1
  have hp2 := r15HeapEncodePaid_progress (r15HeapFixedArg j s) henc2
  have hpE := r15HeapEval_progress hrun hcU
  have hpO := r15HeapDeliverGraph_progress hout
  have hp := r15HeapProgress_trans
    (r15HeapProgress_trans (r15HeapProgress_trans hp1 hp2) hpE) hpO
  have hf1 := r15HeapEncodePaid_flow r15HeapFixedCode henc1
  have hf2 := r15HeapEncodePaid_flow (r15HeapFixedArg j s) henc2
  have hfE := r15HeapEval_flow (r15HeapFixedBudget j + 1) .app S2 U a b r hrun
  have hfO := r15HeapDeliverGraph_flow hout
  have hf := r15HeapFlow_trans
    (r15HeapFlow_trans (r15HeapFlow_trans hf1 hf2) hfE) hfO
  have hsize : T.store.length ≤ r15HeapFixedCapacity j s := by
    have hg := hp.2.1
    change T.store.length ≤ 0 + ((r15HeapFixedCode.size + (r15HeapFixedArg j s).size +
      (3 * n + 1)) + 0) at hg
    have hm := Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1)
      (r15HeapFixedCode.size + (r15HeapFixedArg j s).size)
    exact Nat.le_trans (by simpa only [Nat.zero_add, Nat.add_zero, Nat.add_assoc] using hg)
      (by simpa only [r15HeapFixedCapacity, r15HeapFixedInputSize, Nat.add_assoc] using hm)
  have hrows : T.memo.length ≤ 3 * r15HeapFixedBudget j + 1 := by
    have hg := hp.2.2.2.1
    change T.memo.length ≤ 0 + ((0 + 0 + (3 * n + 1)) + 0) at hg
    exact Nat.le_trans (by simpa only [Nat.zero_add, Nat.add_zero] using hg)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1)
  have hwire : out = r15HeapWireGraph T.store r := by simpa only [hstable.1] using heOut
  have hgraph := r15HeapGraph_length_bound T.store hmT.1 r
    (r15HeapExpand_address (r15HeapExtends_value (r15HeapStable_extends hstable) hvU))
  have hgraph' : out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 := by
    rw [hwire]
    exact Nat.le_trans hgraph (Nat.mul_le_mul_left 5
      (Nat.pow_le_pow_left (by omega : T.store.length + 1 ≤ r15HeapFixedCapacity j s + 1) 2))
  have hcounter : T.dispatches = n := by
    change S1.dispatches = 0 at hc1
    calc
      T.dispatches = U.dispatches := hstable.2.2
      _ = S2.dispatches + n := hcU
      _ = n := by rw [hc2, hc1, Nat.zero_add]
  obtain ⟨es, ht, hcount, ha, hflow⟩ := r15HeapProgress_flow hp hf
  have htrace : ∃ es, T.traceRev = es.reverse ∧
      es.length ≤ r15HeapFixedInputSize j s + 16 * (3 * r15HeapFixedBudget j + 1) + 5 ∧
      (∀ e ∈ es, e.retained ≤ e.allocated) ∧
      ∀ live, r15HeapTrace_valid live es ∧
        r15HeapTrace_final live es = live + r15HeapPayload T + out.length := by
    refine ⟨es, by simpa using ht, ?_, ha, ?_⟩
    · have hcount' : es.length ≤ r15HeapFixedCode.size + (r15HeapFixedArg j s).size +
          16 * (3 * n + 1) + 5 := by
        simpa only [r15HeapPipeline_event_arithmetic] using hcount
      exact Nat.le_trans hcount' (Nat.add_le_add_right
        (Nat.add_le_add_left
          (Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1))
          (r15HeapFixedCode.size + (r15HeapFixedArg j s).size)) 5)
    · intro live
      simpa only [r15HeapPayload, r15HeapStore_words, r15HeapMemo_words,
        Nat.add_zero] using hflow live
  exact ⟨n, r, out, T, N, hpipe, he, hmT,
    r15HeapExtends_value (r15HeapStable_extends hstable) hvU, hn, hcounter,
    hsize, hrows, hwire, hgraph', htrace,
    rps14MultiGroupDouble_ordinary j s, rps14Doubled_size s (j + 1)⟩

end Tree
end TreeCalculus
