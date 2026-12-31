/-
# The existing fixed program on the actual addressed evaluator

The pipeline pays to convert the fixed compiled code and complete input,
runs the actual heap evaluator, and pays to deliver a graph encoding. The
result is the same `rps14Doubled` value as the independently proved ordinary
exponential execution, for every safe tree. Exact final memo interpretation
and dispatch count are retained.

Not proved here. This is not yet the concrete polynomial separation: a bound
on heap growth and on the pipeline's complete charged trace is still needed.
The polynomial bound on each primitive does not by itself discharge that
remaining summation. Expanded output serialization is outside graph delivery.
-/
import TreeCalculus.ReflHeap15Cost
import TreeCalculus.ReflPolyShareMultiGroupSeparation

namespace TreeCalculus
namespace Tree

def r15HeapFixedCode : Tree := rps14MultiGroupCompile rps14MultiGroupDouble 0

def r15HeapFixedArg (j : Nat) (s : Tree) : Tree := rps14MultiGroupDoubleArg j s

def r15HeapFixedPipeline (fuel j : Nat) (s : Tree) :
    Option ((Nat × List r15HeapWire) × r15HeapMachine) :=
  (do
    let a ← r15HeapEncodePaid r15HeapFixedCode
    let b ← r15HeapEncodePaid (r15HeapFixedArg j s)
    let r ← r15HeapEval fuel .app a b
    let out ← r15HeapDeliverGraphM r
    return (r, out)) {}

theorem r15HeapDeliverGraph_exists (S : r15HeapMachine) (a : Nat) (ha : a < S.store.length) :
    ∃ out T, r15HeapDeliverGraphM a S = some (out, T) ∧
      out = r15HeapWireGraph S.store a ∧ r15HeapStable S T := by
  simp only [r15HeapDeliverGraphM, ite_eq_left ha]
  exact ⟨_, _, rfl, rfl, r15HeapStable_charge _ _⟩

/-- The heap run uses exactly the already accepted fixed compiled program;
neither generated exponential code nor encoding the final expanded result is
substituted for its evaluation. The time polynomial is a separate obligation. -/
theorem r15HeapFixed_exact_execution (j : Nat) (s : Tree) :
    ∃ n r out T N, r15HeapFixedPipeline (n + 1) j s = some ((r, out), T) ∧
      r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      n ≤ rps14MultiGroupDoubleCoefficient * (j + 2) ∧ T.dispatches = n ∧
      r15HeapMemoExpand T.store T.memo = some N ∧
      N.length ≤ 3 * (rps14MultiGroupDoubleCoefficient * (j + 2)) + 1 ∧
      out.length ≤ 5 * (T.store.length + 1) ^ 2 ∧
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
  have hn := (hall _ _ _ he).2
  obtain ⟨r, U, hrun, hmU, hvU, hExtU, hcU⟩ :=
    r15HeapEvalMS_realize he S2 a b hm2 hcode2 harg2
  obtain ⟨out, T, hout, heOut, hstable⟩ :=
    r15HeapDeliverGraph_exists U r (r15HeapExpand_address hvU)
  have hpipe : r15HeapFixedPipeline (n + 1) j s = some ((r, out), T) := by
    simp only [r15HeapFixedPipeline, r15HeapBind_iff, r15HeapPure_iff]
    exact ⟨a, S1, henc1, b, S2, henc2, r, U, hrun, out, T, hout, rfl, rfl⟩
  have hmT := r15HeapStable_model hstable hmU
  have hg : out.length ≤ 5 * (T.store.length + 1) ^ 2 := by
    rw [heOut, hstable.1]
    exact r15HeapGraph_length_bound U.store hmU.1 r (r15HeapExpand_address hvU)
  have hrows := r15HeapEvalMS_memo_growth he
  refine ⟨n, r, out, T, N, hpipe,
    r15HeapExtends_value (r15HeapStable_extends hstable) hvU, hn, ?_,
    hmT.2.2.1, by simp only [List.length_nil] at hrows; omega, hg,
    rps14MultiGroupDouble_ordinary j s, rps14Doubled_size s (j + 1)⟩
  have hcounter := hstable.2.2
  change S1.dispatches = 0 at hc1
  omega

end Tree
end TreeCalculus
