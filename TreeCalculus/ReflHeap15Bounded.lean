/-
# Same-run numerical resource polynomials for the original pipeline

Every step/allocation/workspace bound is derived from actual primitive charge
events, their runtime induction, and an exact new chronological delta. Peak
uses the actual retained phase boundary; arbitrary supplied history is not
counted again. These are bounds on the specified unary-word event model.

Not proved here: complete physical operation/representation adequacy, source
and continuation layout, paid failed attempts or physical logging. Numerical
polynomial charges do not assert elapsed Lean time or close those obligations.
-/
import TreeCalculus.ReflHeap15Envelope

namespace TreeCalculus
namespace Tree

theorem r15HeapTrace_sum_bound (f : r15HeapEvent → Nat) (es : r15HeapTrace) (K : Nat)
    (h : ∀ e ∈ es, f e ≤ K) : r15HeapTrace_sum f es ≤ es.length * K := by
  induction es with
  | nil => simp [r15HeapTrace_sum]
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hi := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [r15HeapTrace_sum, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem r15HeapEnvelope_on_delta {s : Nat} {S T : r15HeapMachine} {es : r15HeapTrace}
    (h : r15HeapEnvelope s S T) (ht : T.traceRev = es.reverse ++ S.traceRev) :
    ∀ e ∈ es, r15HeapEventEnvelope s T.store.length T.memo.length e := by
  obtain ⟨_, _, xs, hx, hb⟩ := h
  have he := r15HeapDelta_unique hx ht
  subst xs
  exact hb

/-- Full numerical time/allocation/peak for the same successful general run.
Initial payload, arbitrary extra baseline and arbitrary incoming history are
separate. The semantic/authenticity hypotheses have not been narrowed. -/
theorem r15HeapEval_numerical_resources {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {M : Memo} {a b r n : Nat} (hS : r15HeapModel S M)
    (ha : a < S.store.length) (hb : b < S.store.length)
    (h : r15HeapEval fuel p a b S = some (r, T))
    (hc : T.dispatches = S.dispatches + n) :
    let Q := S.store.length + 3 * n + 1
    let L := S.memo.length + 3 * n + 1
    let E := 16 * (3 * n + 1)
    let K := r15HeapEventLimit 0 Q L
    ∃ es, T.traceRev = es.reverse ++ S.traceRev ∧ es.length ≤ E ∧
      r15HeapTrace_sum r15HeapEvent.steps es ≤ E * K ∧
      r15HeapTrace_sum r15HeapEvent.allocated es ≤ E * K ∧
      ∀ live, r15HeapTrace_valid (live + r15HeapPayload S) es ∧
        r15HeapTrace_final (live + r15HeapPayload S) es = live + r15HeapPayload T ∧
        r15HeapTrace_peak (live + r15HeapPayload S) es ≤
          live + r15HeapPayload S + E * K + K := by
  dsimp only
  have hp := r15HeapEval_progress h hc
  have he := r15HeapEval_envelope fuel p S T M a b r hS ha hb h
  have hf := r15HeapEval_flow fuel p S T a b r h
  have hq := hp.2.1
  have hl := hp.2.2.2.1
  obtain ⟨es, ht, hn, halloc, hflow⟩ := r15HeapProgress_flow hp hf
  have henv := r15HeapEnvelope_on_delta he ht
  let K := r15HeapEventLimit 0 (S.store.length + 3 * n + 1) (S.memo.length + 3 * n + 1)
  have hbnd : ∀ e ∈ es, r15HeapEventEnvelope 0 (S.store.length + 3 * n + 1)
      (S.memo.length + 3 * n + 1) e :=
    fun e hm => r15HeapEventEnvelope_mono (henv e hm) (Nat.le_refl _) hq hl
  have hs := r15HeapTrace_sum_bound r15HeapEvent.steps es K (fun e hm => (hbnd e hm).1)
  have hA := r15HeapTrace_sum_bound r15HeapEvent.allocated es K (fun e hm => (hbnd e hm).2.1)
  have hs' := Nat.le_trans hs (Nat.mul_le_mul_right K hn)
  have hA' := Nat.le_trans hA (Nat.mul_le_mul_right K hn)
  refine ⟨es, ht, hn, hs', hA', ?_⟩
  intro live
  obtain ⟨hv, hfinal⟩ := hflow live
  have hpeak := r15HeapTrace_peak_le_alloc (live + r15HeapPayload S) K es halloc
    (fun e hm => (hbnd e hm).2.2)
  exact ⟨by simpa only [Nat.add_zero] using hv,
    by simpa only [Nat.add_zero] using hfinal, Nat.le_trans hpeak
      (Nat.add_le_add_right (Nat.add_le_add_left hA' (live + r15HeapPayload S)) K)⟩

theorem r15HeapEncodePaid_actual (t : Tree) {S T : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncodePaid t S = some (a, T)) :
    r15HeapModel T M ∧ a < T.store.length := by
  obtain ⟨b, U, hu, hm, hv, _, _, _⟩ := r15HeapEncodePaid_correct t S M hS
  have he := Option.some.inj (hu.symm.trans h)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨hm, r15HeapExpand_address hv⟩

theorem r15HeapFixedPipeline_envelope {fuel j : Nat} {s : Tree}
    {r : Nat} {out : List r15HeapWire} {T : r15HeapMachine}
    (h : r15HeapFixedPipeline fuel j s = some ((r, out), T)) :
    r15HeapEnvelope (r15HeapFixedInputSize j s) {} T := by
  simp only [r15HeapFixedPipeline, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at h
  obtain ⟨a, S1, h1, b, S2, h2, rr, U, hE, wire, V, hO, ⟨rfl, rfl⟩, rfl⟩ := h
  obtain ⟨hS1, ha⟩ := r15HeapEncodePaid_actual r15HeapFixedCode r15HeapModel_empty h1
  obtain ⟨hS2, hb⟩ := r15HeapEncodePaid_actual (r15HeapFixedArg j s) hS1 h2
  have hp1 := r15HeapEncodePaid_envelope r15HeapFixedCode r15HeapModel_empty h1
  have hp2 := r15HeapEncodePaid_envelope (r15HeapFixedArg j s) hS1 h2
  have ha2 := Nat.lt_of_lt_of_le ha hp2.1
  have hpE := r15HeapEval_envelope fuel .app S2 U [] a b rr hS2 ha2 hb hE
  obtain ⟨N, hU, hr⟩ := r15HeapGo_model (r15HeapEval fuel) (r15HeapEval_correct fuel)
    hS2 ha2 hb hE
  have hpO := r15HeapDeliverGraph_envelope hU hr hO
  apply r15HeapEnvelope_trans
    (r15HeapEnvelope_trans
      (r15HeapEnvelope_trans
        (r15HeapEnvelope_source hp1 (Nat.le_add_right _ _))
        (r15HeapEnvelope_source hp2 (Nat.le_add_left _ _)))
      (r15HeapEnvelope_source hpE (Nat.zero_le _)))
    (r15HeapEnvelope_source hpO (Nat.zero_le _))

def r15HeapFixedEventCount (j : Nat) (s : Tree) : Nat :=
  r15HeapFixedInputSize j s + 16 * (3 * r15HeapFixedBudget j + 1) + 5

def r15HeapFixedEventLimit (j : Nat) (s : Tree) : Nat :=
  r15HeapEventLimit (r15HeapFixedInputSize j s) (r15HeapFixedCapacity j s)
    (3 * r15HeapFixedBudget j + 1)

/-- Degree at most five in j and s.size: an affine count times a quartic
envelope. This counts the defined actual events, not only dispatches. -/
def r15HeapFixedWorkPolynomial (j : Nat) (s : Tree) : Nat :=
  r15HeapFixedEventCount j s * r15HeapFixedEventLimit j s

theorem r15HeapFixedWorkPolynomial_formula (j : Nat) (s : Tree) :
    let D := r15HeapFixedCode.size + j + s.size + 4
    let B := rps14MultiGroupDoubleCoefficient * (j + 2)
    r15HeapFixedWorkPolynomial j s =
      (D + 16 * (3 * B + 1) + 5) *
        (100 * (D + (D + 3 * B + 1) + (3 * B + 1) + 1) ^ 4) := by
  have hD : r15HeapFixedInputSize j s = r15HeapFixedCode.size + j + s.size + 4 := by
    simp only [r15HeapFixedInputSize, r15HeapFixedArg_size, Nat.add_assoc]
  dsimp only [r15HeapFixedWorkPolynomial, r15HeapFixedEventCount,
    r15HeapFixedEventLimit, r15HeapEventLimit, r15HeapFixedCapacity, r15HeapFixedBudget]
  simp only [hD]

theorem r15HeapMemo_words_bound (Q : Nat) (M : r15HeapMemo) (hM : r15HeapMemoBound Q M) :
    r15HeapMemo_words M ≤ M.length * (3 * Q + 5) := by
  induction M with
  | nil => simp [r15HeapMemo_words]
  | cons row M ih =>
    obtain ⟨k, r⟩ := row
    obtain ⟨ha, hb, hr⟩ := hM (k, r) List.mem_cons_self
    have hi := ih (fun e he => hM e (List.mem_cons_of_mem _ he))
    change k.functionRoot < Q at ha
    change k.argumentRoot < Q at hb
    change r < Q at hr
    have hrow : r15HeapKey_words k + r + 2 ≤ 3 * Q + 5 := by
      calc
        _ ≤ Q + Q + 3 + Q + 2 :=
          Nat.add_le_add_right
            (Nat.add_le_add
              (Nat.add_le_add_right
                (Nat.add_le_add (Nat.le_of_lt ha) (Nat.le_of_lt hb)) 3)
              (Nat.le_of_lt hr)) 2
        _ = 3 * Q + 5 := by omega
    change (r15HeapKey_words k + r + 2) + r15HeapMemo_words M ≤
      (M.length + 1) * (3 * Q + 5)
    calc
      _ ≤ (3 * Q + 5) + M.length * (3 * Q + 5) := Nat.add_le_add hrow hi
      _ = _ := by simp [Nat.add_mul, Nat.add_comm]

theorem r15HeapPayload_bound {S : r15HeapMachine} {M : Memo} (hS : r15HeapModel S M) :
    r15HeapPayload S ≤ S.store.length * (2 * S.store.length + 3) +
      S.memo.length * (3 * S.store.length + 5) :=
  Nat.add_le_add (r15HeapStore_words_bound S.store hS.1)
    (r15HeapMemo_words_bound _ _ (r15HeapMemoExpand_bound hS.2.2.1))

/-- Complete SAME-run polynomial *numerical charges* and chronological peak
for actual paid code/full-input conversion, Eval and whole-store graph
delivery, beside the SAME-code ordinary exponential witness. Physical
operation adequacy and initial source/layout coverage remain separate. -/
theorem r15HeapFixed_numerical_separation (j : Nat) (s : Tree) :
    ∃ n r out T N es,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      T.store.length ≤ r15HeapFixedCapacity j s ∧
      T.memo.length ≤ 3 * r15HeapFixedBudget j + 1 ∧
      out = r15HeapWireGraph T.store r ∧
      out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      T.traceRev = es.reverse ∧ es.length ≤ r15HeapFixedEventCount j s ∧
      r15HeapTrace_sum r15HeapEvent.steps es ≤ r15HeapFixedWorkPolynomial j s ∧
      r15HeapTrace_sum r15HeapEvent.allocated es ≤ r15HeapFixedWorkPolynomial j s ∧
      (∀ live, r15HeapTrace_valid live es ∧
        r15HeapTrace_final live es = live + r15HeapPayload T + out.length ∧
        r15HeapTrace_peak live es ≤ live + r15HeapFixedWorkPolynomial j s +
          r15HeapFixedEventLimit j s) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, hpipe, he, hm, hv, hn, hc, hq, hl, hwire, hg,
    htrace, hord, hsize⟩ := r15HeapFixed_polynomial_graph j s
  obtain ⟨es, ht, hcount, halloc, hflow⟩ := htrace
  have hp := r15HeapFixedPipeline_envelope hpipe
  have henv := r15HeapEnvelope_on_delta hp (by simpa using ht)
  have hbnd : ∀ e ∈ es, r15HeapEventEnvelope (r15HeapFixedInputSize j s)
      (r15HeapFixedCapacity j s) (3 * r15HeapFixedBudget j + 1) e :=
    fun e hmem => r15HeapEventEnvelope_mono (henv e hmem) (Nat.le_refl _) hq hl
  have hs := r15HeapTrace_sum_bound r15HeapEvent.steps es (r15HeapFixedEventLimit j s)
    (fun e hmem => (hbnd e hmem).1)
  have hA := r15HeapTrace_sum_bound r15HeapEvent.allocated es (r15HeapFixedEventLimit j s)
    (fun e hmem => (hbnd e hmem).2.1)
  have hs' : r15HeapTrace_sum r15HeapEvent.steps es ≤ r15HeapFixedWorkPolynomial j s :=
    Nat.le_trans hs (Nat.mul_le_mul_right _ hcount)
  have hA' : r15HeapTrace_sum r15HeapEvent.allocated es ≤ r15HeapFixedWorkPolynomial j s :=
    Nat.le_trans hA (Nat.mul_le_mul_right _ hcount)
  refine ⟨n, r, out, T, N, es, hpipe, he, hm, hv, hc, hn, hq, hl, hwire, hg,
    ht, hcount, hs', hA', ?_, hord, hsize⟩
  intro live
  obtain ⟨hvalid, hfinal⟩ := hflow live
  have hpeak := r15HeapTrace_peak_le_alloc live (r15HeapFixedEventLimit j s) es halloc
    (fun e hmem => (hbnd e hmem).2.2)
  exact ⟨hvalid, hfinal, Nat.le_trans hpeak
    (Nat.add_le_add_right (Nat.add_le_add_left hA' live) _)⟩

/-- Instantiation of the original shared resource interface. The report is
calculated from this run's new trace; none of its polynomial bounds is an
assumed result-record field. This remains numerical event accounting. -/
theorem r15HeapFixed_resource_report (live j : Nat) (s : Tree) :
    ∃ r out T N, ∃ R : r15HeapResource,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      R = r15HeapTrace_resource live T.traceRev.reverse .graph out.length ∧
      R.executionSteps ≤ r15HeapFixedWorkPolynomial j s ∧
      R.allocatedCells ≤ r15HeapFixedWorkPolynomial j s ∧
      R.liveCells = live + r15HeapPayload T + out.length ∧
      R.peakCells ≤ live + r15HeapFixedWorkPolynomial j s + r15HeapFixedEventLimit j s ∧
      R.outputKind = .graph ∧ R.outputLength = out.length ∧
      r15HeapTrace_valid live T.traceRev.reverse := by
  obtain ⟨n, r, out, T, N, es, hp, he, hm, hv, hc, hn, hq, hl, hw, hg,
    ht, hcount, hs, hA, hflow, hord, hsize⟩ := r15HeapFixed_numerical_separation j s
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow live
  have hrev : T.traceRev.reverse = es := by rw [ht, List.reverse_reverse]
  refine ⟨r, out, T, N, r15HeapTrace_resource live es .graph out.length,
    hp, hm, hv, ?_, hs, hA, hfinal, hpeak, rfl, rfl, ?_⟩
  · rw [hrev]
  · simpa only [hrev] using hvalid

end Tree
end TreeCalculus
