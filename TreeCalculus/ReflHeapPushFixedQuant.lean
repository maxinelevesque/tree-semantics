/-
# Same-fixed-program elementary root computation with polynomial resources

Both source-tree encodings and full recursive K/S/T evaluation occur on one
executable front-machine path. The evaluator transition bound comes from the
fresh-event payment induction, then the SAME original pipeline's numerical
polynomial. The ordinary exponential witness uses the identical fixed code
and input. Allocation and persistent peak derive from this actual path.

Not proved here: emission/readback of the specified wire graph, construction
of the supplied source/unary-fuel layout, all raw failures, host runtime, or
the complete delivered-pipeline operational separation. This new c1 group
is unchecked. The old four-module Space checkpoint stays independently green.
-/
import TreeCalculus.ReflHeapPushQuant

namespace TreeCalculus
namespace Tree

theorem rhpDelivery_work_mono {S T : r15HeapMachine} {r : Nat} {out : List r15HeapWire}
    (h : r15HeapDeliverGraphM r S = some (out, T)) :
    rhpSourceWork S ≤ rhpSourceWork T := by
  unfold r15HeapDeliverGraphM at h
  split at h
  · cases h
    have hw := rhpSourceWork_charge S
      { steps := ((r15HeapWireGraph S.store r).length + 1) ^ 2 + S.store.length + r + 1,
        allocated := (r15HeapWireGraph S.store r).length,
        retained := (r15HeapWireGraph S.store r).length,
        workspace := 2 * (r15HeapWireGraph S.store r).length + S.store.length + r + 2 }
    omega
  · cases h

theorem rhpEncodeBudget_mono {q Q : Nat} (h : q ≤ Q) (t : Tree) :
    rhpEncodeBudget q t ≤ rhpEncodeBudget Q t :=
  Nat.mul_le_mul_left t.size
    (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 2))

/-- Composition of three ACTUAL phase executions; no assumed adequacy or
cost fields are installed in the front machine. -/
theorem rhpFront_compose {S S1 S2 T : r15HeapMachine} {code arg : Tree}
    {fuel a b r tc ac ta aa te ae : Nat}
    (hC : rhpEncodeExec ⟨rhpRuntimeOf S, .visit code, []⟩ tc ac
      ⟨rhpRuntimeOf S1, .done (rhpUnaryOf a), []⟩)
    (hA : rhpEncodeExec ⟨rhpRuntimeOf S1, .visit arg, []⟩ ta aa
      ⟨rhpRuntimeOf S2, .done (rhpUnaryOf b), []⟩)
    (hE : rhpRExec ⟨rhpRuntimeOf S2, .start (rhpCallOf fuel .app a b), []⟩ te ae
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) :
    rhpFrontExec (.encodeCode ⟨rhpRuntimeOf S, .visit code, []⟩ arg (rhpUnaryOf fuel))
      (tc + ta + te + 3) (ac + aa + ae + 16) (.done (rhpRuntimeOf T) (rhpUnaryOf r)) := by
  have h0 : rhpFrontControl
      (.encodeCode ⟨rhpRuntimeOf S1, .done (rhpUnaryOf a), []⟩ arg (rhpUnaryOf fuel)) =
      some (8, .encodeArg ⟨rhpRuntimeOf S1, .visit arg, []⟩ (rhpUnaryOf a) (rhpUnaryOf fuel)) := rfl
  have h1 : rhpFrontControl
      (.encodeArg ⟨rhpRuntimeOf S2, .done (rhpUnaryOf b), []⟩ (rhpUnaryOf a) (rhpUnaryOf fuel)) =
      some (8, .evaluate ⟨rhpRuntimeOf S2, .start (rhpCallOf fuel .app a b), []⟩) := rfl
  have h2 : rhpFrontControl (.evaluate ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) =
      some (0, .done (rhpRuntimeOf T) (rhpUnaryOf r)) := rfl
  have hp := rhpFrontExec_trans (rhpFrontExec_code hC arg (rhpUnaryOf fuel))
    (rhpFrontExec_one (.control h0))
  have hp := rhpFrontExec_trans hp (rhpFrontExec_arg hA (rhpUnaryOf a) (rhpUnaryOf fuel))
  have hp := rhpFrontExec_trans hp (rhpFrontExec_one (.control h1))
  have hp := rhpFrontExec_trans hp (rhpFrontExec_eval hE)
  have hp := rhpFrontExec_trans hp (rhpFrontExec_one (.control h2))
  have hzero : (0 : Fin 9).val = 0 := rfl
  have height : (8 : Fin 9).val = 8 := rfl
  simpa only [hzero, height, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero] using hp

/-- A cubic conversion term plus 32 times the accepted SAME-run quintic
source-work polynomial and six finite phase/finalization steps. -/
def rhpFixedRootWorkBound (j : Nat) (s : Tree) : Nat :=
  rhpEncodeBudget (r15HeapFixedCapacity j s) r15HeapFixedCode +
    rhpEncodeBudget (r15HeapFixedCapacity j s) (r15HeapFixedArg j s) +
    32 * r15HeapFixedWorkPolynomial j s + 6

theorem rhpFixedInitial_formula (j : Nat) (s : Tree) :
    rhpFixedInitial j s =
      3 * r15HeapFixedCode.size + 3 * (r15HeapFixedArg j s).size +
        2 * (r15HeapFixedBudget j + 1) + 132 := by
  simp only [rhpFixedInitial, rhpFrontInitial, rhpRuntimeFootprint, rhpRuntimeOf,
    rhpStoreOf, rhpMemoOf, List.map_nil, rhpStoreFootprint, rhpMemoFootprint,
    rhpUnaryOf_zero, List.length_nil, Nat.mul_zero, Nat.add_zero]
  omega

/-- Successful polynomial elementary evaluation of the SAME fixed compiled
program beside its ordinary exponential witness. The wire is the exact
original delivery specification; no free emission is claimed. -/
theorem rhpFixed_root_quantitative (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated es,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      T.store.length ≤ r15HeapFixedCapacity j s ∧
      T.memo.length ≤ 3 * r15HeapFixedBudget j + 1 ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpFrontExec (rhpFixedStart j s) steps allocated (.done (rhpRuntimeOf T) (rhpUnaryOf r)) ∧
      rhpFrontRunFor steps (rhpFixedStart j s) = (allocated, .done (rhpRuntimeOf T) (rhpUnaryOf r)) ∧
      steps ≤ rhpFixedRootWorkBound j s ∧ allocated ≤ 16 * rhpFixedRootWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFixedInitial j s) es ∧
      r15HeapTrace_peak (rhpFixedInitial j s) es = rhpFixedInitial j s + allocated ∧
      rhpFixedInitial j s + allocated ≤ rhpFixedInitial j s + 16 * rhpFixedRootWorkBound j s ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, sourceEvents, hpipe, he, hmodel, hvalue, hcounter, hn,
    hQ, hL, hwire, hlength, htrace, hcount, hwork, hsourceAlloc, hsourceFlow, hord, hsize⟩ :=
    r15HeapFixed_numerical_separation j s
  have hparts := hpipe
  simp only [r15HeapFixedPipeline, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hparts
  obtain ⟨a, S1, hcode, b, S2, harg, rr, U, heval, wire, V, hdeliver,
    ⟨hroot, houtput⟩, hstate⟩ := hparts
  subst rr
  subst wire
  subst V
  obtain ⟨hS1, ha⟩ := r15HeapEncodePaid_actual r15HeapFixedCode r15HeapModel_empty hcode
  obtain ⟨hS2, hb⟩ := r15HeapEncodePaid_actual (r15HeapFixedArg j s) hS1 harg
  have envArg := r15HeapEncodePaid_envelope (r15HeapFixedArg j s) hS1 harg
  have ha2 : a < S2.store.length := Nat.lt_of_lt_of_le ha envArg.1
  have envEval := r15HeapEval_envelope (r15HeapFixedBudget j + 1) .app S2 U [] a b r hS2 ha2 hb heval
  have hstable := (rhpDelivery_raw hdeliver).1
  have hrep := rhpRuntimeOf_stable hstable
  have hUQ : U.store.length ≤ r15HeapFixedCapacity j s := by simpa only [hstable.1] using hQ
  have hS2Q := Nat.le_trans envEval.1 hUQ
  have hS1Q := Nat.le_trans envArg.1 hS2Q
  obtain ⟨tc, ac, hC, hCB, hCA⟩ := rhpEncodePaid_machine r15HeapFixedCode r15HeapModel_empty hcode
  obtain ⟨ta, aa, hA, hAB, hAA⟩ := rhpEncodePaid_machine (r15HeapFixedArg j s) hS1 harg
  obtain ⟨te, ae, hE, hExec, hPaid, hEA⟩ := rhpFull_paid_done heval
  have hworkT : rhpSourceWork T ≤ r15HeapFixedWorkPolynomial j s := by
    simpa only [rhpSourceWork, htrace, rhpTrace_sum_reverse] using hwork
  have hworkU := Nat.le_trans (rhpDelivery_work_mono hdeliver) hworkT
  have hte : te ≤ 32 * r15HeapFixedWorkPolynomial j s + 1 := by omega
  have htc : tc ≤ rhpEncodeBudget (r15HeapFixedCapacity j s) r15HeapFixedCode + 1 :=
    Nat.le_trans hCB (Nat.add_le_add_right (rhpEncodeBudget_mono hS1Q _) 1)
  have hta : ta ≤ rhpEncodeBudget (r15HeapFixedCapacity j s) (r15HeapFixedArg j s) + 1 :=
    Nat.le_trans hAB (Nat.add_le_add_right (rhpEncodeBudget_mono hS2Q _) 1)
  have hpath : rhpFrontExec (rhpFixedStart j s) (tc + ta + te + 3) (ac + aa + ae + 16)
      (.done (rhpRuntimeOf T) (rhpUnaryOf r)) := by
    simpa only [rhpFixedStart, hrep] using rhpFront_compose hC hA hE
  have hsteps : tc + ta + te + 3 ≤ rhpFixedRootWorkBound j s := by
    dsimp only [rhpFixedRootWorkBound]
    omega
  have halloc := Nat.le_trans (rhpFrontExec_allocation hpath) (Nat.mul_le_mul_left 16 hsteps)
  obtain ⟨es, hlen, hsum, hflow⟩ := rhpFrontExec_chronological hpath
  obtain ⟨hv, hf, hp⟩ := hflow (rhpFixedInitial j s)
  exact ⟨n, r, out, T, N, tc + ta + te + 3, ac + aa + ae + 16, es,
    hpipe, he, hmodel, hvalue, hcounter, hn, hQ, hL, hwire, hlength, hpath,
    rhpFrontExec_runFor hpath, hsteps, halloc, hlen, hsum, hv, hp,
    Nat.add_le_add_left halloc _, hord, hsize⟩

end Tree
end TreeCalculus
