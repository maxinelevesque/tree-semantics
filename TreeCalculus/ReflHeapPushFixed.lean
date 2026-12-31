/-
# The same fixed compiled program on the explicit conversion/evaluation machine

This instantiates the actual code/input conversion and full recursive machine
on the very same original fixed-pipeline witnesses. It retains the exact
ordered final heap/memo/counter and its specified delivered graph, alongside
the same-program ordinary exponential execution witness. Chronological
allocation is derived from the one front-machine path across both encoders
and recursive evaluation; separately supplied phase peaks are not added.

Not proved here: a polynomial bound on full recursive machine transitions,
paid output emission/parser, construction of the supplied source/fuel layout,
host runtime, or the complete operational exponential/polynomial separation.
The front machine computes a graph root. The wire below is the EXACT original
delivery specification, not a claim that this front machine emits it for free.
-/
import TreeCalculus.ReflHeapPushFront

namespace TreeCalculus
namespace Tree

theorem rhpDelivery_raw {S T : r15HeapMachine} {r : Nat} {out : List r15HeapWire}
    (h : r15HeapDeliverGraphM r S = some (out, T)) :
    r15HeapStable S T ∧ out = r15HeapWireGraph T.store r := by
  unfold r15HeapDeliverGraphM at h
  split at h
  · cases h
    exact ⟨r15HeapStable_charge _ _, rfl⟩
  · cases h

def rhpFixedStart (j : Nat) (s : Tree) : rhpFrontCfg :=
  .encodeCode ⟨rhpRuntimeOf {}, .visit r15HeapFixedCode, []⟩
    (r15HeapFixedArg j s) (rhpUnaryOf (r15HeapFixedBudget j + 1))

def rhpFixedInitial (j : Nat) (s : Tree) : Nat :=
  rhpFrontInitial {} r15HeapFixedCode (r15HeapFixedArg j s) (r15HeapFixedBudget j + 1)

/-- Actual recursive root computation for the same fixed compiled program,
same input and exact original delivered graph. The finite machine work total
is intentionally not mislabeled polynomial before its quantitative proof. -/
theorem rhpFixed_root_execution (j : Nat) (s : Tree) :
    ∃ n a b r out S1 S2 U T N steps allocated es,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      r15HeapEncodePaid r15HeapFixedCode {} = some (a, S1) ∧
      r15HeapEncodePaid (r15HeapFixedArg j s) S1 = some (b, S2) ∧
      r15HeapEval (r15HeapFixedBudget j + 1) .app a b S2 = some (r, U) ∧
      r15HeapDeliverGraphM r U = some (out, T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      T.store.length ≤ r15HeapFixedCapacity j s ∧
      T.memo.length ≤ 3 * r15HeapFixedBudget j + 1 ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpFrontExec (rhpFixedStart j s) steps allocated (.done (rhpRuntimeOf T) (rhpUnaryOf r)) ∧
      rhpFrontRunFor steps (rhpFixedStart j s) = (allocated, .done (rhpRuntimeOf T) (rhpUnaryOf r)) ∧
      allocated ≤ 16 * steps ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFixedInitial j s) es ∧
      r15HeapTrace_peak (rhpFixedInitial j s) es = rhpFixedInitial j s + allocated ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, hpipe, he, hmodel, hvalue, hn, hcounter, hQ, hL,
    hwire, hlength, hsourceTrace, hord, hsize⟩ := r15HeapFixed_polynomial_graph j s
  have hparts := hpipe
  simp only [r15HeapFixedPipeline, r15HeapBind_iff, r15HeapPure_iff, Prod.mk.injEq] at hparts
  obtain ⟨a, S1, hcode, b, S2, harg, rr, U, heval, wire, V, hdeliver,
    ⟨hroot, houtput⟩, hstate⟩ := hparts
  subst rr
  subst wire
  subst V
  obtain ⟨tcode, acode, targ, aarg, teval, aeval, hC, hA, hE, hCB, hAB, hfront⟩ :=
    rhpFront_simulates r15HeapModel_empty hcode harg heval
  have hstable := (rhpDelivery_raw hdeliver).1
  have hrep := rhpRuntimeOf_stable hstable
  have hpath : rhpFrontExec (rhpFixedStart j s)
      (tcode + targ + teval + 3) (acode + aarg + aeval + 16)
      (.done (rhpRuntimeOf T) (rhpUnaryOf r)) := by
    simpa only [rhpFixedStart, hrep] using hfront
  obtain ⟨es, hcount, halloc, hflow⟩ := rhpFrontExec_chronological hpath
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpFixedInitial j s)
  exact ⟨n, a, b, r, out, S1, S2, U, T, N, tcode + targ + teval + 3,
    acode + aarg + aeval + 16, es, hpipe, hcode, harg, heval, hdeliver, he,
    hmodel, hvalue, hcounter, hn, hQ, hL, hwire, hlength, hpath,
    rhpFrontExec_runFor hpath, rhpFrontExec_allocation hpath, hcount, halloc,
    hvalid, hpeak, hord, hsize⟩

end Tree
end TreeCalculus
