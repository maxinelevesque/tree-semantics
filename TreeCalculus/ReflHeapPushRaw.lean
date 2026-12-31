/-
# Total benchmark wrapper on raw source-token input

The fixed program's code tokens and coefficient instructions are program data.
The raw argument may be any token list. Actual elementary source/fuel
preparation either rejects with all spent work retained, or exhibits the
benchmark argument grammar and exact constructed fuel. In the latter case
the SAME fixed program runs through heap conversion, all recursive K/S/T
cases, paid emission and paid graph readback. A single path/chronological
trace covers every phase, including rejection. No source Tree/fuel layout or
adequacy/cost fields are assumptions of this theorem.

The raw wrapper is explicitly for this fixed benchmark input grammar. General
successful evaluator adequacy remains generic in Full/Quant; arbitrary-program
failure classification, external byte/token-list layout, compiler execution,
and host runtime are not proved.
-/
import TreeCalculus.ReflHeapPushRawBounds

namespace TreeCalculus
namespace Tree

def rhpRawInstalledStart (xs : List rhpSourceToken) : rhpInstalledCfg :=
  .readCode (.read (rhpSourceWire r15HeapFixedCode) []) xs
    (rhpUnaryOf rps14MultiGroupDoubleCoefficient)

def rhpRawInstalledInitial (xs : List rhpSourceToken) : Nat :=
  2 * r15HeapFixedCode.size + 2 * xs.length + 2 * rps14MultiGroupDoubleCoefficient + 256

/-- Rejection is a terminal safe result. Successful results expose the exact
original input grammar, pipeline equation, modeled value and compact graph;
expanded output is an interpretation, never a polynomial serialization claim. -/
def rhpRawInstalledOutcome (xs : List rhpSourceToken) : rhpInstalledCfg → Prop
  | .failed => True
  | .done D out H capacity root =>
      ∃ j s n r T N,
        xs = rhpSourceWire (r15HeapFixedArg j s) ∧
        r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
        EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
        r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
        T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
        out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
        D = rhpRuntimeOf T ∧ H = rhpStoreOf T.store ∧
        capacity = rhpUnaryOf T.store.length ∧ root = rhpUnaryOf r ∧
        (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
          (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
        (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1)
  | _ => False

/-- Every raw token input has a real terminal path with a polynomial work
bound in its length, exact runner equation, safe rejection or faithful
same-program graph result, and chronological allocation/peak from that path. -/
theorem rhpInstalled_raw_total (xs : List rhpSourceToken) :
    ∃ d steps allocated, ∃ es : r15HeapTrace,
      rhpInstalledExec (rhpRawInstalledStart xs) steps allocated d ∧
      rhpInstalledRunFor steps (rhpRawInstalledStart xs) = (allocated, d) ∧
      rhpRawInstalledOutcome xs d ∧ steps ≤ rhpRawInstalledWorkBound xs.length ∧
      allocated ≤ 16 * rhpRawInstalledWorkBound xs.length ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRawInstalledInitial xs) es ∧
      r15HeapTrace_peak (rhpRawInstalledInitial xs) es = rhpRawInstalledInitial xs + allocated := by
  suffices h : ∃ d steps allocated,
      rhpInstalledExec (rhpRawInstalledStart xs) steps allocated d ∧
      rhpRawInstalledOutcome xs d ∧ steps ≤ rhpRawInstalledWorkBound xs.length by
    obtain ⟨d, steps, allocated, hp, hout, hb⟩ := h
    have ha := Nat.le_trans (rhpInstalledExec_allocation hp) (Nat.mul_le_mul_left 16 hb)
    obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpInstalledExec_chronological hp
    obtain ⟨hv, hf, hpeak⟩ := hflow (rhpRawInstalledInitial xs)
    exact ⟨d, steps, allocated, es, hp, rhpInstalledExec_runFor hp,
      hout, hb, ha, hn, hsum, hv, hpeak⟩
  obtain ⟨tc, ac, hC, hCB⟩ := rhpSource_complete_runs r15HeapFixedCode
  obtain ⟨dA, ta, aa, hA, hATerm, hABound⟩ := rhpSource_total (.read xs [])
  have hAB : ta ≤ 5 * xs.length + 1 := by
    simpa only [rhpSourceRank, rhpSourceStack_weight, Nat.add_zero] using hABound
  let boot := rhpUnaryOf rps14MultiGroupDoubleCoefficient
  have h0 : rhpInstalledStep (.readCode (.done r15HeapFixedCode) xs boot) 8
      (.readArg (.read xs []) r15HeapFixedCode boot) := .control (a := 8) (by rfl)
  have hp := rhpInstalledExec_trans
    (rhpInstalledExec_trans (rhpInstalledExec_code hC xs boot) (rhpInstalledExec_one h0))
      (rhpInstalledExec_argument hA r15HeapFixedCode boot)
  have hp' : rhpInstalledExec (rhpRawInstalledStart xs) (tc + ta + 1) (ac + aa + 8)
      (.readArg dA r15HeapFixedCode boot) := by
    simpa only [rhpRawInstalledStart, boot, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hp
  cases dA with
  | read rest k => cases hATerm
  | returning t rest k => cases hATerm
  | failed rest =>
    have hs : rhpInstalledStep (.readArg (.failed rest) r15HeapFixedCode boot) 0 .failed :=
      .control (a := 0) (by rfl)
    have hp := rhpInstalledExec_trans hp' (rhpInstalledExec_one hs)
    refine ⟨.failed, tc + ta + 2, ac + aa + 8, ?_, True.intro, ?_⟩
    · simpa only [Nat.add_assoc, Nat.add_zero] using hp
    · dsimp only [rhpRawInstalledWorkBound, rhpRawPrepareBound]
      omega
  | done arg =>
    have hsize := rhpSource_success_size hA
    obtain ⟨dF, tf, af, hF, hFTerm, hFBound⟩ := rhpFuel_total (.boot boot [] arg)
    have hFB : tf ≤ rhpFuelRawBudget rps14MultiGroupDoubleCoefficient xs.length := by
      simpa only [rhpFuelRank, rhpFuelRawBudget, boot, rhpUnaryOf_length,
        List.length_nil, Nat.add_zero, hsize] using hFBound
    have h1 : rhpInstalledStep (.readArg (.done arg) r15HeapFixedCode boot) 8
        (.fuel (.boot boot [] arg) r15HeapFixedCode arg) := .control (a := 8) (by rfl)
    have hp := rhpInstalledExec_trans (rhpInstalledExec_trans hp' (rhpInstalledExec_one h1))
      (rhpInstalledExec_fuel hF r15HeapFixedCode arg)
    have hp' : rhpInstalledExec (rhpRawInstalledStart xs) (tc + ta + tf + 2) (ac + aa + af + 16)
        (.fuel dF r15HeapFixedCode arg) := by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp
    cases dF with
    | boot code coefficient arg => cases hFTerm
    | outer coefficient arg => cases hFTerm
    | env coefficient env => cases hFTerm
    | tail coefficient n tail => cases hFTerm
    | scan coefficient n out => cases hFTerm
    | copy coefficient todo out resume => cases hFTerm
    | failed =>
      have hs : rhpInstalledStep (.fuel .failed r15HeapFixedCode arg) 0 .failed :=
        .control (a := 0) (by rfl)
      have hp := rhpInstalledExec_trans hp' (rhpInstalledExec_one hs)
      refine ⟨.failed, tc + ta + tf + 3, ac + aa + af + 16, ?_, True.intro, ?_⟩
      · simpa only [Nat.add_assoc, Nat.add_zero] using hp
      · dsimp only [rhpRawInstalledWorkBound, rhpRawPrepareBound]
        omega
    | done fuel =>
      obtain ⟨j, s, hxs, harg, hfuel, hEnvelope⟩ := rhpReadback_bound_by_raw hA hF
      obtain ⟨n, r, out, T, N, tr, ar, er, hpipe, he, hm, hv, hc, hn, hwire, hlen,
        hR, hRRun, hRB, hRA, hRL, hRS, hRV, hRP, hRPB, hdecoded, hord, hsize⟩ :=
        rhpFixed_readback_quantitative j s
      have h2 : rhpInstalledStep (.fuel (.done fuel) r15HeapFixedCode arg) 8
          (.execute (rhpFixedReadbackStart j s)) := .control (a := 8) (by
        rw [harg, hfuel]
        rfl)
      have h3 : rhpInstalledStep
          (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
            (rhpUnaryOf T.store.length) (rhpUnaryOf r))) 0
          (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
            (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := .control (a := 0) (by rfl)
      have hp := rhpInstalledExec_trans
        (rhpInstalledExec_trans (rhpInstalledExec_trans hp' (rhpInstalledExec_one h2))
          (rhpInstalledExec_execution hR)) (rhpInstalledExec_one h3)
      have hp' : rhpInstalledExec (rhpRawInstalledStart xs)
          (tc + ta + tf + tr + 4) (ac + aa + af + ar + 24)
          (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
            (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero] using hp
      have hOut : rhpRawInstalledOutcome xs (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r)) :=
        ⟨j, s, n, r, T, N, hxs, hpipe, he, hm, hv, hc, hn, hwire, hlen,
          rfl, rfl, rfl, rfl, hord, hsize⟩
      have hReadback : tr ≤ rhpFixedReadbackWorkBound xs.length (num xs.length) :=
        Nat.le_trans hRB hEnvelope
      refine ⟨_, tc + ta + tf + tr + 4, ac + aa + af + ar + 24, hp', hOut, ?_⟩
      dsimp only [rhpRawInstalledWorkBound, rhpRawPrepareBound]
      omega

/-- On every valid family input, the same start has the constructed successful
whole-pipeline path and the ordinary exponential witness. Rejection in the
all-raw theorem does not replace the successful benchmark execution. -/
theorem rhpRaw_family_success (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated, ∃ es : r15HeapTrace,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpInstalledExec (rhpRawInstalledStart (rhpSourceWire (r15HeapFixedArg j s))) steps allocated
        (.done (rhpRuntimeOf T) out (rhpStoreOf T.store) (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      rhpInstalledRunFor steps (rhpRawInstalledStart (rhpSourceWire (r15HeapFixedArg j s))) =
        (allocated, .done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      steps ≤ rhpFixedInstalledWorkBound j s ∧ allocated ≤ 16 * rhpFixedInstalledWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRawInstalledInitial (rhpSourceWire (r15HeapFixedArg j s))) es ∧
      r15HeapTrace_peak (rhpRawInstalledInitial (rhpSourceWire (r15HeapFixedArg j s))) es =
        rhpRawInstalledInitial (rhpSourceWire (r15HeapFixedArg j s)) + allocated ∧
      rhpRawInstalledInitial (rhpSourceWire (r15HeapFixedArg j s)) + allocated ≤
        rhpRawInstalledInitial (rhpSourceWire (r15HeapFixedArg j s)) + 16 * rhpFixedInstalledWorkBound j s ∧
      r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
        some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s) (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  simpa only [rhpRawInstalledStart, rhpFixedInstalledStart, rhpRawInstalledInitial,
    rhpFixedInstalledInitial, r15HeapFixedInputSize, rhpSourceWire_length, Nat.mul_add,
    Nat.add_assoc] using rhpFixed_installed_quantitative j s

end Tree
end TreeCalculus
