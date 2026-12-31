/-
# Same-program pipeline from serialized source tokens, constructing all fuel

Source constructor trees and the variable unary fuel are now allocated by
actual elementary phases before heap conversion/evaluation/emission/readback.
The fixed coefficient instruction list is program code, counted in initial
storage; boot executes it to construct coefficient data. No input-dependent
fuel word or source constructor layout is supplied to this start state.

Every submachine step is embedded individually. Intermediate code/argument
roots remain explicit held fields. One chronological trace includes all
construction, scratch, continuations, graph words and decoded output.

Not proved here: external byte-to-token/list layout, full arbitrary-program
raw evaluator failure classification, program compiler implementation, or
host runtime.
-/
import TreeCalculus.ReflHeapPushReadback
import TreeCalculus.ReflHeapPushFuel

namespace TreeCalculus
namespace Tree

inductive rhpInstalledCfg where
  | readCode : rhpSourceCfg → List rhpSourceToken → rhpUnary → rhpInstalledCfg
  | readArg : rhpSourceCfg → Tree → rhpUnary → rhpInstalledCfg
  | fuel : rhpFuelCfg → Tree → Tree → rhpInstalledCfg
  | execute : rhpReadbackCfg → rhpInstalledCfg
  | done : rhpRuntime → List r15HeapWire → rhpStore → rhpUnary → rhpUnary → rhpInstalledCfg
  | failed : rhpInstalledCfg

def rhpInstalledControl : rhpInstalledCfg → Option (Fin 9 × rhpInstalledCfg)
  | .readCode (.done code) arg boot => some (8, .readArg (.read arg []) code boot)
  | .readCode (.failed _) _ _ => some (0, .failed)
  | .readArg (.done arg) code boot => some (8, .fuel (.boot boot [] arg) code arg)
  | .readArg (.failed _) _ _ => some (0, .failed)
  | .fuel (.done fuel) code arg =>
      some (8, .execute (.compute (.compute
        (.encodeCode ⟨rhpRuntimeOf {}, .visit code, []⟩ arg fuel))))
  | .fuel .failed _ _ => some (0, .failed)
  | .execute (.done D out H capacity r) => some (0, .done D out H capacity r)
  | .execute (.failed _ _) => some (0, .failed)
  | _ => none

inductive rhpInstalledStep : rhpInstalledCfg → Nat → rhpInstalledCfg → Prop where
  | code {c d arg boot a} : rhpSourceStep c a d →
      rhpInstalledStep (.readCode c arg boot) a (.readCode d arg boot)
  | argument {c d code boot a} : rhpSourceStep c a d →
      rhpInstalledStep (.readArg c code boot) a (.readArg d code boot)
  | fuel {c d code arg a} : rhpFuelStep c a d →
      rhpInstalledStep (.fuel c code arg) a (.fuel d code arg)
  | execution {c d a} : rhpReadbackStep c a d → rhpInstalledStep (.execute c) a (.execute d)
  | control {c d} {a : Fin 9} : rhpInstalledControl c = some (a, d) → rhpInstalledStep c a.val d

inductive rhpInstalledExec : rhpInstalledCfg → Nat → Nat → rhpInstalledCfg → Prop where
  | refl (c) : rhpInstalledExec c 0 0 c
  | cons {c d e t a b} : rhpInstalledStep c a d → rhpInstalledExec d t b e →
      rhpInstalledExec c (t + 1) (a + b) e

theorem rhpInstalledExec_one {c d : rhpInstalledCfg} {a : Nat} (h : rhpInstalledStep c a d) :
    rhpInstalledExec c 1 a d := by simpa using rhpInstalledExec.cons h (rhpInstalledExec.refl d)

theorem rhpInstalledExec_trans {c d e : rhpInstalledCfg} {s t a b : Nat}
    (h : rhpInstalledExec c s a d) (g : rhpInstalledExec d t b e) :
    rhpInstalledExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpInstalledExec.cons hs (ih g)

theorem rhpInstalledExec_code {c d : rhpSourceCfg} {t a : Nat} (h : rhpSourceExec c t a d)
    (arg : List rhpSourceToken) (boot : rhpUnary) :
    rhpInstalledExec (.readCode c arg boot) t a (.readCode d arg boot) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.code hs) ih

theorem rhpInstalledExec_argument {c d : rhpSourceCfg} {t a : Nat} (h : rhpSourceExec c t a d)
    (code : Tree) (boot : rhpUnary) : rhpInstalledExec (.readArg c code boot) t a (.readArg d code boot) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.argument hs) ih

theorem rhpInstalledExec_fuel {c d : rhpFuelCfg} {t a : Nat} (h : rhpFuelExec c t a d)
    (code arg : Tree) : rhpInstalledExec (.fuel c code arg) t a (.fuel d code arg) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.fuel hs) ih

theorem rhpInstalledExec_execution {c d : rhpReadbackCfg} {t a : Nat} (h : rhpReadbackExec c t a d) :
    rhpInstalledExec (.execute c) t a (.execute d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.execution hs) ih

theorem rhpInstalledStep_allocation {c d : rhpInstalledCfg} {a : Nat} (h : rhpInstalledStep c a d) :
    a ≤ 16 := by
  cases h with
  | code h => have hb := rhpSourceStep_allocation h; omega
  | argument h => have hb := rhpSourceStep_allocation h; omega
  | fuel h => have hb := rhpFuelStep_allocation h; omega
  | execution h => exact rhpReadbackStep_allocation h
  | @control c d label h => have hb := label.isLt; omega

theorem rhpInstalledExec_allocation {c d : rhpInstalledCfg} {t a : Nat} (h : rhpInstalledExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpInstalledStep_allocation hs; omega

def rhpInstalledNext (c : rhpInstalledCfg) : Option (Nat × rhpInstalledCfg) :=
  match rhpInstalledControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | .readCode q arg boot =>
        (rhpSourceNext q).map (fun p => (p.1.val, .readCode p.2 arg boot))
    | .readArg q code boot =>
        (rhpSourceNext q).map (fun p => (p.1.val, .readArg p.2 code boot))
    | .fuel q code arg => (rhpFuelNext q).map (fun p => (p.1.val, .fuel p.2 code arg))
    | .execute q => (rhpReadbackNext q).map (fun p => (p.1, .execute p.2))
    | _ => none

theorem rhpInstalledControl_code_none {c d : rhpSourceCfg} {a : Nat}
    (h : rhpSourceStep c a d) (arg : List rhpSourceToken) (boot : rhpUnary) :
    rhpInstalledControl (.readCode c arg boot) = none := by
  cases c <;> first | rfl | simp [rhpSourceStep, rhpSourceNext] at h

theorem rhpInstalledControl_argument_none {c d : rhpSourceCfg} {a : Nat}
    (h : rhpSourceStep c a d) (code : Tree) (boot : rhpUnary) :
    rhpInstalledControl (.readArg c code boot) = none := by
  cases c <;> first | rfl | simp [rhpSourceStep, rhpSourceNext] at h

theorem rhpInstalledControl_fuel_none {c d : rhpFuelCfg} {a : Nat}
    (h : rhpFuelStep c a d) (code arg : Tree) :
    rhpInstalledControl (.fuel c code arg) = none := by
  cases c <;> first | rfl | simp [rhpFuelStep, rhpFuelNext] at h

theorem rhpInstalledControl_execution_none {c d : rhpReadbackCfg} {a : Nat}
    (h : rhpReadbackStep c a d) : rhpInstalledControl (.execute c) = none := by
  have hn := rhpReadbackStep_next h
  cases c <;> first | rfl | simp [rhpReadbackNext, rhpReadbackControl] at hn

theorem rhpInstalledStep_next {c d : rhpInstalledCfg} {a : Nat} (h : rhpInstalledStep c a d) :
    rhpInstalledNext c = some (a, d) := by
  cases h with
  | code h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpInstalledNext, rhpInstalledControl_code_none h, hn, Option.map_some]
  | argument h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpInstalledNext, rhpInstalledControl_argument_none h, hn, Option.map_some]
  | fuel h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpInstalledNext, rhpInstalledControl_fuel_none h, hn, Option.map_some]
  | execution h =>
    simp only [rhpInstalledNext, rhpInstalledControl_execution_none h,
      rhpReadbackStep_next h, Option.map_some]
  | control h => simp only [rhpInstalledNext, h]

def rhpInstalledRunFor : Nat → rhpInstalledCfg → Nat × rhpInstalledCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpInstalledNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpInstalledRunFor n d
        (allocated + next.1, next.2)

theorem rhpInstalledExec_runFor {c d : rhpInstalledCfg} {steps allocated : Nat}
    (h : rhpInstalledExec c steps allocated d) : rhpInstalledRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => simp only [rhpInstalledRunFor, rhpInstalledStep_next hs, ih]

theorem rhpInstalledExec_chronological {c d : rhpInstalledCfg} {steps allocated : Nat}
    (h : rhpInstalledExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      (∀ e ∈ es, e.released = 0 ∧ e.retained = e.allocated ∧ e.workspace = 0) ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl c =>
    exact ⟨[], rfl, rfl, rfl, by simp, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, hsteps, halloc, hfields, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, hsteps]; omega
    · simp only [r15HeapTrace_sum, rhpBumpEvent, halloc]
    · intro event he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, rfl, rfl⟩
      · exact hfields event he
    · intro initial
      obtain ⟨hv, hf, hp⟩ := hflow (initial + a)
      constructor
      · simpa only [r15HeapTrace_valid, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero] using And.intro (Nat.zero_le (initial + a)) hv
      constructor
      · simpa only [r15HeapTrace_final, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_assoc] using hf
      · simp only [r15HeapTrace_peak, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_zero, hp]
        have hm : initial + a ≤ initial + a + b := by omega
        simpa only [Nat.add_assoc] using Nat.max_eq_right hm


/-- Both source token streams are explicit; the coefficient instruction
list is a fixed part of program code, independent of the input j and s. -/
def rhpFixedInstalledStart (j : Nat) (s : Tree) : rhpInstalledCfg :=
  .readCode (.read (rhpSourceWire r15HeapFixedCode) [])
    (rhpSourceWire (r15HeapFixedArg j s)) (rhpUnaryOf rps14MultiGroupDoubleCoefficient)

/-- Two words per source/program-instruction list link, plus a conservative
fixed register/controller baseline. Source trees, coefficient data, variable
fuel and all graph/buffer storage are allocated later on the actual path. -/
def rhpFixedInstalledInitial (j : Nat) (s : Tree) : Nat :=
  2 * r15HeapFixedInputSize j s + 2 * rps14MultiGroupDoubleCoefficient + 256

def rhpFixedInstalledWorkBound (j : Nat) (s : Tree) : Nat :=
  3 * r15HeapFixedInputSize j s + rhpFuelBudget rps14MultiGroupDoubleCoefficient j +
    rhpFixedReadbackWorkBound j s + 6

/-- The start state charges the actual source/program instruction lists;
there is no hidden initial source Tree or input-dependent fuel chain. -/
theorem rhpFixedInstalledInitial_formula (j : Nat) (s : Tree) :
    rhpFixedInstalledInitial j s =
      2 * (rhpSourceWire r15HeapFixedCode).length +
      2 * (rhpSourceWire (r15HeapFixedArg j s)).length +
      2 * (rhpUnaryOf rps14MultiGroupDoubleCoefficient).length + 256 := by
  simp only [rhpFixedInstalledInitial, r15HeapFixedInputSize, rhpSourceWire_length,
    rhpUnaryOf_length, Nat.mul_add]

/-- Explicit polynomial: paid source construction, coefficient/fuel work,
cubic interning conversion, the SAME-run quintic source envelope, and
quadratic emitted/readback graph work. -/
theorem rhpFixedInstalledWorkBound_formula (j : Nat) (s : Tree) :
    let D := r15HeapFixedInputSize j s
    let Q := r15HeapFixedCapacity j s
    rhpFixedInstalledWorkBound j s =
      3 * D + rhpFuelBudget rps14MultiGroupDoubleCoefficient j +
        (D * (64 * (Q + 1) ^ 2) + 32 * r15HeapFixedWorkPolynomial j s +
          35 * (Q + 1) ^ 2 + 32) := by
  dsimp only
  simp only [rhpFixedInstalledWorkBound, rhpFixedReadbackWorkBound,
    rhpFixedDeliverWorkBound, rhpFixedRootWorkBound, rhpEncodeBudget,
    r15HeapFixedInputSize, Nat.add_mul, Nat.mul_add]
  omega

/-- Same fixed code/input and ordinary exponential witness, now with source
constructor layout AND unary fuel construction paid before the full
conversion/evaluation/emission/readback path. All resource conclusions refer
to that single actual path from the explicit source-token start state. -/
theorem rhpFixed_installed_quantitative (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated, ∃ es : r15HeapTrace,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpInstalledExec (rhpFixedInstalledStart j s) steps allocated
        (.done (rhpRuntimeOf T) out (rhpStoreOf T.store) (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      rhpInstalledRunFor steps (rhpFixedInstalledStart j s) =
        (allocated, .done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      steps ≤ rhpFixedInstalledWorkBound j s ∧ allocated ≤ 16 * rhpFixedInstalledWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFixedInstalledInitial j s) es ∧
      r15HeapTrace_peak (rhpFixedInstalledInitial j s) es = rhpFixedInstalledInitial j s + allocated ∧
      rhpFixedInstalledInitial j s + allocated ≤
        rhpFixedInstalledInitial j s + 16 * rhpFixedInstalledWorkBound j s ∧
      r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
        some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨tc, ac, hC, hCB⟩ := rhpSource_complete_runs r15HeapFixedCode
  obtain ⟨ta, aa, hA, hAB⟩ := rhpSource_complete_runs (r15HeapFixedArg j s)
  obtain ⟨tf, af, hF, hFB⟩ := rhpFuel_fixed_runs j s
  obtain ⟨n, r, out, T, N, tr, ar, er, hpipe, he, hm, hv, hc, hn, hwire, hlen,
    hR, hRRun, hRB, hRA, hRL, hRS, hRV, hRP, hRPB, hdecoded, hord, hsize⟩ :=
    rhpFixed_readback_quantitative j s
  let boot := rhpUnaryOf rps14MultiGroupDoubleCoefficient
  have h0 : rhpInstalledStep
      (.readCode (.done r15HeapFixedCode) (rhpSourceWire (r15HeapFixedArg j s)) boot) 8
      (.readArg (.read (rhpSourceWire (r15HeapFixedArg j s)) []) r15HeapFixedCode boot) :=
    .control (a := 8) (by rfl)
  have h1 : rhpInstalledStep (.readArg (.done (r15HeapFixedArg j s)) r15HeapFixedCode boot) 8
      (.fuel (.boot boot [] (r15HeapFixedArg j s)) r15HeapFixedCode (r15HeapFixedArg j s)) :=
    .control (a := 8) (by rfl)
  have h2 : rhpInstalledStep
      (.fuel (.done (rhpUnaryOf (r15HeapFixedBudget j + 1))) r15HeapFixedCode (r15HeapFixedArg j s)) 8
      (.execute (rhpFixedReadbackStart j s)) := .control (a := 8) (by rfl)
  have h3 : rhpInstalledStep
      (.execute (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r))) 0
      (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := .control (a := 0) (by rfl)
  have hp := rhpInstalledExec_trans
    (rhpInstalledExec_code hC (rhpSourceWire (r15HeapFixedArg j s)) boot) (rhpInstalledExec_one h0)
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_argument hA r15HeapFixedCode boot)
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_one h1)
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_fuel hF r15HeapFixedCode (r15HeapFixedArg j s))
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_one h2)
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_execution hR)
  have hp := rhpInstalledExec_trans hp (rhpInstalledExec_one h3)
  have hp' : rhpInstalledExec (rhpFixedInstalledStart j s)
      (tc + ta + tf + tr + 4) (ac + aa + af + ar + 24)
      (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := by
    simpa only [rhpFixedInstalledStart, boot, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.add_zero] using hp
  have hs : tc + ta + tf + tr + 4 ≤ rhpFixedInstalledWorkBound j s := by
    dsimp only [rhpFixedInstalledWorkBound, r15HeapFixedInputSize]
    simp only [Nat.mul_add]
    omega
  have ha := Nat.le_trans (rhpInstalledExec_allocation hp') (Nat.mul_le_mul_left 16 hs)
  obtain ⟨es, hcount, hsteps, hsum, hfields, hflow⟩ := rhpInstalledExec_chronological hp'
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpFixedInstalledInitial j s)
  exact ⟨n, r, out, T, N, tc + ta + tf + tr + 4, ac + aa + af + ar + 24, es,
    hpipe, he, hm, hv, hc, hn, hwire, hlen, hp', rhpInstalledExec_runFor hp', hs, ha,
    hcount, hsum, hvalid, hpeak, Nat.add_le_add_left ha _, hdecoded, hord, hsize⟩

end Tree
end TreeCalculus
