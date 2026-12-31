/-
# One elementary path through conversion, full evaluation, emission and readback

The delivered buffer and original runtime remain explicit held fields while
the paid reader reconstructs every raw descriptor/root. Every transition of
all preceding machines is embedded individually. The single chronological
allocation trace crosses the actual phase boundaries and includes both
wire buffers, parser unary words, descriptor records and reverse-list links.

Not proved here: constructing the supplied constructor-tree/unary-fuel layout,
full raw evaluator failure classification or host runtime. The polynomial
same-program result below is conditional on that explicit initial layout.
This is unchecked post-c1 work; the queued c1 closure is unchanged.
-/
import TreeCalculus.ReflHeapPushDeliver
import TreeCalculus.ReflHeapPushParse

namespace TreeCalculus
namespace Tree

inductive rhpReadbackCfg where
  | compute : rhpDeliverCfg → rhpReadbackCfg
  | parse : rhpRuntime → List r15HeapWire → rhpParseCfg → rhpReadbackCfg
  | done : rhpRuntime → List r15HeapWire → rhpStore → rhpUnary → rhpUnary → rhpReadbackCfg
  | failed : rhpRuntime → List r15HeapWire → rhpReadbackCfg

def rhpReadbackControl : rhpReadbackCfg → Option (Fin 9 × rhpReadbackCfg)
  | .compute (.done D out) => some (8, .parse D out (.start out))
  | .compute (.failed D) => some (0, .failed D [])
  | .parse D out (.done H capacity r) => some (0, .done D out H capacity r)
  | .parse D out .failed => some (0, .failed D out)
  | _ => none

inductive rhpReadbackStep : rhpReadbackCfg → Nat → rhpReadbackCfg → Prop where
  | computation {c d a} : rhpDeliverStep c a d → rhpReadbackStep (.compute c) a (.compute d)
  | parser {D out c d a} : rhpParseStep c a d →
      rhpReadbackStep (.parse D out c) a (.parse D out d)
  | control {c d} {a : Fin 9} : rhpReadbackControl c = some (a, d) → rhpReadbackStep c a.val d

inductive rhpReadbackExec : rhpReadbackCfg → Nat → Nat → rhpReadbackCfg → Prop where
  | refl (c) : rhpReadbackExec c 0 0 c
  | cons {c d e t a b} : rhpReadbackStep c a d → rhpReadbackExec d t b e →
      rhpReadbackExec c (t + 1) (a + b) e

theorem rhpReadbackExec_one {c d : rhpReadbackCfg} {a : Nat} (h : rhpReadbackStep c a d) :
    rhpReadbackExec c 1 a d := by simpa using rhpReadbackExec.cons h (rhpReadbackExec.refl d)

theorem rhpReadbackExec_trans {c d e : rhpReadbackCfg} {s t a b : Nat}
    (h : rhpReadbackExec c s a d) (g : rhpReadbackExec d t b e) :
    rhpReadbackExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpReadbackExec.cons hs (ih g)

theorem rhpReadbackExec_computation {c d : rhpDeliverCfg} {t a : Nat} (h : rhpDeliverExec c t a d) :
    rhpReadbackExec (.compute c) t a (.compute d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.computation hs) ih

theorem rhpReadbackExec_parser {c d : rhpParseCfg} {t a : Nat} (h : rhpParseExec c t a d)
    (D : rhpRuntime) (out : List r15HeapWire) : rhpReadbackExec (.parse D out c) t a (.parse D out d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.parser hs) ih

theorem rhpReadbackStep_allocation {c d : rhpReadbackCfg} {a : Nat} (h : rhpReadbackStep c a d) :
    a ≤ 16 := by
  cases h with
  | computation h => exact rhpDeliverStep_allocation h
  | parser h => have hb := rhpParseStep_allocation h; omega
  | @control c d label h => have hb := label.isLt; omega

theorem rhpReadbackExec_allocation {c d : rhpReadbackCfg} {t a : Nat} (h : rhpReadbackExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpReadbackStep_allocation hs; omega

def rhpReadbackNext (c : rhpReadbackCfg) : Option (Nat × rhpReadbackCfg) :=
  match rhpReadbackControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | .compute q => (rhpDeliverNext q).map (fun p => (p.1, .compute p.2))
    | .parse D out q => (rhpParseNext q).map (fun p => (p.1.val, .parse D out p.2))
    | _ => none

theorem rhpReadbackControl_computation_none {c d : rhpDeliverCfg} {a : Nat}
    (h : rhpDeliverStep c a d) : rhpReadbackControl (.compute c) = none := by
  cases h with
  | front h => rfl
  | emitter h => rfl
  | control h => cases c <;> first | rfl | simp [rhpDeliverControl] at h

theorem rhpReadbackControl_parser_none {c d : rhpParseCfg} {D : rhpRuntime}
    {out : List r15HeapWire} {a : Nat} (h : rhpParseStep c a d) :
    rhpReadbackControl (.parse D out c) = none := by
  cases c <;> first | rfl | simp [rhpParseStep, rhpParseNext] at h

theorem rhpReadbackStep_next {c d : rhpReadbackCfg} {a : Nat} (h : rhpReadbackStep c a d) :
    rhpReadbackNext c = some (a, d) := by
  cases h with
  | computation h =>
    simp only [rhpReadbackNext, rhpReadbackControl_computation_none h,
      rhpDeliverStep_next h, Option.map_some]
  | parser h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpReadbackNext, rhpReadbackControl_parser_none h, hn, Option.map_some]
  | control h => simp only [rhpReadbackNext, h]

def rhpReadbackRunFor : Nat → rhpReadbackCfg → Nat × rhpReadbackCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpReadbackNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpReadbackRunFor n d
        (allocated + next.1, next.2)

theorem rhpReadbackExec_runFor {c d : rhpReadbackCfg} {steps allocated : Nat}
    (h : rhpReadbackExec c steps allocated d) : rhpReadbackRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => simp only [rhpReadbackRunFor, rhpReadbackStep_next hs, ih]

theorem rhpReadbackExec_chronological {c d : rhpReadbackCfg} {steps allocated : Nat}
    (h : rhpReadbackExec c steps allocated d) :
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


def rhpStoreVal (H : rhpStore) : r15HeapStore := H.map rhpCellVal

@[simp] theorem rhpStoreVal_of (H : r15HeapStore) : rhpStoreVal (rhpStoreOf H) = H := by
  induction H with
  | nil => rfl
  | cons c H ih =>
    simp only [rhpStoreVal, rhpStoreOf, List.map_cons, rhpCellVal_of] at ih ⊢
    rw [ih]

def rhpFixedReadbackStart (j : Nat) (s : Tree) : rhpReadbackCfg := .compute (rhpFixedDeliverStart j s)

def rhpFixedReadbackInitial (j : Nat) (s : Tree) : Nat := rhpFixedDeliverInitial j s + 64

def rhpFixedReadbackWorkBound (j : Nat) (s : Tree) : Nat :=
  rhpFixedDeliverWorkBound j s + 15 * (r15HeapFixedCapacity j s + 1) ^ 2 + 10

/-- The SAME fixed program's successful conversion/evaluation/delivery/readback
path has a polynomial transition total and derived chronological resources.
The paid reader actually reconstructs every descriptor/root, while the exact
original runtime and complete emitted wire remain held. No expanded result
is produced by this polynomial pipeline. -/
theorem rhpFixed_readback_quantitative (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated es,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpReadbackExec (rhpFixedReadbackStart j s) steps allocated
        (.done (rhpRuntimeOf T) out (rhpStoreOf T.store) (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      rhpReadbackRunFor steps (rhpFixedReadbackStart j s) =
        (allocated, .done (rhpRuntimeOf T) out (rhpStoreOf T.store)
          (rhpUnaryOf T.store.length) (rhpUnaryOf r)) ∧
      steps ≤ rhpFixedReadbackWorkBound j s ∧ allocated ≤ 16 * rhpFixedReadbackWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFixedReadbackInitial j s) es ∧
      r15HeapTrace_peak (rhpFixedReadbackInitial j s) es = rhpFixedReadbackInitial j s + allocated ∧
      rhpFixedReadbackInitial j s + allocated ≤
        rhpFixedReadbackInitial j s + 16 * rhpFixedReadbackWorkBound j s ∧
      r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
        some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, td, ad, ed, hpipe, he, hm, hv, hc, hn, hQ, hwire, hlen,
    hdelivery, hdeliveryRun, hdeliverySteps, hdeliveryAlloc, hdeliveryLen, hdeliverySum,
    hdeliveryValid, hdeliveryPeak, hdeliveryPeakBound, hparse, hwireValue, hord, hsize⟩ :=
    rhpFixed_delivered_quantitative j s
  obtain ⟨tp, ap, hreader, hreaderBound⟩ := rhpParse_graph_runs T.store r
  have h0 : rhpReadbackStep (.compute (.done (rhpRuntimeOf T) out)) 8
      (.parse (rhpRuntimeOf T) out (.start out)) := .control (a := 8) (by rfl)
  have h1 : rhpReadbackStep
      (.parse (rhpRuntimeOf T) out (.done (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r))) 0
      (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := .control (a := 0) (by rfl)
  have hreader' : rhpParseExec (.start out) tp ap
      (.done (rhpStoreOf T.store) (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := by
    simpa only [hwire] using hreader
  have hp := rhpReadbackExec_trans
    (rhpReadbackExec_trans (rhpReadbackExec_trans (rhpReadbackExec_computation hdelivery)
      (rhpReadbackExec_one h0)) (rhpReadbackExec_parser hreader' (rhpRuntimeOf T) out))
      (rhpReadbackExec_one h1)
  have hp' : rhpReadbackExec (rhpFixedReadbackStart j s) (td + tp + 2) (ad + ap + 8)
      (.done (rhpRuntimeOf T) out (rhpStoreOf T.store)
        (rhpUnaryOf T.store.length) (rhpUnaryOf r)) := by
    simpa only [rhpFixedReadbackStart, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_zero] using hp
  have hParser : tp ≤ 15 * (r15HeapFixedCapacity j s + 1) ^ 2 + 8 := by
    simp only [rhpParseBudget, ← hwire] at hreaderBound
    omega
  have hs : td + tp + 2 ≤ rhpFixedReadbackWorkBound j s := by
    dsimp only [rhpFixedReadbackWorkBound]
    omega
  have ha := Nat.le_trans (rhpReadbackExec_allocation hp') (Nat.mul_le_mul_left 16 hs)
  obtain ⟨es, hcount, hsteps, hsum, hfields, hflow⟩ := rhpReadbackExec_chronological hp'
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpFixedReadbackInitial j s)
  have hdecoded : r15HeapExpand (rhpStoreVal (rhpStoreOf T.store)) (rhpUnaryOf r).length =
      some (rps14Doubled s (j + 1)) := by simpa only [rhpStoreVal_of, rhpUnaryOf_length] using hv
  exact ⟨n, r, out, T, N, td + tp + 2, ad + ap + 8, es,
    hpipe, he, hm, hv, hc, hn, hwire, hlen, hp', rhpReadbackExec_runFor hp', hs, ha,
    hcount, hsum, hvalid, hpeak, Nat.add_le_add_left ha _, hdecoded, hord, hsize⟩

end Tree
end TreeCalculus
