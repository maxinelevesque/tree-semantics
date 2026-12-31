/-
# Actual code/input conversion, recursive evaluation and paid graph delivery

This controller embeds each front-machine and emitter transition individually.
It retains the exact final addressed heap/memo/counter across wire production.
The resulting single chronological path includes temporary buffers and both
encoder/evaluator continuations, rather than adding unrelated phase peaks.

Not proved here: constructing the supplied source/unary-fuel layout, paid
reader execution, all raw evaluator failures or host runtime. The same-fixed-
program theorem below is conditional on that explicit initial layout. This
separate post-c1 source is unchecked; the frozen c1 closure is unchanged.
-/
import TreeCalculus.ReflHeapPushFixedQuant
import TreeCalculus.ReflHeapPushEmit

namespace TreeCalculus
namespace Tree

inductive rhpDeliverCfg where
  | compute : rhpFrontCfg → rhpDeliverCfg
  | emit : rhpEmitCfg → rhpDeliverCfg
  | done : rhpRuntime → List r15HeapWire → rhpDeliverCfg
  | failed : rhpRuntime → rhpDeliverCfg

def rhpDeliverControl : rhpDeliverCfg → Option (Fin 9 × rhpDeliverCfg)
  | .compute (.done D r) => some (8, .emit ⟨D, .start r⟩)
  | .compute (.failed D) => some (0, .failed D)
  | .emit ⟨D, .done out⟩ => some (0, .done D out)
  | .emit ⟨D, .failed⟩ => some (0, .failed D)
  | _ => none

inductive rhpDeliverStep : rhpDeliverCfg → Nat → rhpDeliverCfg → Prop where
  | front {c d a} : rhpFrontStep c a d → rhpDeliverStep (.compute c) a (.compute d)
  | emitter {c d a} : rhpEmitStep c a d → rhpDeliverStep (.emit c) a (.emit d)
  | control {c d} {a : Fin 9} : rhpDeliverControl c = some (a, d) → rhpDeliverStep c a.val d

inductive rhpDeliverExec : rhpDeliverCfg → Nat → Nat → rhpDeliverCfg → Prop where
  | refl (c) : rhpDeliverExec c 0 0 c
  | cons {c d e t a b} : rhpDeliverStep c a d → rhpDeliverExec d t b e →
      rhpDeliverExec c (t + 1) (a + b) e

theorem rhpDeliverExec_one {c d : rhpDeliverCfg} {a : Nat} (h : rhpDeliverStep c a d) :
    rhpDeliverExec c 1 a d := by simpa using rhpDeliverExec.cons h (rhpDeliverExec.refl d)

theorem rhpDeliverExec_trans {c d e : rhpDeliverCfg} {s t a b : Nat}
    (h : rhpDeliverExec c s a d) (g : rhpDeliverExec d t b e) :
    rhpDeliverExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpDeliverExec.cons hs (ih g)

theorem rhpDeliverExec_front {c d : rhpFrontCfg} {t a : Nat} (h : rhpFrontExec c t a d) :
    rhpDeliverExec (.compute c) t a (.compute d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.front hs) ih

theorem rhpDeliverExec_emitter {c d : rhpEmitCfg} {t a : Nat} (h : rhpEmitExec c t a d) :
    rhpDeliverExec (.emit c) t a (.emit d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.emitter hs) ih

theorem rhpDeliverStep_allocation {c d : rhpDeliverCfg} {a : Nat} (h : rhpDeliverStep c a d) :
    a ≤ 16 := by
  cases h with
  | front h => exact rhpFrontStep_allocation h
  | emitter h => exact rhpEmitStep_allocation h
  | @control c d label h => have hb := label.isLt; omega

theorem rhpDeliverExec_allocation {c d : rhpDeliverCfg} {t a : Nat} (h : rhpDeliverExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpDeliverStep_allocation hs; omega

def rhpDeliverNext (c : rhpDeliverCfg) : Option (Nat × rhpDeliverCfg) :=
  match rhpDeliverControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | .compute q => (rhpFrontNext q).map (fun p => (p.1, .compute p.2))
    | .emit q => (rhpEmitNext q).map (fun p => (p.1, .emit p.2))
    | _ => none

theorem rhpDeliverControl_front_none {c d : rhpFrontCfg} {a : Nat} (h : rhpFrontStep c a d) :
    rhpDeliverControl (.compute c) = none := by
  cases h with
  | code h => rfl
  | argument h => rfl
  | evaluator h => rfl
  | control h => cases c <;> first | rfl | simp [rhpFrontControl] at h

theorem rhpDeliverControl_emit_none {c d : rhpEmitCfg} {a : Nat} (h : rhpEmitStep c a d) :
    rhpDeliverControl (.emit c) = none := by
  cases h with
  | micro h => rfl
  | control h =>
    rcases c with ⟨D, code⟩
    cases code <;> first | rfl | simp [rhpEmitControl] at h

theorem rhpDeliverStep_next {c d : rhpDeliverCfg} {a : Nat} (h : rhpDeliverStep c a d) :
    rhpDeliverNext c = some (a, d) := by
  cases h with
  | front h =>
    simp only [rhpDeliverNext, rhpDeliverControl_front_none h, rhpFrontStep_next h, Option.map_some]
  | emitter h =>
    simp only [rhpDeliverNext, rhpDeliverControl_emit_none h, rhpEmitStep_next h, Option.map_some]
  | control h => simp only [rhpDeliverNext, h]

def rhpDeliverRunFor : Nat → rhpDeliverCfg → Nat × rhpDeliverCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpDeliverNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpDeliverRunFor n d
        (allocated + next.1, next.2)

theorem rhpDeliverExec_runFor {c d : rhpDeliverCfg} {steps allocated : Nat}
    (h : rhpDeliverExec c steps allocated d) : rhpDeliverRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih => simp only [rhpDeliverRunFor, rhpDeliverStep_next hs, ih]

theorem rhpDeliverExec_chronological {c d : rhpDeliverCfg} {steps allocated : Nat}
    (h : rhpDeliverExec c steps allocated d) :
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


def rhpFixedDeliverStart (j : Nat) (s : Tree) : rhpDeliverCfg := .compute (rhpFixedStart j s)

def rhpFixedDeliverInitial (j : Nat) (s : Tree) : Nat := rhpFixedInitial j s + 64

def rhpFixedDeliverWorkBound (j : Nat) (s : Tree) : Nat :=
  rhpFixedRootWorkBound j s + 20 * (r15HeapFixedCapacity j s + 1) ^ 2 + 10

/-- SAME fixed code/input, actual conversion and ALL recursive constructors,
paid exact wire emission, executable runner, and one chronological polynomial
resource path, beside the SAME-program ordinary exponential witness. The
initial source/unary-fuel layout is explicit and supplied, not built for free. -/
theorem rhpFixed_delivered_quantitative (j : Nat) (s : Tree) :
    ∃ n r out T N steps allocated es,
      r15HeapFixedPipeline (r15HeapFixedBudget j + 1) j s = some ((r, out), T) ∧
      EvalMS .app [] r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) n N ∧
      r15HeapModel T N ∧ r15HeapExpand T.store r = some (rps14Doubled s (j + 1)) ∧
      T.dispatches = n ∧ n ≤ r15HeapFixedBudget j ∧
      T.store.length ≤ r15HeapFixedCapacity j s ∧
      out = r15HeapWireGraph T.store r ∧ out.length ≤ 5 * (r15HeapFixedCapacity j s + 1) ^ 2 ∧
      rhpDeliverExec (rhpFixedDeliverStart j s) steps allocated (.done (rhpRuntimeOf T) out) ∧
      rhpDeliverRunFor steps (rhpFixedDeliverStart j s) = (allocated, .done (rhpRuntimeOf T) out) ∧
      steps ≤ rhpFixedDeliverWorkBound j s ∧ allocated ≤ 16 * rhpFixedDeliverWorkBound j s ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpFixedDeliverInitial j s) es ∧
      r15HeapTrace_peak (rhpFixedDeliverInitial j s) es = rhpFixedDeliverInitial j s + allocated ∧
      rhpFixedDeliverInitial j s + allocated ≤
        rhpFixedDeliverInitial j s + 16 * rhpFixedDeliverWorkBound j s ∧
      r15HeapReadWireGraph out = some (T.store, r) ∧
      r15HeapWireValue out = some (rps14Doubled s (j + 1)) ∧
      (∃ m, EvalDisp r15HeapFixedCode (r15HeapFixedArg j s)
        (rps14Doubled s (j + 1)) m ∧ 2 ^ j ≤ m) ∧
      (rps14Doubled s (j + 1)).size + 1 = 2 ^ (j + 1) * (s.size + 1) := by
  obtain ⟨n, r, out, T, N, tr, ar, er, hpipe, he, hm, hv, hc, hn, hQ, hL, hwire, hlen,
    hroot, hrootRun, hrootSteps, hrootAlloc, hrootLen, hrootSum, hrootValid,
    hrootPeak, hrootPeakBound, hord, hsize⟩ := rhpFixed_root_quantitative j s
  obtain ⟨te, ae, hemit, hemitBound⟩ := rhpEmit_graph_runs T r (r15HeapExpand_address hv)
  have h0 : rhpDeliverStep (.compute (.done (rhpRuntimeOf T) (rhpUnaryOf r))) 8
      (.emit ⟨rhpRuntimeOf T, .start (rhpUnaryOf r)⟩) := .control (a := 8) (by rfl)
  have h1 : rhpDeliverStep (.emit ⟨rhpRuntimeOf T, .done out⟩) 0
      (.done (rhpRuntimeOf T) out) := .control (a := 0) (by rfl)
  have hemit' : rhpEmitExec ⟨rhpRuntimeOf T, .start (rhpUnaryOf r)⟩ te ae
      ⟨rhpRuntimeOf T, .done out⟩ := by simpa only [hwire] using hemit
  have hp := rhpDeliverExec_trans
    (rhpDeliverExec_trans (rhpDeliverExec_trans (rhpDeliverExec_front hroot)
      (rhpDeliverExec_one h0)) (rhpDeliverExec_emitter hemit')) (rhpDeliverExec_one h1)
  have hp' : rhpDeliverExec (rhpFixedDeliverStart j s) (tr + te + 2) (ar + ae + 8)
      (.done (rhpRuntimeOf T) out) := by
    simpa only [rhpFixedDeliverStart, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_zero] using hp
  have hEmit : te ≤ 20 * (r15HeapFixedCapacity j s + 1) ^ 2 + 8 := by
    simp only [rhpEmitBudget, ← hwire] at hemitBound
    omega
  have hs : tr + te + 2 ≤ rhpFixedDeliverWorkBound j s := by
    dsimp only [rhpFixedDeliverWorkBound]
    omega
  have ha := Nat.le_trans (rhpDeliverExec_allocation hp') (Nat.mul_le_mul_left 16 hs)
  obtain ⟨es, hcount, hsteps, hsum, hfields, hflow⟩ := rhpDeliverExec_chronological hp'
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpFixedDeliverInitial j s)
  have hparse : r15HeapReadWireGraph out = some (T.store, r) := by
    rw [hwire, r15HeapWireGraph_roundtrip]
  exact ⟨n, r, out, T, N, tr + te + 2, ar + ae + 8, es,
    hpipe, he, hm, hv, hc, hn, hQ, hwire, hlen, hp', rhpDeliverExec_runFor hp', hs, ha,
    hcount, hsum, hvalid, hpeak, Nat.add_le_add_left ha _, hparse,
    r15HeapDelivered_value hwire hv, hord, hsize⟩

end Tree
end TreeCalculus
