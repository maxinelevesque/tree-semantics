/-
# Concrete code/input conversion followed by recursive evaluation

The encoded program root and unary fuel remain explicit fields while the
argument is converted. Each encoder or evaluator transition is embedded
individually. The same runtime passes through both conversion phases and the
recursive evaluator; the chronological trace spans their real boundaries.

The input is a supplied immutable constructor layout and unary fuel word.
Not proved here: constructing that external layout/fuel, a full recursive
transition polynomial, paid graph emission/readback, all failure outcomes,
host runtime, or the complete operational separating benchmark. `done`
returns a graph root, not a serialized wire buffer.
-/
import TreeCalculus.ReflHeapPushEncode
import TreeCalculus.ReflHeapPushFullSpace
import TreeCalculus.ReflHeap15Bounded

namespace TreeCalculus
namespace Tree

theorem rhpEncodePaid_raw (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncodePaid t S = some (a, T)) :
    ∃ P U, r15HeapStable S P ∧ r15HeapEncode t P = some (a, U) ∧ r15HeapStable U T := by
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
    exact ⟨P, U, r15HeapStable_charge _ _, he, r15HeapStable_charge _ _⟩

/-- The original paid conversion's ghost arena is erased only by proved
stable projections. Actual input visits, continuations and interning are
executed by the encoder machine, with its own derived allocation bound. -/
theorem rhpEncodePaid_machine (t : Tree) {S T : r15HeapMachine} {M : Memo} {a : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncodePaid t S = some (a, T)) :
    ∃ steps allocated,
      rhpEncodeExec ⟨rhpRuntimeOf S, .visit t, []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf a), []⟩ ∧
      steps ≤ rhpEncodeBudget T.store.length t + 1 ∧
      allocated ≤ 8 * (rhpEncodeBudget T.store.length t + 1) := by
  obtain ⟨P, U, hSP, hraw, hUT⟩ := rhpEncodePaid_raw t h
  have hP := r15HeapStable_model hSP hS
  have hQ : U.store.length ≤ T.store.length := by
    simpa only [hUT.1] using Nat.le_refl U.store.length
  have hs := rhpEncode_simulates t T.store.length hP hraw hQ []
  have hc : (rhpEncodeControl ⟨rhpRuntimeOf U, .returning (rhpUnaryOf a), []⟩).map
      (fun q => (q.1.val, q.2)) =
      some (0, ⟨rhpRuntimeOf U, .done (rhpUnaryOf a), []⟩) := rfl
  have hp := rhpEncodeRuns_trans hs (rhpEncodeRuns_control hc)
  have hp' : rhpEncodeRuns ⟨rhpRuntimeOf S, .visit t, []⟩
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf a), []⟩ (rhpEncodeBudget T.store.length t + 1) := by
    simpa only [rhpRuntimeOf_stable hSP, rhpRuntimeOf_stable hUT] using hp
  obtain ⟨steps, allocated, hpath, hb⟩ := hp'
  have ha := Nat.le_trans (rhpEncodeExec_allocation hpath) (Nat.mul_le_mul_left 8 hb)
  exact ⟨steps, allocated, hpath, hb, ha⟩

inductive rhpFrontCfg where
  | encodeCode : rhpEncodeCfg → Tree → rhpUnary → rhpFrontCfg
  | encodeArg : rhpEncodeCfg → rhpUnary → rhpUnary → rhpFrontCfg
  | evaluate : rhpRCfg → rhpFrontCfg
  | done : rhpRuntime → rhpUnary → rhpFrontCfg
  | failed : rhpRuntime → rhpFrontCfg

def rhpFrontControl : rhpFrontCfg → Option (Fin 9 × rhpFrontCfg)
  | .encodeCode ⟨D, .done a, []⟩ arg fuel =>
      some (8, .encodeArg ⟨D, .visit arg, []⟩ a fuel)
  | .encodeArg ⟨D, .done b, []⟩ a fuel =>
      some (8, .evaluate ⟨D, .start ⟨fuel, .app, a, b⟩, []⟩)
  | .evaluate ⟨D, .done r, []⟩ => some (0, .done D r)
  | .encodeCode ⟨D, .failed, _⟩ _ _ => some (0, .failed D)
  | .encodeArg ⟨D, .failed, _⟩ _ _ => some (0, .failed D)
  | .evaluate ⟨D, .failed, _⟩ => some (0, .failed D)
  | _ => none

inductive rhpFrontStep : rhpFrontCfg → Nat → rhpFrontCfg → Prop where
  | code {c d arg fuel a} : rhpEncodeStep c a d →
      rhpFrontStep (.encodeCode c arg fuel) a (.encodeCode d arg fuel)
  | argument {c d fn fuel a} : rhpEncodeStep c a d →
      rhpFrontStep (.encodeArg c fn fuel) a (.encodeArg d fn fuel)
  | evaluator {c d a} : rhpRStep c a d →
      rhpFrontStep (.evaluate c) a (.evaluate d)
  | control {c d} {a : Fin 9} : rhpFrontControl c = some (a, d) → rhpFrontStep c a.val d

inductive rhpFrontExec : rhpFrontCfg → Nat → Nat → rhpFrontCfg → Prop where
  | refl (c) : rhpFrontExec c 0 0 c
  | cons {c d e t a b} : rhpFrontStep c a d → rhpFrontExec d t b e →
      rhpFrontExec c (t + 1) (a + b) e

theorem rhpFrontExec_one {c d : rhpFrontCfg} {a : Nat} (h : rhpFrontStep c a d) :
    rhpFrontExec c 1 a d := by simpa using rhpFrontExec.cons h (rhpFrontExec.refl d)

theorem rhpFrontExec_trans {c d e : rhpFrontCfg} {s t a b : Nat}
    (h : rhpFrontExec c s a d) (g : rhpFrontExec d t b e) :
    rhpFrontExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpFrontExec.cons hs (ih g)

theorem rhpFrontExec_code {c d : rhpEncodeCfg} {t a : Nat}
    (h : rhpEncodeExec c t a d) (arg : Tree) (fuel : rhpUnary) :
    rhpFrontExec (.encodeCode c arg fuel) t a (.encodeCode d arg fuel) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.code hs) ih

theorem rhpFrontExec_arg {c d : rhpEncodeCfg} {t a : Nat}
    (h : rhpEncodeExec c t a d) (fn fuel : rhpUnary) :
    rhpFrontExec (.encodeArg c fn fuel) t a (.encodeArg d fn fuel) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.argument hs) ih

theorem rhpFrontExec_eval {c d : rhpRCfg} {t a : Nat} (h : rhpRExec c t a d) :
    rhpFrontExec (.evaluate c) t a (.evaluate d) := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.evaluator hs) ih

def rhpEncodeNext (c : rhpEncodeCfg) : Option (Nat × rhpEncodeCfg) :=
  match rhpEncodeControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | ⟨D, .primitive q, k⟩ => (rhpNext q).map (fun p => (p.1.val, ⟨D, .primitive p.2, k⟩))
    | _ => none

theorem rhpEncodeControl_micro_none {D : rhpRuntime} {q q' : rhpCfg}
    {k : rhpEncodeStack} {a : Nat} (h : rhpStep q a q') :
    rhpEncodeControl ⟨D, .primitive q, k⟩ = none := by
  cases q <;> try rfl
  case ret value stack =>
    cases stack with
    | nil => simp [rhpStep, rhpNext] at h
    | cons frame stack =>
      cases value with
      | test b => rfl
      | unary a => rfl
      | cell c => rfl
      | read c => rfl
      | address a => rfl
      | intern result => cases result <;> rfl

theorem rhpEncodeStep_next {c d : rhpEncodeCfg} {a : Nat} (h : rhpEncodeStep c a d) :
    rhpEncodeNext c = some (a, d) := by
  cases h with
  | micro h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpEncodeNext, rhpEncodeControl_micro_none h, hn, Option.map_some]
  | control h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpEncodeNext, hn]

theorem rhpFrontControl_code_none {c d : rhpEncodeCfg} {a : Nat}
    (h : rhpEncodeStep c a d) (arg : Tree) (fuel : rhpUnary) :
    rhpFrontControl (.encodeCode c arg fuel) = none := by
  cases h with
  | micro h => rfl
  | control h =>
    cases c with
    | mk D code k => cases code <;> first | rfl | simp [rhpEncodeControl] at h

theorem rhpFrontControl_arg_none {c d : rhpEncodeCfg} {a : Nat}
    (h : rhpEncodeStep c a d) (fn fuel : rhpUnary) :
    rhpFrontControl (.encodeArg c fn fuel) = none := by
  cases h with
  | micro h => rfl
  | control h =>
    cases c with
    | mk D code k => cases code <;> first | rfl | simp [rhpEncodeControl] at h

theorem rhpFrontControl_eval_none {c d : rhpRCfg} {a : Nat} (h : rhpRStep c a d) :
    rhpFrontControl (.evaluate c) = none := by
  cases h with
  | terminal h => rfl
  | micro h => rfl
  | control h =>
    cases c with
    | mk D code k => cases code <;> first | rfl | simp [rhpRControl] at h

def rhpFrontNext (c : rhpFrontCfg) : Option (Nat × rhpFrontCfg) :=
  match rhpFrontControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | .encodeCode q arg fuel => (rhpEncodeNext q).map (fun p => (p.1, .encodeCode p.2 arg fuel))
    | .encodeArg q fn fuel => (rhpEncodeNext q).map (fun p => (p.1, .encodeArg p.2 fn fuel))
    | .evaluate q => (rhpRNext q).map (fun p => (p.1, .evaluate p.2))
    | _ => none

theorem rhpFrontStep_next {c d : rhpFrontCfg} {a : Nat} (h : rhpFrontStep c a d) :
    rhpFrontNext c = some (a, d) := by
  cases h with
  | code h =>
    simp only [rhpFrontNext, rhpFrontControl_code_none h, rhpEncodeStep_next h, Option.map_some]
  | argument h =>
    simp only [rhpFrontNext, rhpFrontControl_arg_none h, rhpEncodeStep_next h, Option.map_some]
  | evaluator h =>
    simp only [rhpFrontNext, rhpFrontControl_eval_none h, rhpRStep_next h, Option.map_some]
  | control h => simp only [rhpFrontNext, h]

def rhpFrontRunFor : Nat → rhpFrontCfg → Nat × rhpFrontCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpFrontNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpFrontRunFor n d
        (allocated + next.1, next.2)

theorem rhpFrontExec_runFor {c d : rhpFrontCfg} {steps allocated : Nat}
    (h : rhpFrontExec c steps allocated d) : rhpFrontRunFor steps c = (allocated, d) := by
  induction h with
  | refl c => rfl
  | cons hs ht ih => simp only [rhpFrontRunFor, rhpFrontStep_next hs, ih]

theorem rhpFrontStep_allocation {c d : rhpFrontCfg} {a : Nat} (h : rhpFrontStep c a d) :
    a ≤ 16 := by
  cases h with
  | code h => have := rhpEncodeStep_allocation h; omega
  | argument h => have := rhpEncodeStep_allocation h; omega
  | evaluator h => exact rhpRStep_allocation h
  | @control c d label h => have := label.isLt; omega

theorem rhpFrontExec_allocation {c d : rhpFrontCfg} {t a : Nat} (h : rhpFrontExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih =>
    have ha := rhpFrontStep_allocation hs
    simp only [Nat.mul_add, Nat.mul_one]
    omega

def rhpFrontInitial (S : r15HeapMachine) (code arg : Tree) (fuel : Nat) : Nat :=
  rhpRuntimeFootprint (rhpRuntimeOf S) + 3 * code.size + 3 * arg.size + 2 * fuel + 128

theorem rhpFrontExec_chronological {c d : rhpFrontCfg} {steps allocated : Nat}
    (h : rhpFrontExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl c => exact ⟨[], rfl, rfl, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, ha, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, ha]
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

/-- Same actual encoding/evaluation phases, with the program root held
through argument conversion. Individual phase steps are never made atomic. -/
theorem rhpFront_simulates {code arg : Tree} {fuel a b r : Nat}
    {S S1 S2 T : r15HeapMachine} {M : Memo} (hS : r15HeapModel S M)
    (hcode : r15HeapEncodePaid code S = some (a, S1))
    (harg : r15HeapEncodePaid arg S1 = some (b, S2))
    (heval : r15HeapEval fuel .app a b S2 = some (r, T)) :
    ∃ tcode acode targ aarg teval aeval,
      rhpEncodeExec ⟨rhpRuntimeOf S, .visit code, []⟩ tcode acode
        ⟨rhpRuntimeOf S1, .done (rhpUnaryOf a), []⟩ ∧
      rhpEncodeExec ⟨rhpRuntimeOf S1, .visit arg, []⟩ targ aarg
        ⟨rhpRuntimeOf S2, .done (rhpUnaryOf b), []⟩ ∧
      rhpRExec ⟨rhpRuntimeOf S2, .start (rhpCallOf fuel .app a b), []⟩ teval aeval
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      tcode ≤ rhpEncodeBudget S1.store.length code + 1 ∧
      targ ≤ rhpEncodeBudget S2.store.length arg + 1 ∧
      rhpFrontExec (.encodeCode ⟨rhpRuntimeOf S, .visit code, []⟩ arg (rhpUnaryOf fuel))
        (tcode + targ + teval + 3) (acode + aarg + aeval + 16)
        (.done (rhpRuntimeOf T) (rhpUnaryOf r)) := by
  obtain ⟨tcode, acode, hC, hCB, hCA⟩ := rhpEncodePaid_machine code hS hcode
  have hS1 := (r15HeapEncodePaid_actual code hS hcode).1
  obtain ⟨targ, aarg, hA, hAB, hAA⟩ := rhpEncodePaid_machine arg hS1 harg
  obtain ⟨teval, aeval, hE, hRun⟩ := rhpFull_success_done heval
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
  exact ⟨tcode, acode, targ, aarg, teval, aeval, hC, hA, hE, hCB, hAB,
    by simpa only [hzero, height, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero] using hp⟩

end Tree
end TreeCalculus
