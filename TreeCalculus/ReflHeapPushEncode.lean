/-
# Paid source-tree conversion with concrete continuation storage

The supplied source is an immutable constructor tree, with at most three
words per node. Conversion visits every node, holds a fork's left root across
conversion of its right child, and uses elementary interning transitions.
The source stays resident throughout; a small graph result does not remove
the source-input cost. No old encoder operation is one machine transition.

Not proved here: parsing an external byte stream into the supplied source,
the full recursive evaluator simulation, paid wire I/O, or the fixed-program
separation. The machine model remains persistent pointer words, not host Lean
runtime. Ghost traces are mathematical observations, not retained logs.
-/
import TreeCalculus.ReflHeapPushSpace
import TreeCalculus.ReflHeap15Envelope

namespace TreeCalculus
namespace Tree

inductive rhpEncodeFrame where
  | stem
  | left : Tree → rhpEncodeFrame
  | right : rhpUnary → rhpEncodeFrame

abbrev rhpEncodeStack := List rhpEncodeFrame

inductive rhpEncodeCode where
  | visit : Tree → rhpEncodeCode
  | primitive : rhpCfg → rhpEncodeCode
  | returning : rhpUnary → rhpEncodeCode
  | done : rhpUnary → rhpEncodeCode
  | failed

structure rhpEncodeCfg where
  data : rhpRuntime
  code : rhpEncodeCode
  stack : rhpEncodeStack

def rhpEncodeControl : rhpEncodeCfg → Option (Fin 9 × rhpEncodeCfg)
  | ⟨D, .visit .leaf, k⟩ => some (0, ⟨D, .primitive (.intern D.store D.capacity .leaf []), k⟩)
  | ⟨D, .visit (.stem t), k⟩ => some (8, ⟨D, .visit t, .stem :: k⟩)
  | ⟨D, .visit (.fork t u), k⟩ => some (8, ⟨D, .visit t, .left u :: k⟩)
  | ⟨D, .returning a, .stem :: k⟩ =>
      some (2, ⟨D, .primitive (.intern D.store D.capacity (.stem a) []), k⟩)
  | ⟨D, .returning a, .left u :: k⟩ => some (8, ⟨D, .visit u, .right a :: k⟩)
  | ⟨D, .returning b, .right a :: k⟩ =>
      some (3, ⟨D, .primitive (.intern D.store D.capacity (.fork a b) []), k⟩)
  | ⟨D, .primitive (.ret (.intern q) []), k⟩ =>
      match q with
      | none => some (0, ⟨D, .failed, k⟩)
      | some q => some (0,
          ⟨{ D with store := q.store, capacity := q.capacity }, .returning q.root, k⟩)
  | ⟨D, .returning a, []⟩ => some (0, ⟨D, .done a, []⟩)
  | _ => none

inductive rhpEncodeStep : rhpEncodeCfg → Nat → rhpEncodeCfg → Prop where
  | micro {D q q' k a} : rhpStep q a q' →
      rhpEncodeStep ⟨D, .primitive q, k⟩ a ⟨D, .primitive q', k⟩
  | control {c d a} : (rhpEncodeControl c).map (fun q => (q.1.val, q.2)) = some (a, d) →
      rhpEncodeStep c a d

inductive rhpEncodeExec : rhpEncodeCfg → Nat → Nat → rhpEncodeCfg → Prop where
  | refl (c) : rhpEncodeExec c 0 0 c
  | cons {c d e t a b} : rhpEncodeStep c a d → rhpEncodeExec d t b e →
      rhpEncodeExec c (t + 1) (a + b) e

theorem rhpEncodeExec_one {c d : rhpEncodeCfg} {a : Nat} (h : rhpEncodeStep c a d) :
    rhpEncodeExec c 1 a d := by simpa using rhpEncodeExec.cons h (rhpEncodeExec.refl d)

theorem rhpEncodeExec_trans {c d e : rhpEncodeCfg} {t u a b : Nat}
    (h : rhpEncodeExec c t a d) (g : rhpEncodeExec d u b e) :
    rhpEncodeExec c (t + u) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      rhpEncodeExec.cons hs (ih g)

def rhpEncodeRuns (c d : rhpEncodeCfg) (budget : Nat) : Prop :=
  ∃ t a, rhpEncodeExec c t a d ∧ t ≤ budget

theorem rhpEncodeRuns_control {c d : rhpEncodeCfg} {a : Nat}
    (h : (rhpEncodeControl c).map (fun q => (q.1.val, q.2)) = some (a, d)) : rhpEncodeRuns c d 1 :=
  ⟨1, a, rhpEncodeExec_one (.control h), Nat.le_refl _⟩

theorem rhpEncodeRuns_trans {c d e : rhpEncodeCfg} {s t : Nat}
    (h : rhpEncodeRuns c d s) (g : rhpEncodeRuns d e t) : rhpEncodeRuns c e (s + t) := by
  obtain ⟨u, a, hu, hs⟩ := h
  obtain ⟨v, b, hv, ht⟩ := g
  exact ⟨u + v, a + b, rhpEncodeExec_trans hu hv, Nat.add_le_add hs ht⟩

theorem rhpEncodeRuns_mono {c d : rhpEncodeCfg} {s t : Nat}
    (h : rhpEncodeRuns c d s) (hst : s ≤ t) : rhpEncodeRuns c d t := by
  obtain ⟨u, a, hu, hs⟩ := h
  exact ⟨u, a, hu, Nat.le_trans hs hst⟩

theorem rhpEncodeStep_allocation {c d : rhpEncodeCfg} {a : Nat} (h : rhpEncodeStep c a d) : a ≤ 8 := by
  cases h with
  | micro h => exact rhpStep_allocation h
  | control h =>
    obtain ⟨q, _, he⟩ := Option.map_eq_some_iff.1 h
    have ha : q.1.val = a := congrArg Prod.fst he
    have hb := q.1.isLt
    omega

theorem rhpEncodeExec_allocation {c d : rhpEncodeCfg} {t a : Nat} (h : rhpEncodeExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih =>
    have hb := rhpEncodeStep_allocation hs
    simp only [Nat.mul_add, Nat.mul_one]
    omega

theorem rhpEncodeExec_chronological {c d : rhpEncodeCfg} {steps allocated : Nat}
    (h : rhpEncodeExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl c => exact ⟨[], rfl, rfl, rfl, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, hsteps, halloc, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, hsteps]; omega
    · simp only [r15HeapTrace_sum, rhpBumpEvent, halloc]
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

theorem rhpEncodeExec_primitive {q q' : rhpCfg} {t a : Nat}
    (h : rhpExec q t a q') (D : rhpRuntime) (k : rhpEncodeStack) :
    rhpEncodeExec ⟨D, .primitive q, k⟩ t a ⟨D, .primitive q', k⟩ := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.micro hs) ih

theorem rhpEncodeRuns_primitive {q q' : rhpCfg} {t : Nat}
    (h : rhpRuns q q' t) (D : rhpRuntime) (k : rhpEncodeStack) :
    rhpEncodeRuns ⟨D, .primitive q, k⟩ ⟨D, .primitive q', k⟩ t := by
  obtain ⟨n, a, he, hn⟩ := h
  exact ⟨n, a, rhpEncodeExec_primitive he D k, hn⟩

theorem rhpInternM_raw {S T : r15HeapMachine} {c : r15HeapCell} {r : Nat}
    (h : r15HeapInternM c S = some (r, T)) :
    ∃ q, r15HeapIntern S.store c = some q ∧ r = q.root ∧
      T.store = q.store ∧ T.memo = S.memo ∧ T.dispatches = S.dispatches := by
  unfold r15HeapInternM at h
  split at h
  · cases h
  · rename_i q hq
    cases h
    exact ⟨q, hq, rfl, rfl, rfl, rfl⟩

theorem rhpEncode_intern_runs {S T : r15HeapMachine} {c : r15HeapCell} {r : Nat}
    (h : r15HeapInternM c S = some (r, T)) (k : rhpEncodeStack) :
    rhpEncodeRuns
      ⟨rhpRuntimeOf S, .primitive (.intern (rhpStoreOf S.store)
        (rhpUnaryOf S.store.length) (rhpCellOf c) []), k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ (rhpInternBudget S.store c + 1) := by
  obtain ⟨q, hq, rfl, hH, hM, hD⟩ := rhpInternM_raw h
  have hp := rhpEncodeRuns_primitive
    (by simpa only [hq, Option.map_some] using rhpIntern_runs S.store c []) (rhpRuntimeOf S) k
  have hc : (rhpEncodeControl
      ⟨rhpRuntimeOf S, .primitive (.ret (.intern (some (rhpInternOf q))) []), k⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨rhpRuntimeOf T, .returning (rhpUnaryOf q.root), k⟩) := by
    simp only [rhpEncodeControl, rhpInternOf, rhpRuntimeOf, hH, hM, hD, Option.map_some]
    rfl
  exact rhpEncodeRuns_trans hp (rhpEncodeRuns_control hc)

theorem rhpEncode_intern_bound {S T : r15HeapMachine} {c : r15HeapCell} {r Q : Nat}
    (hH : r15HeapOK S.store) (h : r15HeapInternM c S = some (r, T))
    (hQ : T.store.length ≤ Q) : rhpInternBudget S.store c + 1 ≤ 40 * (Q + 1) ^ 2 + 8 := by
  obtain ⟨q, hq, _, hstore, _, _⟩ := rhpInternM_raw h
  have hn := (r15HeapIntern_progress h).1
  have hs := r15HeapIntern_steps hH hq
  have hb := rhpInternBudget_paid hq
  have hsq : (S.store.length + 1) ^ 2 ≤ (Q + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hcost : q.steps ≤ 20 * (Q + 1) ^ 2 :=
    Nat.le_trans hs (Nat.mul_le_mul_left 20 hsq)
  omega

def rhpEncodeBudget (Q : Nat) (t : Tree) : Nat := t.size * (64 * (Q + 1) ^ 2)

/-- The original encoder and concrete conversion machine return the exact
same rooted store and preserve the complete ordered memo/counter. The bound
comes from actual source-node visits and interning paths. -/
theorem rhpEncode_simulates (t : Tree) (Q : Nat) {S T : r15HeapMachine} {M : Memo} {r : Nat}
    (hS : r15HeapModel S M) (h : r15HeapEncode t S = some (r, T))
    (hQ : T.store.length ≤ Q) (k : rhpEncodeStack) :
    rhpEncodeRuns ⟨rhpRuntimeOf S, .visit t, k⟩
      ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), k⟩ (rhpEncodeBudget Q t) := by
  have hpos : 1 ≤ (Q + 1) ^ 2 := by
    have : 0 < (Q + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  induction t generalizing S T r k with
  | leaf =>
    have h0 : (rhpEncodeControl ⟨rhpRuntimeOf S, .visit .leaf, k⟩).map
        (fun q => (q.1.val, q.2)) = some (0,
          ⟨rhpRuntimeOf S, .primitive (.intern (rhpStoreOf S.store)
            (rhpUnaryOf S.store.length) .leaf []), k⟩) := rfl
    have hb := rhpEncode_intern_bound hS.1 h hQ
    apply rhpEncodeRuns_mono
      (rhpEncodeRuns_trans (rhpEncodeRuns_control h0) (rhpEncode_intern_runs h k))
    dsimp only [rhpEncodeBudget, Tree.size]
    omega
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨a, U, h1, h2⟩ := h
    have hU := (r15HeapEncode_result t hS h1).1
    have hQU : U.store.length ≤ Q := Nat.le_trans (r15HeapIntern_progress h2).1 hQ
    have h0 : (rhpEncodeControl ⟨rhpRuntimeOf S, .visit (.stem t), k⟩).map
        (fun q => (q.1.val, q.2)) = some (8, ⟨rhpRuntimeOf S, .visit t, .stem :: k⟩) := rfl
    have ht := ih hS h1 hQU (.stem :: k)
    have h1c : (rhpEncodeControl ⟨rhpRuntimeOf U, .returning (rhpUnaryOf a), .stem :: k⟩).map
        (fun q => (q.1.val, q.2)) = some (2,
          ⟨rhpRuntimeOf U, .primitive (.intern (rhpStoreOf U.store)
            (rhpUnaryOf U.store.length) (rhpCellOf (.stem a)) []), k⟩) := rfl
    have hb := rhpEncode_intern_bound hU.1 h2 hQ
    have hp := rhpEncodeRuns_trans (rhpEncodeRuns_control h0) ht
    have hp := rhpEncodeRuns_trans hp (rhpEncodeRuns_control h1c)
    have hp := rhpEncodeRuns_trans hp (rhpEncode_intern_runs h2 k)
    apply rhpEncodeRuns_mono hp
    simp only [rhpEncodeBudget, Tree.size, Nat.add_mul, Nat.one_mul]
    omega
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨a, U, h1, b, V, h2, h3⟩ := h
    have hU := (r15HeapEncode_result t hS h1).1
    have hV := (r15HeapEncode_result u hU h2).1
    have hQV : V.store.length ≤ Q := Nat.le_trans (r15HeapIntern_progress h3).1 hQ
    have hQU : U.store.length ≤ Q := Nat.le_trans (r15HeapEncode_progress u h2).1 hQV
    have h0 : (rhpEncodeControl ⟨rhpRuntimeOf S, .visit (.fork t u), k⟩).map
        (fun q => (q.1.val, q.2)) = some (8, ⟨rhpRuntimeOf S, .visit t, .left u :: k⟩) := rfl
    have ht := iht hS h1 hQU (.left u :: k)
    have h1c : (rhpEncodeControl ⟨rhpRuntimeOf U, .returning (rhpUnaryOf a), .left u :: k⟩).map
        (fun q => (q.1.val, q.2)) = some (8, ⟨rhpRuntimeOf U, .visit u, .right (rhpUnaryOf a) :: k⟩) := rfl
    have hu := ihu hU h2 hQV (.right (rhpUnaryOf a) :: k)
    have h2c : (rhpEncodeControl ⟨rhpRuntimeOf V, .returning (rhpUnaryOf b), .right (rhpUnaryOf a) :: k⟩).map
        (fun q => (q.1.val, q.2)) = some (3,
          ⟨rhpRuntimeOf V, .primitive (.intern (rhpStoreOf V.store)
            (rhpUnaryOf V.store.length) (rhpCellOf (.fork a b)) []), k⟩) := rfl
    have hb := rhpEncode_intern_bound hV.1 h3 hQ
    have hp := rhpEncodeRuns_trans (rhpEncodeRuns_control h0) ht
    have hp := rhpEncodeRuns_trans hp (rhpEncodeRuns_control h1c)
    have hp := rhpEncodeRuns_trans hp hu
    have hp := rhpEncodeRuns_trans hp (rhpEncodeRuns_control h2c)
    have hp := rhpEncodeRuns_trans hp (rhpEncode_intern_runs h3 k)
    apply rhpEncodeRuns_mono hp
    simp only [rhpEncodeBudget, Tree.size, Nat.add_mul, Nat.one_mul]
    omega

def rhpEncodeInitial (S : r15HeapMachine) (t : Tree) : Nat :=
  rhpRuntimeFootprint (rhpRuntimeOf S) + 3 * t.size + 32

/-- Complete source conversion from a canonical modeled initial heap, with
unavoidable source-size dependence, explicit conversion continuations and a
cubic transition formula in initial capacity and source size. -/
theorem rhpEncode_total (t : Tree) (S : r15HeapMachine) (M : Memo)
    (hS : r15HeapModel S M) :
    let B := rhpEncodeBudget (S.store.length + t.size) t + 1
    ∃ r T steps allocated es,
      r15HeapEncode t S = some (r, T) ∧ r15HeapModel T M ∧
      r15HeapExpand T.store r = some t ∧
      T.memo = S.memo ∧ T.dispatches = S.dispatches ∧
      rhpEncodeExec ⟨rhpRuntimeOf S, .visit t, []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      steps ≤ B ∧ allocated ≤ 8 * B ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpEncodeInitial S t) es ∧
      r15HeapTrace_peak (rhpEncodeInitial S t) es ≤ rhpEncodeInitial S t + 8 * B := by
  dsimp only
  obtain ⟨r, T, h, hOK, hcan, hv, hext, hlen⟩ :=
    r15HeapEncode_correct t S hS.1 hS.2.1
  have hT := (r15HeapEncode_result t hS h).1
  have hf := r15HeapEncode_fields t h
  have hp := rhpEncode_simulates t (S.store.length + t.size) hS h hlen []
  have hc : (rhpEncodeControl ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), []⟩).map
      (fun q => (q.1.val, q.2)) = some (0, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) := rfl
  obtain ⟨steps, allocated, hpath, hb⟩ := rhpEncodeRuns_trans hp (rhpEncodeRuns_control hc)
  have ha := Nat.le_trans (rhpEncodeExec_allocation hpath) (Nat.mul_le_mul_left 8 hb)
  obtain ⟨es, hn, hs, hA, hflow⟩ := rhpEncodeExec_chronological hpath
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpEncodeInitial S t)
  exact ⟨r, T, steps, allocated, es, h, hT, hv, hf.1, hf.2, hpath, hb, ha, hn, hA,
    hvalid, (by rw [hpeak]; exact Nat.add_le_add_left ha (rhpEncodeInitial S t))⟩

end Tree
end TreeCalculus
