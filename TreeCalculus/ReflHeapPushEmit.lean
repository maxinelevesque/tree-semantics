/-
# Paid elementary whole-store wire emission

The machine validates the supplied unary root, emits one alphabet symbol per
buffer-link transition, and reverses the temporary buffer one link at a time.
Pending unary/cell jobs are concrete continuation records. Next inspects only
one job, constructor or unary node; it never calls an old serializer, length,
append, reverse, or Nat arithmetic. The original heap/memo/counter remains
held throughout. No expanded value is serialized.

Allocation labels count two words per buffer link, four per job/link, eight
for validation control, and at most sixteen in a descriptor expansion. Old
and temporary buffers are retained in the persistent no-reclamation layout.

Not proved here: external source/fuel layout construction, paid parsing or
full raw evaluator failures. This separate post-c1 source is unchecked; the
queued FixedQuant closure and original green Space files are untouched.
-/
import TreeCalculus.ReflHeapPushSpace
import TreeCalculus.ReflHeap15WireDecode

namespace TreeCalculus
namespace Tree

inductive rhpEmitJob where
  | symbol : r15HeapWire → rhpEmitJob
  | unary : rhpUnary → rhpEmitJob
  | cells : rhpStore → rhpEmitJob

inductive rhpEmitCode where
  | start : rhpUnary → rhpEmitCode
  | check : rhpCfg → rhpUnary → rhpEmitCode
  | output : List rhpEmitJob → List r15HeapWire → rhpEmitCode
  | reverse : List r15HeapWire → List r15HeapWire → rhpEmitCode
  | done : List r15HeapWire → rhpEmitCode
  | failed : rhpEmitCode

structure rhpEmitCfg where
  data : rhpRuntime
  code : rhpEmitCode

def rhpEmitControl : rhpEmitCfg → Option (Fin 17 × rhpEmitCfg)
  | ⟨D, .start r⟩ => some (8, ⟨D, .check (.less r D.capacity []) r⟩)
  | ⟨D, .check (.ret (.test true) []) r⟩ =>
      some (12, ⟨D, .output [.unary D.capacity, .unary r, .cells D.store] []⟩)
  | ⟨D, .check (.ret (.test false) []) _⟩ => some (0, ⟨D, .failed⟩)
  | ⟨D, .output [] rev⟩ => some (0, ⟨D, .reverse rev []⟩)
  | ⟨D, .output (.symbol x :: jobs) rev⟩ => some (2, ⟨D, .output jobs (x :: rev)⟩)
  | ⟨D, .output (.unary [] :: jobs) rev⟩ => some (2, ⟨D, .output jobs (.zero :: rev)⟩)
  | ⟨D, .output (.unary (_ :: a) :: jobs) rev⟩ =>
      some (6, ⟨D, .output (.unary a :: jobs) (.one :: rev)⟩)
  | ⟨D, .output (.cells [] :: jobs) rev⟩ => some (0, ⟨D, .output jobs rev⟩)
  | ⟨D, .output (.cells (.leaf :: H) :: jobs) rev⟩ =>
      some (8, ⟨D, .output (.symbol .leafTag :: .cells H :: jobs) rev⟩)
  | ⟨D, .output (.cells (.stem a :: H) :: jobs) rev⟩ =>
      some (12, ⟨D, .output (.symbol .stemTag :: .unary a :: .cells H :: jobs) rev⟩)
  | ⟨D, .output (.cells (.fork a b :: H) :: jobs) rev⟩ =>
      some (16, ⟨D, .output (.symbol .forkTag :: .unary a :: .unary b :: .cells H :: jobs) rev⟩)
  | ⟨D, .reverse [] out⟩ => some (0, ⟨D, .done out⟩)
  | ⟨D, .reverse (x :: xs) out⟩ => some (2, ⟨D, .reverse xs (x :: out)⟩)
  | _ => none

inductive rhpEmitStep : rhpEmitCfg → Nat → rhpEmitCfg → Prop where
  | micro {D q q' r a} : rhpStep q a q' →
      rhpEmitStep ⟨D, .check q r⟩ a ⟨D, .check q' r⟩
  | control {c d a} : (rhpEmitControl c).map (fun q => (q.1.val, q.2)) = some (a, d) →
      rhpEmitStep c a d

inductive rhpEmitExec : rhpEmitCfg → Nat → Nat → rhpEmitCfg → Prop where
  | refl (c) : rhpEmitExec c 0 0 c
  | cons {c d e t a b} : rhpEmitStep c a d → rhpEmitExec d t b e →
      rhpEmitExec c (t + 1) (a + b) e

theorem rhpEmitExec_one {c d : rhpEmitCfg} {a : Nat} (h : rhpEmitStep c a d) :
    rhpEmitExec c 1 a d := by simpa using rhpEmitExec.cons h (rhpEmitExec.refl d)

theorem rhpEmitExec_trans {c d e : rhpEmitCfg} {s t a b : Nat}
    (h : rhpEmitExec c s a d) (g : rhpEmitExec d t b e) :
    rhpEmitExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpEmitExec.cons hs (ih g)

theorem rhpEmitStep_allocation {c d : rhpEmitCfg} {a : Nat} (h : rhpEmitStep c a d) :
    a ≤ 16 := by
  cases h with
  | micro hs => exact Nat.le_trans (rhpStep_allocation hs) (by decide)
  | control hc =>
    cases he : rhpEmitControl c with
    | none => simp only [he, Option.map_none] at hc; cases hc
    | some q =>
      simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hc
      have hb := q.1.isLt
      omega

theorem rhpEmitExec_allocation {c d : rhpEmitCfg} {t a : Nat} (h : rhpEmitExec c t a d) :
    a ≤ 16 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have ha := rhpEmitStep_allocation hs; omega

def rhpEmitRuns (c d : rhpEmitCfg) (budget : Nat) : Prop :=
  ∃ steps allocated, rhpEmitExec c steps allocated d ∧ steps ≤ budget

theorem rhpEmitRuns_mono {c d : rhpEmitCfg} {s t : Nat}
    (h : rhpEmitRuns c d s) (hbound : s ≤ t) : rhpEmitRuns c d t := by
  obtain ⟨n, a, he, hb⟩ := h
  exact ⟨n, a, he, Nat.le_trans hb hbound⟩

theorem rhpEmitRuns_trans {c d e : rhpEmitCfg} {s t : Nat}
    (h : rhpEmitRuns c d s) (g : rhpEmitRuns d e t) : rhpEmitRuns c e (s + t) := by
  obtain ⟨n, a, he, hb⟩ := h
  obtain ⟨m, b, ge, gb⟩ := g
  exact ⟨n + m, a + b, rhpEmitExec_trans he ge, Nat.add_le_add hb gb⟩

theorem rhpEmitRuns_control {c d : rhpEmitCfg} {a : Nat}
    (h : (rhpEmitControl c).map (fun q => (q.1.val, q.2)) = some (a, d)) :
    rhpEmitRuns c d 1 := ⟨1, a, rhpEmitExec_one (.control h), Nat.le_refl _⟩

theorem rhpEmitExec_primitive {q q' : rhpCfg} {t a : Nat} (h : rhpExec q t a q')
    (D : rhpRuntime) (r : rhpUnary) :
    rhpEmitExec ⟨D, .check q r⟩ t a ⟨D, .check q' r⟩ := by
  induction h with
  | refl => exact .refl _
  | cons hs ht ih => exact .cons (.micro hs) ih

theorem rhpEmitRuns_primitive {q q' : rhpCfg} {budget : Nat} (h : rhpRuns q q' budget)
    (D : rhpRuntime) (r : rhpUnary) : rhpEmitRuns ⟨D, .check q r⟩ ⟨D, .check q' r⟩ budget := by
  obtain ⟨t, a, he, hb⟩ := h
  exact ⟨t, a, rhpEmitExec_primitive he D r, hb⟩

/-- The finite one/zero wire for n is emitted by n+1 real transitions. -/
theorem rhpEmit_unary_runs (D : rhpRuntime) (n : Nat) (jobs : List rhpEmitJob)
    (rev : List r15HeapWire) :
    rhpEmitRuns ⟨D, .output (.unary (rhpUnaryOf n) :: jobs) rev⟩
      ⟨D, .output jobs ((r15HeapWireNat n).reverse ++ rev)⟩ (n + 1) := by
  induction n generalizing rev with
  | zero => exact rhpEmitRuns_control (a := 2) (by rfl)
  | succ n ih =>
    have hs : (rhpEmitControl ⟨D, .output (.unary (rhpUnaryOf (n + 1)) :: jobs) rev⟩).map
        (fun q => (q.1.val, q.2)) = some (6,
          ⟨D, .output (.unary (rhpUnaryOf n) :: jobs) (.one :: rev)⟩) := rfl
    have he := rhpEmitRuns_trans (rhpEmitRuns_control hs) (ih (.one :: rev))
    have hword : r15HeapWireNat (n + 1) = .one :: r15HeapWireNat n := rfl
    apply rhpEmitRuns_mono (by
      simpa only [hword, List.reverse_cons, List.append_assoc, List.singleton_append] using he)
    omega

/-- Every cell/tag/unary field and the terminal store cursor are visited. -/
theorem rhpEmit_store_runs (D : rhpRuntime) (H : r15HeapStore) (jobs : List rhpEmitJob)
    (rev : List r15HeapWire) :
    rhpEmitRuns ⟨D, .output (.cells (rhpStoreOf H) :: jobs) rev⟩
      ⟨D, .output jobs ((r15HeapWireStore H).reverse ++ rev)⟩
      (H.length + r15HeapStore_words H + 1) := by
  induction H generalizing rev with
  | nil => exact rhpEmitRuns_control (a := 0) (by rfl)
  | cons c H ih =>
    cases c with
    | leaf =>
      have hs : (rhpEmitControl
          ⟨D, .output (.cells (rhpStoreOf (.leaf :: H)) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (8,
            ⟨D, .output (.symbol .leafTag :: .cells (rhpStoreOf H) :: jobs) rev⟩) := rfl
      have ht : (rhpEmitControl
          ⟨D, .output (.symbol .leafTag :: .cells (rhpStoreOf H) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (2,
            ⟨D, .output (.cells (rhpStoreOf H) :: jobs) (.leafTag :: rev)⟩) := rfl
      have he := rhpEmitRuns_trans
        (rhpEmitRuns_trans (rhpEmitRuns_control hs) (rhpEmitRuns_control ht)) (ih (.leafTag :: rev))
      apply rhpEmitRuns_mono (by
        simpa only [r15HeapWireStore, r15HeapWireCell, List.singleton_append,
          List.reverse_cons, List.append_assoc] using he)
      simp only [List.length_cons, r15HeapStore_words, r15HeapCell_words]; omega
    | stem a =>
      have hs : (rhpEmitControl
          ⟨D, .output (.cells (rhpStoreOf (.stem a :: H)) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (12,
            ⟨D, .output (.symbol .stemTag :: .unary (rhpUnaryOf a) ::
              .cells (rhpStoreOf H) :: jobs) rev⟩) := rfl
      have ht : (rhpEmitControl
          ⟨D, .output (.symbol .stemTag :: .unary (rhpUnaryOf a) ::
            .cells (rhpStoreOf H) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (2,
            ⟨D, .output (.unary (rhpUnaryOf a) :: .cells (rhpStoreOf H) :: jobs)
              (.stemTag :: rev)⟩) := rfl
      have hn := rhpEmit_unary_runs D a (.cells (rhpStoreOf H) :: jobs) (.stemTag :: rev)
      have he := rhpEmitRuns_trans
        (rhpEmitRuns_trans (rhpEmitRuns_trans (rhpEmitRuns_control hs)
          (rhpEmitRuns_control ht)) hn) (ih ((r15HeapWireNat a).reverse ++ .stemTag :: rev))
      apply rhpEmitRuns_mono (by
        simpa only [r15HeapWireStore, r15HeapWireCell, List.reverse_append,
          List.reverse_cons, List.append_assoc, List.singleton_append] using he)
      simp only [List.length_cons, r15HeapStore_words, r15HeapCell_words]; omega
    | fork a b =>
      have hs : (rhpEmitControl
          ⟨D, .output (.cells (rhpStoreOf (.fork a b :: H)) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (16,
            ⟨D, .output (.symbol .forkTag :: .unary (rhpUnaryOf a) :: .unary (rhpUnaryOf b) ::
              .cells (rhpStoreOf H) :: jobs) rev⟩) := rfl
      have ht : (rhpEmitControl
          ⟨D, .output (.symbol .forkTag :: .unary (rhpUnaryOf a) :: .unary (rhpUnaryOf b) ::
            .cells (rhpStoreOf H) :: jobs) rev⟩).map
          (fun q => (q.1.val, q.2)) = some (2,
            ⟨D, .output (.unary (rhpUnaryOf a) :: .unary (rhpUnaryOf b) ::
              .cells (rhpStoreOf H) :: jobs) (.forkTag :: rev)⟩) := rfl
      have hA := rhpEmit_unary_runs D a
        (.unary (rhpUnaryOf b) :: .cells (rhpStoreOf H) :: jobs) (.forkTag :: rev)
      have hB := rhpEmit_unary_runs D b (.cells (rhpStoreOf H) :: jobs)
        ((r15HeapWireNat a).reverse ++ .forkTag :: rev)
      have he := rhpEmitRuns_trans
        (rhpEmitRuns_trans (rhpEmitRuns_trans (rhpEmitRuns_trans (rhpEmitRuns_control hs)
          (rhpEmitRuns_control ht)) hA) hB)
        (ih ((r15HeapWireNat b).reverse ++ ((r15HeapWireNat a).reverse ++ .forkTag :: rev)))
      apply rhpEmitRuns_mono (by
        simpa only [r15HeapWireStore, r15HeapWireCell, List.reverse_append,
          List.reverse_cons, List.append_assoc, List.singleton_append] using he)
      simp only [List.length_cons, r15HeapStore_words, r15HeapCell_words]; omega

/-- Reverse is an elementary second pass; no whole-buffer operation occurs
in Next, and every newly allocated output link is counted. -/
theorem rhpEmit_reverse_runs (D : rhpRuntime) (xs out : List r15HeapWire) :
    rhpEmitRuns ⟨D, .reverse xs out⟩ ⟨D, .done (xs.reverse ++ out)⟩ (xs.length + 1) := by
  induction xs generalizing out with
  | nil => exact rhpEmitRuns_control (a := 0) (by rfl)
  | cons x xs ih =>
    have hs : (rhpEmitControl ⟨D, .reverse (x :: xs) out⟩).map
        (fun q => (q.1.val, q.2)) = some (2, ⟨D, .reverse xs (x :: out)⟩) := rfl
    have he := rhpEmitRuns_trans (rhpEmitRuns_control hs) (ih (x :: out))
    apply rhpEmitRuns_mono (by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using he)
    simp only [List.length_cons]; omega

def rhpEmitBudget (H : r15HeapStore) (a : Nat) : Nat := 4 * (r15HeapWireGraph H a).length + 8

/-- Raw whole-store emission needs only a valid root and the faithful cached
capacity in RuntimeOf; it does not silently assume canonicality of the store. -/
theorem rhpEmit_graph_runs (S : r15HeapMachine) (a : Nat) (ha : a < S.store.length) :
    rhpEmitRuns ⟨rhpRuntimeOf S, .start (rhpUnaryOf a)⟩
      ⟨rhpRuntimeOf S, .done (r15HeapWireGraph S.store a)⟩ (rhpEmitBudget S.store a) := by
  let D := rhpRuntimeOf S
  have h0 : (rhpEmitControl ⟨D, .start (rhpUnaryOf a)⟩).map
      (fun q => (q.1.val, q.2)) = some (8,
        ⟨D, .check (.less (rhpUnaryOf a) (rhpUnaryOf S.store.length) []) (rhpUnaryOf a)⟩) := rfl
  have hless := rhpEmitRuns_primitive (rhpLess_short_runs a S.store.length []) D (rhpUnaryOf a)
  have h1 : (rhpEmitControl
      ⟨D, .check (.ret (.test true) []) (rhpUnaryOf a)⟩).map
      (fun q => (q.1.val, q.2)) = some (12,
        ⟨D, .output [.unary (rhpUnaryOf S.store.length), .unary (rhpUnaryOf a),
          .cells (rhpStoreOf S.store)] []⟩) := rfl
  have hN := rhpEmit_unary_runs D S.store.length [.unary (rhpUnaryOf a), .cells (rhpStoreOf S.store)] []
  have hA := rhpEmit_unary_runs D a [.cells (rhpStoreOf S.store)] (r15HeapWireNat S.store.length).reverse
  have hH := rhpEmit_store_runs D S.store []
    ((r15HeapWireNat a).reverse ++ (r15HeapWireNat S.store.length).reverse)
  have hp := rhpEmitRuns_trans (rhpEmitRuns_control h0)
    (by simpa only [ha, decide_true] using hless)
  have hp := rhpEmitRuns_trans hp (rhpEmitRuns_control h1)
  have hp := rhpEmitRuns_trans hp (by simpa only [List.append_nil] using hN)
  have hp := rhpEmitRuns_trans hp hA
  have hp := rhpEmitRuns_trans hp hH
  have hshape : (r15HeapWireStore S.store).reverse ++
      ((r15HeapWireNat a).reverse ++ (r15HeapWireNat S.store.length).reverse) =
      (r15HeapWireGraph S.store a).reverse := by
    simp only [r15HeapWireGraph, List.reverse_append, List.append_assoc]
  rw [hshape] at hp
  have h2 : (rhpEmitControl
      ⟨D, .output [] (r15HeapWireGraph S.store a).reverse⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D, .reverse (r15HeapWireGraph S.store a).reverse []⟩) := rfl
  have hr := rhpEmit_reverse_runs D (r15HeapWireGraph S.store a).reverse []
  have hp := rhpEmitRuns_trans (rhpEmitRuns_trans hp (rhpEmitRuns_control h2)) hr
  apply rhpEmitRuns_mono (by simpa only [List.reverse_reverse, List.append_nil] using hp)
  simp only [rhpEmitBudget, List.length_reverse, r15HeapWireGraph_length]
  omega


/-- Deterministic executable next state: finite control or ONE primitive
transition during root validation. -/
def rhpEmitNext (c : rhpEmitCfg) : Option (Nat × rhpEmitCfg) :=
  match rhpEmitControl c with
  | some (a, d) => some (a.val, d)
  | none => match c with
    | ⟨D, .check q r⟩ => (rhpNext q).map (fun p => (p.1.val, ⟨D, .check p.2 r⟩))
    | _ => none

theorem rhpEmitControl_micro_none {D : rhpRuntime} {q q' : rhpCfg}
    {r : rhpUnary} {a : Nat} (h : rhpStep q a q') :
    rhpEmitControl ⟨D, .check q r⟩ = none := by
  cases q <;> try rfl
  case ret value stack =>
    cases stack with
    | nil => simp [rhpStep, rhpNext] at h
    | cons frame stack =>
      cases value with
      | test flag => cases flag <;> rfl
      | unary word => rfl
      | cell c => rfl
      | read c => rfl
      | address a => rfl
      | intern q => rfl

theorem rhpEmitStep_next {c d : rhpEmitCfg} {a : Nat} (h : rhpEmitStep c a d) :
    rhpEmitNext c = some (a, d) := by
  cases h with
  | micro h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpEmitNext, rhpEmitControl_micro_none h, hn, Option.map_some]
  | control h =>
    obtain ⟨⟨label, target⟩, hn, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    simp only [rhpEmitNext, hn]

def rhpEmitRunFor : Nat → rhpEmitCfg → Nat × rhpEmitCfg
  | 0, c => (0, c)
  | n + 1, c => match rhpEmitNext c with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpEmitRunFor n d
        (allocated + next.1, next.2)

theorem rhpEmitExec_runFor {c d : rhpEmitCfg} {steps allocated : Nat}
    (h : rhpEmitExec c steps allocated d) : rhpEmitRunFor steps c = (allocated, d) := by
  induction h with
  | refl c => rfl
  | cons hs ht ih => simp only [rhpEmitRunFor, rhpEmitStep_next hs, ih]

theorem rhpEmitExec_chronological {c d : rhpEmitCfg} {steps allocated : Nat}
    (h : rhpEmitExec c steps allocated d) :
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


/-- The emitter retains validation failure's actual scan, frame allocation
and control work. Invalid roots do not erase earlier machine history. -/
theorem rhpEmit_bad_root (S : r15HeapMachine) (a : Nat) (hbad : ¬ a < S.store.length) :
    ∃ steps allocated,
      rhpEmitExec ⟨rhpRuntimeOf S, .start (rhpUnaryOf a)⟩ steps allocated
        ⟨rhpRuntimeOf S, .failed⟩ ∧
      steps ≤ a + 3 ∧ 8 ≤ allocated ∧ allocated ≤ 8 * (a + 1) + 8 := by
  let D := rhpRuntimeOf S
  obtain ⟨t, alloc, ht, hb⟩ := rhpLess_short_runs a S.store.length []
  have ht' : rhpExec (.less (rhpUnaryOf a) (rhpUnaryOf S.store.length) []) t alloc
      (.ret (.test false) []) := by simpa only [hbad, decide_false] using ht
  have h0 : rhpEmitStep ⟨D, .start (rhpUnaryOf a)⟩ 8
      ⟨D, .check (.less (rhpUnaryOf a) (rhpUnaryOf S.store.length) []) (rhpUnaryOf a)⟩ :=
    .control (by rfl)
  have h1 : rhpEmitStep ⟨D, .check (.ret (.test false) []) (rhpUnaryOf a)⟩ 0
      ⟨D, .failed⟩ := .control (by rfl)
  have hp := rhpEmitExec_trans (rhpEmitExec_trans (rhpEmitExec_one h0)
    (rhpEmitExec_primitive ht' D (rhpUnaryOf a))) (rhpEmitExec_one h1)
  have halloc := Nat.le_trans (rhpExec_allocation ht) (Nat.mul_le_mul_left 8 hb)
  refine ⟨t + 2, 8 + alloc, ?_, by omega, by omega, by omega⟩
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero] using hp

def rhpEmitInitial (S : r15HeapMachine) (a : Nat) : Nat :=
  rhpRuntimeFootprint (rhpRuntimeOf S) + 2 * a + 64

/-- Paid emission, exact old wire order, executable-runner equation and
chronological allocation/peak all come from one and the same actual path.
The readback equality here is specification-level; reader work is separate. -/
theorem rhpEmit_graph_resources (S : r15HeapMachine) (a : Nat) (ha : a < S.store.length) :
    ∃ steps allocated es,
      rhpEmitExec ⟨rhpRuntimeOf S, .start (rhpUnaryOf a)⟩ steps allocated
        ⟨rhpRuntimeOf S, .done (r15HeapWireGraph S.store a)⟩ ∧
      rhpEmitRunFor steps ⟨rhpRuntimeOf S, .start (rhpUnaryOf a)⟩ =
        (allocated, ⟨rhpRuntimeOf S, .done (r15HeapWireGraph S.store a)⟩) ∧
      steps ≤ rhpEmitBudget S.store a ∧ allocated ≤ 16 * rhpEmitBudget S.store a ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpEmitInitial S a) es ∧
      r15HeapTrace_peak (rhpEmitInitial S a) es = rhpEmitInitial S a + allocated ∧
      r15HeapReadWireGraph (r15HeapWireGraph S.store a) = some (S.store, a) := by
  obtain ⟨steps, allocated, hp, hb⟩ := rhpEmit_graph_runs S a ha
  have hA := Nat.le_trans (rhpEmitExec_allocation hp) (Nat.mul_le_mul_left 16 hb)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpEmitExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpEmitInitial S a)
  exact ⟨steps, allocated, es, hp, rhpEmitExec_runFor hp, hb, hA, hn,
    hsum, hv, hpeak, r15HeapWireGraph_roundtrip S.store a⟩

end Tree
end TreeCalculus
