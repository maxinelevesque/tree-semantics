/-
# Elementary reader for the exact whole-store wire

Unary headers/fields are reconstructed one link per `one` symbol. A unary
remaining-row counter controls descriptor reads; cells accumulate in reverse
and a separate one-link pass restores newest-first order. Next does not call
the old parser, List.length/reverse/append or Nat arithmetic. It rejects bad
symbols, truncated fields/rows and trailing input with explicit failure states.
No canonicalization or implicit garbage collection changes the raw graph.

Two-word unary/list links, explicit descriptors and up-to-eight-word resume
records are charged by each transition. This is new unchecked post-c1 source;
the queued FixedQuant closure and green Space source remain unchanged.

Not proved here: full raw evaluator failure classification, external source
layout/fuel construction, or host runtime. Successful exact-wire roundtrip is
a proved-path draft, not a claim that the old specification parser is paid.
-/
import TreeCalculus.ReflHeapPushEmit

namespace TreeCalculus
namespace Tree

inductive rhpParseResume where
  | capacity
  | root : rhpUnary → rhpParseResume
  | stem : rhpUnary → rhpUnary → rhpUnary → rhpStore → rhpParseResume
  | forkLeft : rhpUnary → rhpUnary → rhpUnary → rhpStore → rhpParseResume
  | forkRight : rhpUnary → rhpUnary → rhpUnary → rhpStore → rhpUnary → rhpParseResume

inductive rhpParseCfg where
  | start : List r15HeapWire → rhpParseCfg
  | unary : List r15HeapWire → rhpUnary → rhpParseResume → rhpParseCfg
  | cells : rhpUnary → rhpUnary → rhpUnary → List r15HeapWire → rhpStore → rhpParseCfg
  | reverse : rhpStore → rhpStore → rhpUnary → rhpUnary → rhpParseCfg
  | done : rhpStore → rhpUnary → rhpUnary → rhpParseCfg
  | failed : rhpParseCfg

/-- Four fixed resume fields (plus a saved fork root when needed) fit in the
explicit eight-word continuation allocation. -/
def rhpParseAfter : rhpParseResume → rhpUnary → List r15HeapWire → Fin 9 × rhpParseCfg
  | .capacity, n, rest => (8, .unary rest [] (.root n))
  | .root capacity, r, rest => (8, .cells capacity capacity r rest [])
  | .stem capacity r remaining acc, a, rest =>
      (4, .cells remaining capacity r rest (.stem a :: acc))
  | .forkLeft capacity r remaining acc, a, rest =>
      (8, .unary rest [] (.forkRight capacity r remaining acc a))
  | .forkRight capacity r remaining acc a, b, rest =>
      (5, .cells remaining capacity r rest (.fork a b :: acc))

def rhpParseNext : rhpParseCfg → Option (Fin 9 × rhpParseCfg)
  | .start xs => some (8, .unary xs [] .capacity)
  | .unary (.one :: xs) out resume => some (2, .unary xs (() :: out) resume)
  | .unary (.zero :: xs) out resume => some (rhpParseAfter resume out xs)
  | .unary _ _ _ => some (0, .failed)
  | .cells [] capacity r [] acc => some (0, .reverse acc [] capacity r)
  | .cells [] _ _ (_ :: _) _ => some (0, .failed)
  | .cells (_ :: remaining) capacity r (.leafTag :: xs) acc =>
      some (3, .cells remaining capacity r xs (.leaf :: acc))
  | .cells (_ :: remaining) capacity r (.stemTag :: xs) acc =>
      some (8, .unary xs [] (.stem capacity r remaining acc))
  | .cells (_ :: remaining) capacity r (.forkTag :: xs) acc =>
      some (8, .unary xs [] (.forkLeft capacity r remaining acc))
  | .cells (_ :: _) _ _ _ _ => some (0, .failed)
  | .reverse [] out capacity r => some (0, .done out capacity r)
  | .reverse (c :: H) out capacity r => some (2, .reverse H (c :: out) capacity r)
  | .done _ _ _ => none
  | .failed => none

def rhpParseStep (c : rhpParseCfg) (allocated : Nat) (d : rhpParseCfg) : Prop :=
  (rhpParseNext c).map (fun q => (q.1.val, q.2)) = some (allocated, d)

inductive rhpParseExec : rhpParseCfg → Nat → Nat → rhpParseCfg → Prop where
  | refl (c) : rhpParseExec c 0 0 c
  | cons {c d e t a b} : rhpParseStep c a d → rhpParseExec d t b e →
      rhpParseExec c (t + 1) (a + b) e

theorem rhpParseExec_one {c d : rhpParseCfg} {a : Nat} (h : rhpParseStep c a d) :
    rhpParseExec c 1 a d := by simpa using rhpParseExec.cons h (rhpParseExec.refl d)

theorem rhpParseExec_trans {c d e : rhpParseCfg} {s t a b : Nat}
    (h : rhpParseExec c s a d) (g : rhpParseExec d t b e) :
    rhpParseExec c (s + t) (a + b) e := by
  induction h with
  | refl => simpa using g
  | cons hs ht ih =>
    simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rhpParseExec.cons hs (ih g)

theorem rhpParseStep_allocation {c d : rhpParseCfg} {a : Nat} (h : rhpParseStep c a d) :
    a ≤ 8 := by
  obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.1 h
  have ha : q.1.val = a := congrArg Prod.fst he
  have hb := q.1.isLt
  omega

theorem rhpParseExec_allocation {c d : rhpParseCfg} {t a : Nat} (h : rhpParseExec c t a d) :
    a ≤ 8 * t := by
  induction h with
  | refl => omega
  | cons hs ht ih => have hb := rhpParseStep_allocation hs; omega

def rhpParseRuns (c d : rhpParseCfg) (budget : Nat) : Prop :=
  ∃ steps allocated, rhpParseExec c steps allocated d ∧ steps ≤ budget

theorem rhpParseRuns_mono {c d : rhpParseCfg} {s t : Nat}
    (h : rhpParseRuns c d s) (hbound : s ≤ t) : rhpParseRuns c d t := by
  obtain ⟨n, a, he, hb⟩ := h
  exact ⟨n, a, he, Nat.le_trans hb hbound⟩

theorem rhpParseRuns_trans {c d e : rhpParseCfg} {s t : Nat}
    (h : rhpParseRuns c d s) (g : rhpParseRuns d e t) : rhpParseRuns c e (s + t) := by
  obtain ⟨n, a, he, hb⟩ := h
  obtain ⟨m, b, ge, gb⟩ := g
  exact ⟨n + m, a + b, rhpParseExec_trans he ge, Nat.add_le_add hb gb⟩

theorem rhpParseRuns_one {c d : rhpParseCfg} {a : Nat} (h : rhpParseStep c a d) :
    rhpParseRuns c d 1 := ⟨1, a, rhpParseExec_one h, Nat.le_refl _⟩

/-- The accumulator is a real newly allocated unary word. Generalizing it
makes the proof follow the executable symbol-by-symbol reader. -/
theorem rhpParse_unary_runs (n k : Nat) (tail : List r15HeapWire) (resume : rhpParseResume) :
    rhpParseRuns (.unary (r15HeapWireNat n ++ tail) (rhpUnaryOf k) resume)
      (rhpParseAfter resume (rhpUnaryOf (n + k)) tail).2 (n + 1) := by
  induction n generalizing k with
  | zero =>
    have hs : rhpParseStep (.unary (r15HeapWireNat 0 ++ tail) (rhpUnaryOf k) resume)
        (rhpParseAfter resume (rhpUnaryOf k) tail).1.val
        (rhpParseAfter resume (rhpUnaryOf k) tail).2 := by
      simp only [rhpParseStep, r15HeapWireNat, List.replicate_zero, List.nil_append,
        List.singleton_append, rhpParseNext, Option.map_some]
    simpa only [Nat.zero_add] using rhpParseRuns_one hs
  | succ n ih =>
    have hs : rhpParseStep (.unary (r15HeapWireNat (n + 1) ++ tail) (rhpUnaryOf k) resume) 2
        (.unary (r15HeapWireNat n ++ tail) (rhpUnaryOf (k + 1)) resume) := rfl
    have he := rhpParseRuns_trans (rhpParseRuns_one hs) (ih (k + 1))
    apply rhpParseRuns_mono (by
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he)
    omega

/-- Read exactly the supplied row count, preserving the caller's tail and
accumulating every decoded descriptor in its concrete reverse list. -/
theorem rhpParse_store_runs (H : r15HeapStore) (tail : List r15HeapWire)
    (capacity r : rhpUnary) (acc : rhpStore) :
    rhpParseRuns (.cells (rhpUnaryOf H.length) capacity r (r15HeapWireStore H ++ tail) acc)
      (.cells [] capacity r tail ((rhpStoreOf H).reverse ++ acc)) (r15HeapStore_words H) := by
  induction H generalizing acc with
  | nil => exact ⟨0, 0, .refl _, Nat.le_refl _⟩
  | cons c H ih =>
    cases c with
    | leaf =>
      have hs : rhpParseStep
          (.cells (rhpUnaryOf (.leaf :: H).length) capacity r
            (r15HeapWireStore (.leaf :: H) ++ tail) acc) 3
          (.cells (rhpUnaryOf H.length) capacity r (r15HeapWireStore H ++ tail) (.leaf :: acc)) := rfl
      have he := rhpParseRuns_trans (rhpParseRuns_one hs) (ih (.leaf :: acc))
      apply rhpParseRuns_mono (by
        simpa only [rhpStoreOf, List.map_cons, rhpCellOf, List.reverse_cons,
          List.append_assoc, List.singleton_append] using he)
      simp only [r15HeapStore_words, r15HeapCell_words]; omega
    | stem a =>
      let resume := rhpParseResume.stem capacity r (rhpUnaryOf H.length) acc
      have hs : rhpParseStep
          (.cells (rhpUnaryOf (.stem a :: H).length) capacity r
            (r15HeapWireStore (.stem a :: H) ++ tail) acc) 8
          (.unary (r15HeapWireNat a ++ (r15HeapWireStore H ++ tail)) [] resume) := by
        simp only [rhpParseStep, r15HeapWireStore, r15HeapWireCell, List.cons_append,
          List.append_assoc, List.length_cons, rhpUnaryOf, rhpParseNext, resume, Option.map_some]
        rfl
      have hn := rhpParse_unary_runs a 0 (r15HeapWireStore H ++ tail) resume
      have hn' : rhpParseRuns (.unary (r15HeapWireNat a ++ (r15HeapWireStore H ++ tail)) [] resume)
          (.cells (rhpUnaryOf H.length) capacity r (r15HeapWireStore H ++ tail)
            (.stem (rhpUnaryOf a) :: acc)) (a + 1) := by
        simpa only [Nat.add_zero, rhpUnaryOf_zero, rhpParseAfter, resume] using hn
      have he := rhpParseRuns_trans (rhpParseRuns_trans (rhpParseRuns_one hs) hn')
        (ih (.stem (rhpUnaryOf a) :: acc))
      apply rhpParseRuns_mono (by
        simpa only [rhpStoreOf, List.map_cons, rhpCellOf, List.reverse_cons,
          List.append_assoc, List.singleton_append] using he)
      simp only [r15HeapStore_words, r15HeapCell_words]; omega
    | fork a b =>
      let left := rhpParseResume.forkLeft capacity r (rhpUnaryOf H.length) acc
      let right := rhpParseResume.forkRight capacity r (rhpUnaryOf H.length) acc (rhpUnaryOf a)
      have hs : rhpParseStep
          (.cells (rhpUnaryOf (.fork a b :: H).length) capacity r
            (r15HeapWireStore (.fork a b :: H) ++ tail) acc) 8
          (.unary (r15HeapWireNat a ++ (r15HeapWireNat b ++ (r15HeapWireStore H ++ tail))) [] left) := by
        simp only [rhpParseStep, r15HeapWireStore, r15HeapWireCell, List.cons_append,
          List.append_assoc, List.length_cons, rhpUnaryOf, rhpParseNext, left, Option.map_some]
        rfl
      have hA := rhpParse_unary_runs a 0 (r15HeapWireNat b ++ (r15HeapWireStore H ++ tail)) left
      have hA' : rhpParseRuns
          (.unary (r15HeapWireNat a ++ (r15HeapWireNat b ++ (r15HeapWireStore H ++ tail))) [] left)
          (.unary (r15HeapWireNat b ++ (r15HeapWireStore H ++ tail)) [] right) (a + 1) := by
        simpa only [Nat.add_zero, rhpUnaryOf_zero, rhpParseAfter, left, right] using hA
      have hB := rhpParse_unary_runs b 0 (r15HeapWireStore H ++ tail) right
      have hB' : rhpParseRuns (.unary (r15HeapWireNat b ++ (r15HeapWireStore H ++ tail)) [] right)
          (.cells (rhpUnaryOf H.length) capacity r (r15HeapWireStore H ++ tail)
            (.fork (rhpUnaryOf a) (rhpUnaryOf b) :: acc)) (b + 1) := by
        simpa only [Nat.add_zero, rhpUnaryOf_zero, rhpParseAfter, right] using hB
      have he := rhpParseRuns_trans
        (rhpParseRuns_trans (rhpParseRuns_trans (rhpParseRuns_one hs) hA') hB')
        (ih (.fork (rhpUnaryOf a) (rhpUnaryOf b) :: acc))
      apply rhpParseRuns_mono (by
        simpa only [rhpStoreOf, List.map_cons, rhpCellOf, List.reverse_cons,
          List.append_assoc, List.singleton_append] using he)
      simp only [r15HeapStore_words, r15HeapCell_words]; omega

theorem rhpParse_reverse_runs (H out : rhpStore) (capacity r : rhpUnary) :
    rhpParseRuns (.reverse H out capacity r) (.done (H.reverse ++ out) capacity r) (H.length + 1) := by
  induction H generalizing out with
  | nil => exact rhpParseRuns_one (a := 0) (by rfl)
  | cons c H ih =>
    have hs : rhpParseStep (.reverse (c :: H) out capacity r) 2
        (.reverse H (c :: out) capacity r) := rfl
    have he := rhpParseRuns_trans (rhpParseRuns_one hs) (ih (c :: out))
    apply rhpParseRuns_mono (by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using he)
    simp only [List.length_cons]; omega

def rhpParseBudget (xs : List r15HeapWire) : Nat := 3 * xs.length + 8

/-- An actual paid reader roundtrip for EVERY raw store and root, including
noncanonical descriptors, duplicate cells and out-of-range references. Root
validity/value meaning is separate from faithful raw serialization. -/
theorem rhpParse_graph_runs (H : r15HeapStore) (a : Nat) :
    rhpParseRuns (.start (r15HeapWireGraph H a))
      (.done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a))
      (rhpParseBudget (r15HeapWireGraph H a)) := by
  have h0 : rhpParseStep (.start (r15HeapWireGraph H a)) 8
      (.unary (r15HeapWireGraph H a) [] .capacity) := rfl
  have hN := rhpParse_unary_runs H.length 0 (r15HeapWireNat a ++ r15HeapWireStore H) .capacity
  have hN' : rhpParseRuns (.unary (r15HeapWireGraph H a) [] .capacity)
      (.unary (r15HeapWireNat a ++ r15HeapWireStore H) [] (.root (rhpUnaryOf H.length)))
      (H.length + 1) := by
    simpa only [r15HeapWireGraph, List.append_assoc, Nat.add_zero, rhpUnaryOf_zero,
      rhpParseAfter] using hN
  have hA := rhpParse_unary_runs a 0 (r15HeapWireStore H) (.root (rhpUnaryOf H.length))
  have hA' : rhpParseRuns
      (.unary (r15HeapWireNat a ++ r15HeapWireStore H) [] (.root (rhpUnaryOf H.length)))
      (.cells (rhpUnaryOf H.length) (rhpUnaryOf H.length) (rhpUnaryOf a) (r15HeapWireStore H) [])
      (a + 1) := by
    simpa only [Nat.add_zero, rhpUnaryOf_zero, rhpParseAfter] using hA
  have hH := rhpParse_store_runs H [] (rhpUnaryOf H.length) (rhpUnaryOf a) []
  have hH' : rhpParseRuns
      (.cells (rhpUnaryOf H.length) (rhpUnaryOf H.length) (rhpUnaryOf a) (r15HeapWireStore H) [])
      (.cells [] (rhpUnaryOf H.length) (rhpUnaryOf a) [] (rhpStoreOf H).reverse)
      (r15HeapStore_words H) := by simpa only [List.append_nil] using hH
  have h1 : rhpParseStep
      (.cells [] (rhpUnaryOf H.length) (rhpUnaryOf a) [] (rhpStoreOf H).reverse) 0
      (.reverse (rhpStoreOf H).reverse [] (rhpUnaryOf H.length) (rhpUnaryOf a)) := rfl
  have hR := rhpParse_reverse_runs (rhpStoreOf H).reverse [] (rhpUnaryOf H.length) (rhpUnaryOf a)
  have hp := rhpParseRuns_trans (rhpParseRuns_trans
    (rhpParseRuns_trans (rhpParseRuns_trans (rhpParseRuns_trans
      (rhpParseRuns_one h0) hN') hA') hH') (rhpParseRuns_one h1)) hR
  apply rhpParseRuns_mono (by simpa only [List.reverse_reverse, List.append_nil] using hp)
  simp only [rhpParseBudget, r15HeapWireGraph_length, List.length_reverse, rhpStoreOf, List.length_map]
  omega


/-- Exact execution observer. Its clock/allocation sums are mathematical
observations, not arithmetic operations granted to the reader machine. -/
def rhpParseRunFor : Nat → rhpParseCfg → Nat × rhpParseCfg
  | 0, c => (0, c)
  | n + 1, c => match (rhpParseNext c).map (fun q => (q.1.val, q.2)) with
    | none => (0, c)
    | some (allocated, d) =>
        let next := rhpParseRunFor n d
        (allocated + next.1, next.2)

theorem rhpParseExec_runFor {c d : rhpParseCfg} {steps allocated : Nat}
    (h : rhpParseExec c steps allocated d) : rhpParseRunFor steps c = (allocated, d) := by
  induction h with
  | refl => rfl
  | cons hs ht ih =>
    unfold rhpParseStep at hs
    simp only [rhpParseRunFor, hs, ih]

theorem rhpParseExec_chronological {c d : rhpParseCfg} {steps allocated : Nat}
    (h : rhpParseExec c steps allocated d) :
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


def rhpParseInitial (xs : List r15HeapWire) : Nat := 2 * xs.length + 64

/-- The exact wire is consumed by a real reader execution; the same path
supplies its chronological allocation/peak and deterministic-runner equation. -/
theorem rhpParse_graph_resources (H : r15HeapStore) (a : Nat) :
    ∃ steps allocated es,
      rhpParseExec (.start (r15HeapWireGraph H a)) steps allocated
        (.done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a)) ∧
      rhpParseRunFor steps (.start (r15HeapWireGraph H a)) =
        (allocated, .done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a)) ∧
      steps ≤ rhpParseBudget (r15HeapWireGraph H a) ∧
      allocated ≤ 8 * rhpParseBudget (r15HeapWireGraph H a) ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpParseInitial (r15HeapWireGraph H a)) es ∧
      r15HeapTrace_peak (rhpParseInitial (r15HeapWireGraph H a)) es =
        rhpParseInitial (r15HeapWireGraph H a) + allocated := by
  obtain ⟨steps, allocated, hp, hb⟩ := rhpParse_graph_runs H a
  have hA := Nat.le_trans (rhpParseExec_allocation hp) (Nat.mul_le_mul_left 8 hb)
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpParseExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpParseInitial (r15HeapWireGraph H a))
  exact ⟨steps, allocated, es, hp, rhpParseExec_runFor hp, hb, hA, hn, hsum, hv, hpeak⟩

/-- A missing first header fails after its actual allocated entry frame. -/
theorem rhpParse_empty_failure : rhpParseExec (.start []) 2 8 .failed := by
  have h0 : rhpParseStep (.start []) 8 (.unary [] [] .capacity) := rfl
  have h1 : rhpParseStep (.unary [] [] .capacity) 0 .failed := rfl
  exact .cons h0 (.cons h1 (.refl _))

/-- A malformed header is an explicit spent path, not an uncharged None. -/
theorem rhpParse_bad_header (xs : List r15HeapWire) :
    rhpParseExec (.start (.leafTag :: xs)) 2 8 .failed := by
  have h0 : rhpParseStep (.start (.leafTag :: xs)) 8 (.unary (.leafTag :: xs) [] .capacity) := rfl
  have h1 : rhpParseStep (.unary (.leafTag :: xs) [] .capacity) 0 .failed := rfl
  exact .cons h0 (.cons h1 (.refl _))

/-- A truncated stem field after successful header parsing retains all its
spent unary/header/descriptor continuation allocation. -/
theorem rhpParse_truncated_stem :
    rhpParseExec (.start [.one, .zero, .zero, .stemTag]) 6 34 .failed := by
  have h0 : rhpParseStep (.start [.one, .zero, .zero, .stemTag]) 8
      (.unary [.one, .zero, .zero, .stemTag] [] .capacity) := rfl
  have h1 : rhpParseStep (.unary [.one, .zero, .zero, .stemTag] [] .capacity) 2
      (.unary [.zero, .zero, .stemTag] [()] .capacity) := rfl
  have h2 : rhpParseStep (.unary [.zero, .zero, .stemTag] [()] .capacity) 8
      (.unary [.zero, .stemTag] [] (.root [()])) := rfl
  have h3 : rhpParseStep (.unary [.zero, .stemTag] [] (.root [()])) 8
      (.cells [()] [()] [] [.stemTag] []) := rfl
  have h4 : rhpParseStep (.cells [()] [()] [] [.stemTag] []) 8
      (.unary [] [] (.stem [()] [] [] [])) := rfl
  have h5 : rhpParseStep (.unary [] [] (.stem [()] [] [] [])) 0 .failed := rfl
  exact .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.refl _))))))

end Tree
end TreeCalculus
