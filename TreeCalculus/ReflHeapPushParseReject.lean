/-
# Exact rejection by the elementary reader

A failed specification parse excludes every complete serialization. Follow
the real reader through each unary field and row, carrying that exclusion
on the unconsumed suffix. Determinism then identifies the terminal state
of the very execution used to bound work and allocation.
-/
import TreeCalculus.ReflHeapPushParseRefine

namespace TreeCalculus.Tree

private def rhpRejects (c : rhpParseCfg) : Prop :=
  ∃ t a, rhpParseExec c t a .failed

private theorem rhpReject_step {c d : rhpParseCfg} {a : Nat}
    (h : rhpParseStep c a d) (rest : rhpRejects d) : rhpRejects c := by
  obtain ⟨t, b, hp⟩ := rest
  exact ⟨t + 1, a + b, .cons h hp⟩

private theorem rhpReject_now {c : rhpParseCfg}
    (h : rhpParseStep c 0 .failed) : rhpRejects c :=
  ⟨1, 0, rhpParseExec_one h⟩

/-- Either a malformed unary field fails immediately, or its actual
terminator supplies a suffix on which rejection is already known. -/
private theorem rhpReject_unary (xs : List r15HeapWire) (r : rhpParseResume) (k : Nat)
    (bad : ∀ n tail, xs = r15HeapWireNat n ++ tail →
      rhpRejects (rhpParseAfter r (rhpUnaryOf (n+k)) tail).2) :
    rhpRejects (.unary xs (rhpUnaryOf k) r) := by
  induction xs generalizing k with
  | nil => exact rhpReject_now rfl
  | cons x xs ih =>
    cases x with
    | zero =>
      have h := bad 0 xs rfl
      rw [Nat.zero_add] at h
      exact rhpReject_step (a := (rhpParseAfter r (rhpUnaryOf k) xs).1.val) rfl h
    | one =>
      refine rhpReject_step (a := 2) (d := .unary xs (rhpUnaryOf (k+1)) r) rfl ?_
      apply ih (k+1)
      intro n tail he
      have h := bad (n+1) tail (by rw [he]; rfl)
      rwa [show n+1+k = n+(k+1) by omega] at h
    | leafTag => exact rhpReject_now rfl
    | stemTag => exact rhpReject_now rfl
    | forkTag => exact rhpReject_now rfl

private theorem rhpReject_rows (n : Nat) (cap root : rhpUnary)
    (xs : List r15HeapWire) (acc : rhpStore)
    (bad : ∀ H : r15HeapStore, H.length = n → xs ≠ r15HeapWireStore H) :
    rhpRejects (.cells (rhpUnaryOf n) cap root xs acc) := by
  induction n generalizing xs acc with
  | zero =>
    cases xs with
    | nil => exact False.elim (bad [] rfl rfl)
    | cons => exact rhpReject_now rfl
  | succ n ih =>
    have next (c : r15HeapCell) (tail : List r15HeapWire)
        (h : xs = r15HeapWireCell c ++ tail) :
        rhpRejects (.cells (rhpUnaryOf n) cap root tail (rhpCellOf c :: acc)) := by
      apply ih
      intro H hlen he
      exact bad (c :: H) (by simp [hlen]) (by rw [h, he]; rfl)
    cases xs with
    | nil => exact rhpReject_now rfl
    | cons x xs =>
      cases x with
      | one => exact rhpReject_now rfl
      | zero => exact rhpReject_now rfl
      | leafTag => exact rhpReject_step (a := 3) rfl (next .leaf xs rfl)
      | stemTag =>
        refine rhpReject_step (a := 8)
          (d := .unary xs [] (.stem cap root (rhpUnaryOf n) acc)) rfl ?_
        apply rhpReject_unary xs _ 0
        intro a tail ha
        exact next (.stem a) tail (by rw [ha]; rfl)
      | forkTag =>
        refine rhpReject_step (a := 8)
          (d := .unary xs [] (.forkLeft cap root (rhpUnaryOf n) acc)) rfl ?_
        apply rhpReject_unary xs _ 0
        intro a rest ha
        apply rhpReject_unary rest (.forkRight cap root (rhpUnaryOf n) acc (rhpUnaryOf a)) 0
        intro b tail hb
        exact next (.fork a b) tail (by
          rw [ha, hb]
          simp only [r15HeapWireCell, List.cons_append, List.append_assoc])

theorem rhpParse_spec_failure {xs : List r15HeapWire} (h : r15HeapReadWireGraph xs = none) :
    ∃ t a, rhpParseExec (.start xs) t a .failed := by
  refine rhpReject_step (a := 8) (d := .unary xs [] .capacity) rfl ?_
  apply rhpReject_unary xs .capacity 0
  intro n rest hn
  apply rhpReject_unary rest (.root (rhpUnaryOf n)) 0
  intro a tail ha
  apply rhpReject_rows n (rhpUnaryOf n) (rhpUnaryOf a) tail []
  intro H hlen he
  have hs := (rhpReadWireGraph_iff xs H a).mpr (by
    rw [hn, ha, he]
    simp only [r15HeapWireGraph, hlen, List.append_assoc])
  rw [h] at hs
  cases hs

private theorem rhpTerminal_stops {c : rhpParseCfg} (h : rhpParseTerminal c) :
    rhpParseNext c = none := by
  cases c <;> simp_all [rhpParseTerminal, rhpParseNext]

/-- Deterministic terminal paths agree on the endpoint and both counters. -/
theorem rhpParse_terminal_unique {c d e : rhpParseCfg} {t a u b : Nat}
    (p : rhpParseExec c t a d) (hd : rhpParseTerminal d)
    (q : rhpParseExec c u b e) (he : rhpParseTerminal e) :
    d = e ∧ t = u ∧ a = b := by
  induction p generalizing u b with
  | refl =>
    cases q with
    | refl => exact ⟨rfl, rfl, rfl⟩
    | cons hs _ => simp [rhpParseStep, rhpTerminal_stops hd] at hs
  | cons hs _ ih =>
    cases q with
    | refl => simp [rhpParseStep, rhpTerminal_stops he] at hs
    | cons hq rest =>
      unfold rhpParseStep at hs hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hq))
      obtain ⟨hd', ht, ha⟩ := ih hd rest
      exact ⟨hd', by omega, by omega⟩

/-- The specification picks the exact terminal result of the paid run,
including all malformed inputs. Addresses are decoded without validation. -/
def rhpParseExpected (xs : List r15HeapWire) : rhpParseCfg :=
  match r15HeapReadWireGraph xs with
  | none => .failed
  | some (H, a) => .done (rhpStoreOf H) (rhpUnaryOf H.length) (rhpUnaryOf a)

theorem rhpParse_terminal_eq {xs : List r15HeapWire} {d : rhpParseCfg} {t a : Nat}
    (p : rhpParseExec (.start xs) t a d) (hd : rhpParseTerminal d) :
    d = rhpParseExpected xs := by
  unfold rhpParseExpected
  cases h : r15HeapReadWireGraph xs with
  | none =>
    obtain ⟨_, _, q⟩ := rhpParse_spec_failure h
    exact (rhpParse_terminal_unique p hd q trivial).1
  | some v =>
    obtain ⟨H, root⟩ := v
    obtain ⟨_, _, q, _⟩ := rhpParse_spec_success h
    exact (rhpParse_terminal_unique p hd q trivial).1

theorem rhpParse_reject_iff (xs : List r15HeapWire) :
    (∃ t a, rhpParseExec (.start xs) t a .failed) ↔ r15HeapReadWireGraph xs = none := by
  refine ⟨?_, rhpParse_spec_failure⟩
  rintro ⟨t, a, p⟩
  have he := rhpParse_terminal_eq p trivial
  unfold rhpParseExpected at he
  cases h : r15HeapReadWireGraph xs with
  | none => rfl
  | some v => obtain ⟨_, _⟩ := v; rw [h] at he; cases he

theorem rhpParse_exact_resources (xs : List r15HeapWire) :
    ∃ t a, ∃ es : r15HeapTrace,
      rhpParseExec (.start xs) t a (rhpParseExpected xs) ∧
      rhpParseRunFor t (.start xs) = (a, rhpParseExpected xs) ∧
      t ≤ 4 * xs.length + 4 ∧ a ≤ 8 * t ∧ es.length = t ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = a ∧
      r15HeapTrace_valid (rhpParseInitial xs) es ∧
      r15HeapTrace_peak (rhpParseInitial xs) es = rhpParseInitial xs + a := by
  obtain ⟨d, t, a, es, p, hd, hrun, ht, _, hlen, hsum, hv, hp⟩ := rhpParse_raw_resources xs
  have he := rhpParse_terminal_eq p hd
  subst d
  exact ⟨t, a, es, p, hrun, ht, rhpParseExec_allocation p, hlen, hsum, hv, hp⟩

end TreeCalculus.Tree
