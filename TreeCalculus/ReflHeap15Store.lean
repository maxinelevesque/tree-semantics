/-
# Stable addressed constructor storage with a linear interning allocator

Addresses are allocation indices, independent of list position. New cells
refer only to smaller addresses. Expansion is a specification, not an operation
used by the allocator or evaluator. Raw stores may contain distinct addresses
with identical expansions. The allocator scans whole constructor descriptors;
it never assumes that equal-looking raw input roots have the same address.

Not proved here. Conversion of arbitrary graphs and a global evaluator
polynomial are separate obligations.
The explicit charges use unary addresses and a persistent linked list model;
they are not measurements of Lean's runtime or an external reducer.
-/
import TreeCalculus.ReflHeap15Resource

namespace TreeCalculus
namespace Tree

abbrev r15HeapAddr := Nat

inductive r15HeapCell where
  | leaf
  | stem : r15HeapAddr → r15HeapCell
  | fork : r15HeapAddr → r15HeapAddr → r15HeapCell
  deriving DecidableEq, Repr

abbrev r15HeapStore := List r15HeapCell
abbrev r15HeapRoot := r15HeapStore × r15HeapAddr

def r15HeapCell_valid (capacity : Nat) : r15HeapCell → Bool
  | .leaf => true
  | .stem a => decide (a < capacity)
  | .fork a b => decide (a < capacity) && decide (b < capacity)

def r15HeapCell_words : r15HeapCell → Nat
  | .leaf => 1
  | .stem a => a + 2
  | .fork a b => a + b + 3

/-- Linked-list reads charge traversal, list length, and unary address equality.
The empty-store check is charged even on an invalid address. -/
def r15HeapRead : r15HeapStore → r15HeapAddr → Option r15HeapCell × Nat
  | [], _ => (none, 1)
  | c :: H, a =>
      if a = H.length then (some c, H.length + a + 3)
      else let q := r15HeapRead H a
           (q.1, H.length + a + 3 + q.2)

def r15HeapLookup (H : r15HeapStore) (a : r15HeapAddr) : Option r15HeapCell :=
  (r15HeapRead H a).1

def r15HeapCell_value (ρ : r15HeapAddr → Option Tree) : r15HeapCell → Option Tree
  | .leaf => some .leaf
  | .stem a => (ρ a).map Tree.stem
  | .fork a b => do return .fork (← ρ a) (← ρ b)

/-- Children are always expanded in the strictly older store. Thus even raw
malformed stores cannot cause cyclic expansion to recurse forever. -/
def r15HeapExpand : r15HeapStore → r15HeapAddr → Option Tree
  | [], _ => none
  | c :: H, a => if a = H.length then r15HeapCell_value (r15HeapExpand H) c
      else r15HeapExpand H a

def r15HeapOK : r15HeapStore → Prop
  | [] => True
  | c :: H => r15HeapOK H ∧ r15HeapCell_valid H.length c = true

/-- This is an invariant to prove, not a property of arbitrary addressed heaps. -/
def r15HeapCanonical (H : r15HeapStore) : Prop :=
  ∀ a b t, r15HeapExpand H a = some t → r15HeapExpand H b = some t → a = b

theorem r15HeapLookup_old (H : r15HeapStore) (c : r15HeapCell) {a : Nat}
    (ha : a < H.length) : r15HeapLookup (c :: H) a = r15HeapLookup H a := by
  simp [r15HeapLookup, r15HeapRead, Nat.ne_of_lt ha]

theorem r15HeapExpand_old (H : r15HeapStore) (c : r15HeapCell) {a : Nat}
    (ha : a < H.length) : r15HeapExpand (c :: H) a = r15HeapExpand H a := by
  simp only [r15HeapExpand, ite_eq_right (Nat.ne_of_lt ha)]

theorem r15HeapLookup_new (H : r15HeapStore) (c : r15HeapCell) :
    r15HeapLookup (c :: H) H.length = some c := by
  simp [r15HeapLookup, r15HeapRead]

theorem r15HeapExpand_new (H : r15HeapStore) (c : r15HeapCell) :
    r15HeapExpand (c :: H) H.length = r15HeapCell_value (r15HeapExpand H) c := by
  simp [r15HeapExpand]

theorem r15HeapLookup_invalid (H : r15HeapStore) (a : Nat) (ha : H.length ≤ a) :
    r15HeapLookup H a = none := by
  induction H with
  | nil => rfl
  | cons c H ih =>
    have hn : a ≠ H.length := by simp only [List.length_cons] at ha; omega
    have hl : H.length ≤ a := by simp only [List.length_cons] at ha; omega
    simpa [r15HeapLookup, r15HeapRead, hn] using ih hl

theorem r15HeapExpand_invalid (H : r15HeapStore) (a : Nat) (ha : H.length ≤ a) :
    r15HeapExpand H a = none := by
  induction H with
  | nil => rfl
  | cons c H ih =>
    have hn : a ≠ H.length := by simp only [List.length_cons] at ha; omega
    have hl : H.length ≤ a := by simp only [List.length_cons] at ha; omega
    simpa only [r15HeapExpand, ite_eq_right hn] using ih hl

theorem r15HeapExpand_total (H : r15HeapStore) (hH : r15HeapOK H)
    (a : Nat) (ha : a < H.length) : ∃ t, r15HeapExpand H a = some t := by
  induction H generalizing a with
  | nil => simp at ha
  | cons c H ih =>
    obtain ⟨hH, hc⟩ := hH
    by_cases he : a = H.length
    · subst a
      rw [r15HeapExpand_new]
      cases c with
      | leaf => exact ⟨.leaf, rfl⟩
      | stem u =>
        have hu : u < H.length := by simpa [r15HeapCell_valid] using hc
        obtain ⟨t, ht⟩ := ih hH u hu
        exact ⟨.stem t, by simp [r15HeapCell_value, ht]⟩
      | fork u v =>
        have huv : u < H.length ∧ v < H.length := by
          simpa [r15HeapCell_valid] using hc
        obtain ⟨t, ht⟩ := ih hH u huv.1
        obtain ⟨s, hs⟩ := ih hH v huv.2
        exact ⟨.fork t s, by simp [r15HeapCell_value, ht, hs]⟩
    · have hl : a < H.length := by simp only [List.length_cons] at ha; omega
      simpa only [r15HeapExpand, ite_eq_right he] using ih hH a hl

theorem r15HeapCell_valid_mono {n m : Nat} (hn : n ≤ m) (c : r15HeapCell)
    (hc : r15HeapCell_valid n c = true) : r15HeapCell_valid m c = true := by
  cases c with
  | leaf => rfl
  | stem a =>
    have ha : a < n := by simpa only [r15HeapCell_valid, decide_eq_true_eq] using hc
    simpa only [r15HeapCell_valid, decide_eq_true_eq] using Nat.lt_of_lt_of_le ha hn
  | fork a b =>
    have hab : a < n ∧ b < n := by
      simpa only [r15HeapCell_valid, Bool.and_eq_true, decide_eq_true_eq] using hc
    simpa only [r15HeapCell_valid, Bool.and_eq_true, decide_eq_true_eq] using
      And.intro (Nat.lt_of_lt_of_le hab.1 hn) (Nat.lt_of_lt_of_le hab.2 hn)

theorem r15HeapCell_value_congr {ρ σ : Nat → Option Tree} {n : Nat}
    (c : r15HeapCell) (hc : r15HeapCell_valid n c = true)
    (h : ∀ a, a < n → ρ a = σ a) : r15HeapCell_value ρ c = r15HeapCell_value σ c := by
  cases c with
  | leaf => rfl
  | stem a =>
    have ha : a < n := by simpa [r15HeapCell_valid] using hc
    simp only [r15HeapCell_value, h a ha]
  | fork a b =>
    have hab : a < n ∧ b < n := by simpa [r15HeapCell_valid] using hc
    simp only [r15HeapCell_value, h a hab.1, h b hab.2]

/-- Looking up a valid cell and interpreting its children in the *whole*
store agrees with prefix expansion; old meanings survive later allocation. -/
theorem r15HeapExpand_lookup {H : r15HeapStore} (hH : r15HeapOK H)
    {a : Nat} {c : r15HeapCell} (h : r15HeapLookup H a = some c) :
    r15HeapCell_valid H.length c = true ∧
    r15HeapExpand H a = r15HeapCell_value (r15HeapExpand H) c := by
  induction H generalizing a with
  | nil => simp [r15HeapLookup, r15HeapRead] at h
  | cons d H ih =>
    obtain ⟨hH, hd⟩ := hH
    by_cases he : a = H.length
    · subst a
      have ed : d = c := by simpa [r15HeapLookup, r15HeapRead] using h
      subst c
      refine ⟨r15HeapCell_valid_mono (by simp) d hd, ?_⟩
      rw [r15HeapExpand_new]
      exact r15HeapCell_value_congr d hd
        (fun a ha => (r15HeapExpand_old H d ha).symm)
    · have hl : r15HeapLookup H a = some c := by
        simpa [r15HeapLookup, r15HeapRead, he] using h
      obtain ⟨hc, hv⟩ := ih hH hl
      refine ⟨r15HeapCell_valid_mono (by simp) c hc, ?_⟩
      rw [r15HeapExpand, ite_eq_right he, hv]
      exact r15HeapCell_value_congr c hc
        (fun a ha => (r15HeapExpand_old H d ha).symm)

theorem r15HeapLookup_total (H : r15HeapStore) (a : Nat) (ha : a < H.length) :
    ∃ c, r15HeapLookup H a = some c := by
  induction H with
  | nil => simp at ha
  | cons c H ih =>
    by_cases he : a = H.length
    · subst a; exact ⟨c, r15HeapLookup_new H c⟩
    · have hl : a < H.length := by simp only [List.length_cons] at ha; omega
      obtain ⟨d, hd⟩ := ih hl
      exact ⟨d, (r15HeapLookup_old H c hl).trans hd⟩

theorem r15HeapExpand_address {H : r15HeapStore} {a : Nat} {t : Tree}
    (h : r15HeapExpand H a = some t) : a < H.length := by
  by_cases ha : a < H.length
  · exact ha
  · have hn : H.length ≤ a := Nat.le_of_not_gt ha
    rw [r15HeapExpand_invalid H a hn] at h
    cases h

/-- The scan returns an allocation address, never a position in the reversed
list. Both descriptor equality and returning/copying a unary address are paid. -/
def r15HeapFindCell : r15HeapStore → r15HeapCell → Option r15HeapAddr × Nat
  | [], _ => (none, 1)
  | d :: H, c =>
      let cost := r15HeapCell_words c + r15HeapCell_words d + H.length + 3
      if c = d then (some H.length, cost)
      else let q := r15HeapFindCell H c
           (q.1, cost + q.2)

theorem r15HeapFindCell_sound {H : r15HeapStore} {c : r15HeapCell} {a : Nat}
    (h : (r15HeapFindCell H c).1 = some a) :
    a < H.length ∧ r15HeapLookup H a = some c := by
  induction H with
  | nil => simp [r15HeapFindCell] at h
  | cons d H ih =>
    by_cases he : c = d
    · subst d
      have ea : H.length = a := by simpa [r15HeapFindCell] using h
      subst a
      exact ⟨by simp, r15HeapLookup_new H c⟩
    · have h' : (r15HeapFindCell H c).1 = some a := by
        simpa [r15HeapFindCell, he] using h
      obtain ⟨ha, hl⟩ := ih h'
      exact ⟨by simp only [List.length_cons]; omega,
        (r15HeapLookup_old H d ha).trans hl⟩

theorem r15HeapFindCell_complete {H : r15HeapStore} {c : r15HeapCell} {a : Nat}
    (h : r15HeapLookup H a = some c) : ∃ b, (r15HeapFindCell H c).1 = some b := by
  induction H with
  | nil => simp [r15HeapLookup, r15HeapRead] at h
  | cons d H ih =>
    by_cases he : c = d
    · exact ⟨H.length, by simp [r15HeapFindCell, he]⟩
    · have hne : a ≠ H.length := by
        intro ha
        subst a
        have hd : d = c := by simpa [r15HeapLookup, r15HeapRead] using h
        exact he hd.symm
      have hl : r15HeapLookup H a = some c := by
        simpa [r15HeapLookup, r15HeapRead, hne] using h
      obtain ⟨b, hb⟩ := ih hl
      exact ⟨b, by simpa [r15HeapFindCell, he] using hb⟩

structure r15HeapInternResult where
  root : r15HeapAddr
  store : r15HeapStore
  steps : Nat
  allocated : Nat
  deriving DecidableEq, Repr

/-- Invalid references are rejected before interning. A fresh allocation is
the next index; matching a descriptor retains the old store and old root. -/
def r15HeapIntern (H : r15HeapStore) (c : r15HeapCell) : Option r15HeapInternResult :=
  if r15HeapCell_valid H.length c then
    let q := r15HeapFindCell H c
    match q.1 with
    | some a => some ⟨a, H, H.length + r15HeapCell_words c + 2 + q.2, 0⟩
    | none => some ⟨H.length, c :: H,
        H.length + 2 * r15HeapCell_words c + 4 + q.2, 1⟩
  else none

/-- Expose the actual allocator branch after reducing its local scan binding.
This is a theorem about the executable result, not an assumed invariant. -/
theorem r15HeapIntern_cases {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (hq : r15HeapIntern H c = some q) :
    r15HeapCell_valid H.length c = true ∧
      ((∃ a, (r15HeapFindCell H c).1 = some a ∧
        q = ⟨a, H, H.length + r15HeapCell_words c + 2 + (r15HeapFindCell H c).2, 0⟩) ∨
       ((r15HeapFindCell H c).1 = none ∧
        q = ⟨H.length, c :: H,
          H.length + 2 * r15HeapCell_words c + 4 + (r15HeapFindCell H c).2, 1⟩)) := by
  unfold r15HeapIntern at hq
  by_cases hc : r15HeapCell_valid H.length c = true
  · rw [ite_eq_left hc] at hq
    dsimp only at hq
    cases hf : (r15HeapFindCell H c).1 with
    | none =>
      simp only [hf] at hq
      exact ⟨hc, Or.inr ⟨rfl, (Option.some.inj hq).symm⟩⟩
    | some a =>
      simp only [hf] at hq
      exact ⟨hc, Or.inl ⟨a, rfl, (Option.some.inj hq).symm⟩⟩
  · rw [ite_eq_right hc] at hq
    cases hq

theorem r15HeapIntern_OK {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (hH : r15HeapOK H) (hq : r15HeapIntern H c = some q) :
    r15HeapOK q.store ∧ q.root < q.store.length := by
  obtain ⟨hc, hcases⟩ := r15HeapIntern_cases hq
  rcases hcases with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hH, (r15HeapFindCell_sound ha).1⟩
  · exact ⟨⟨hH, hc⟩, by simp⟩

theorem r15HeapIntern_deterministic {H : r15HeapStore} {c : r15HeapCell}
    {q q' : r15HeapInternResult} (h : r15HeapIntern H c = some q)
    (h' : r15HeapIntern H c = some q') : q = q' := Option.some.inj (h.symm.trans h')

/-- Every successful allocation preserves all old expansions and implements
exactly the requested constructor, including an interning hit. -/
theorem r15HeapIntern_expansion {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (hH : r15HeapOK H) (hq : r15HeapIntern H c = some q) :
    (∀ a, a < H.length → r15HeapExpand q.store a = r15HeapExpand H a) ∧
    r15HeapExpand q.store q.root = r15HeapCell_value (r15HeapExpand H) c ∧
    q.store.length = H.length + q.allocated ∧ q.allocated ≤ 1 := by
  obtain ⟨_, hcases⟩ := r15HeapIntern_cases hq
  rcases hcases with ⟨a, ha, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨fun _ _ => rfl,
      (r15HeapExpand_lookup hH (r15HeapFindCell_sound ha).2).2, by simp,
      by change (0 : Nat) ≤ 1; exact Nat.zero_le 1⟩
  · exact ⟨fun a ha => r15HeapExpand_old H c ha,
      r15HeapExpand_new H c, by simp,
      by change (1 : Nat) ≤ 1; exact Nat.le_refl 1⟩

theorem r15HeapIntern_exists (H : r15HeapStore) (c : r15HeapCell)
    (hc : r15HeapCell_valid H.length c = true) : ∃ q, r15HeapIntern H c = some q := by
  unfold r15HeapIntern
  rw [ite_eq_left hc]
  dsimp only
  cases he : (r15HeapFindCell H c).1 with
  | none => exact ⟨_, rfl⟩
  | some a => exact ⟨_, rfl⟩

theorem r15HeapCell_value_leaf (ρ : Nat → Option Tree) (c : r15HeapCell) :
    r15HeapCell_value ρ c = some .leaf ↔ c = .leaf := by
  cases c <;> simp [r15HeapCell_value, Option.map_eq_some_iff, Option.bind_eq_some_iff]

theorem r15HeapCell_value_stem (ρ : Nat → Option Tree) (c : r15HeapCell) (t : Tree) :
    r15HeapCell_value ρ c = some (.stem t) ↔
      ∃ a, c = .stem a ∧ ρ a = some t := by
  cases c <;> simp [r15HeapCell_value, Option.map_eq_some_iff, Option.bind_eq_some_iff]

theorem r15HeapCell_value_fork (ρ : Nat → Option Tree) (c : r15HeapCell) (t s : Tree) :
    r15HeapCell_value ρ c = some (.fork t s) ↔
      ∃ a b, c = .fork a b ∧ ρ a = some t ∧ ρ b = some s := by
  cases c <;> simp [r15HeapCell_value, Option.map_eq_some_iff, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ht, hs⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, ht, hs⟩
  · rintro ⟨a, b, ⟨rfl, rfl⟩, ht, hs⟩
    exact ⟨ht, hs⟩

theorem r15HeapCell_value_injective {H : r15HeapStore} (hH : r15HeapCanonical H)
    {c d : r15HeapCell} {t : Tree}
    (hc : r15HeapCell_value (r15HeapExpand H) c = some t)
    (hd : r15HeapCell_value (r15HeapExpand H) d = some t) : c = d := by
  cases t with
  | leaf =>
    exact ((r15HeapCell_value_leaf _ _).1 hc).trans
      ((r15HeapCell_value_leaf _ _).1 hd).symm
  | stem t =>
    obtain ⟨a, rfl, ha⟩ := (r15HeapCell_value_stem _ _ _).1 hc
    obtain ⟨b, rfl, hb⟩ := (r15HeapCell_value_stem _ _ _).1 hd
    exact congrArg r15HeapCell.stem (hH a b t ha hb)
  | fork t s =>
    obtain ⟨a, b, rfl, ha, hb⟩ := (r15HeapCell_value_fork _ _ _ _).1 hc
    obtain ⟨u, v, rfl, hu, hv⟩ := (r15HeapCell_value_fork _ _ _ _).1 hd
    rw [hH a u t ha hu, hH b v s hb hv]

theorem r15HeapCanonical_fresh {H : r15HeapStore} {c : r15HeapCell}
    (hH : r15HeapOK H) (hcan : r15HeapCanonical H)
    (hfresh : (r15HeapFindCell H c).1 = none) : r15HeapCanonical (c :: H) := by
  have hdistinct : ∀ b t, b < H.length →
      r15HeapExpand (c :: H) H.length = some t →
      r15HeapExpand (c :: H) b = some t → False := by
    intro b t hb hn ho
    have hc : r15HeapCell_value (r15HeapExpand H) c = some t := by
      simpa only [r15HeapExpand_new] using hn
    have hold : r15HeapExpand H b = some t := by
      simpa only [r15HeapExpand_old H c hb] using ho
    obtain ⟨d, hd⟩ := r15HeapLookup_total H b hb
    have hv := (r15HeapExpand_lookup hH hd).2
    have e : c = d := r15HeapCell_value_injective hcan hc (hv.symm.trans hold)
    subst d
    obtain ⟨q, hq⟩ := r15HeapFindCell_complete hd
    rw [hfresh] at hq
    cases hq
  intro a b t ha hb
  have hla := r15HeapExpand_address ha
  have hlb := r15HeapExpand_address hb
  change a < H.length + 1 at hla
  change b < H.length + 1 at hlb
  have hla' : a ≤ H.length := Nat.le_of_lt_succ hla
  have hlb' : b ≤ H.length := Nat.le_of_lt_succ hlb
  by_cases hea : a = H.length
  · subst a
    by_cases heb : b = H.length
    · exact heb.symm
    · exact (hdistinct b t (Nat.lt_of_le_of_ne hlb' heb) ha hb).elim
  · by_cases heb : b = H.length
    · subst b
      exact (hdistinct a t (Nat.lt_of_le_of_ne hla' hea) hb ha).elim
    · exact hcan a b t
        (by simpa only [r15HeapExpand_old H c (Nat.lt_of_le_of_ne hla' hea)] using ha)
        (by simpa only [r15HeapExpand_old H c (Nat.lt_of_le_of_ne hlb' heb)] using hb)

/-- Canonical address equality is derived for the actual allocator, rather
than assumed for raw heaps. -/
theorem r15HeapIntern_canonical {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (hH : r15HeapOK H) (hcan : r15HeapCanonical H)
    (hq : r15HeapIntern H c = some q) : r15HeapCanonical q.store := by
  obtain ⟨_, hcases⟩ := r15HeapIntern_cases hq
  rcases hcases with ⟨_, _, rfl⟩ | ⟨hn, rfl⟩
  · exact hcan
  · exact r15HeapCanonical_fresh hH hcan hn

theorem r15Heap_empty_canonical : r15HeapCanonical [] := by
  intro a b t h
  cases h

theorem r15HeapCell_words_bound {N : Nat} {c : r15HeapCell}
    (hc : r15HeapCell_valid N c = true) : r15HeapCell_words c ≤ 2 * N + 3 := by
  cases c with
  | leaf => change 1 ≤ 2 * N + 3; omega
  | stem a =>
    have ha : a < N := by simpa only [r15HeapCell_valid, decide_eq_true_eq] using hc
    change a + 2 ≤ 2 * N + 3
    exact Nat.add_le_add
      (Nat.le_trans (Nat.le_of_lt ha) (Nat.le_mul_of_pos_left N (by decide : 0 < 2)))
      (by decide : 2 ≤ 3)
  | fork a b =>
    have hab : a < N ∧ b < N := by
      simpa only [r15HeapCell_valid, Bool.and_eq_true, decide_eq_true_eq] using hc
    change a + b + 3 ≤ 2 * N + 3
    have hsum : a + b ≤ 2 * N := by
      simpa only [Nat.two_mul] using
        Nat.add_le_add (Nat.le_of_lt hab.1) (Nat.le_of_lt hab.2)
    exact Nat.add_le_add_right hsum 3

/-- Even invalid reads have a finite charged polynomial bound. -/
theorem r15HeapRead_steps (H : r15HeapStore) (a : Nat) :
    (r15HeapRead H a).2 ≤ (H.length + 1) * (H.length + a + 3) := by
  induction H with
  | nil => simp [r15HeapRead] <;> omega
  | cons c H ih =>
    simp only [r15HeapRead]
    split
    · simp only [List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_one,
        Nat.one_mul]
      omega
    · simp only [List.length_cons, Nat.add_mul, Nat.mul_add, Nat.mul_one,
        Nat.one_mul] at ih ⊢
      omega

theorem r15HeapFindCell_steps (H : r15HeapStore) (hH : r15HeapOK H)
    (c : r15HeapCell) : (r15HeapFindCell H c).2 ≤
      (H.length + 1) * (r15HeapCell_words c + 3 * H.length + 6) := by
  induction H with
  | nil => simp [r15HeapFindCell] <;> omega
  | cons d H ih =>
    obtain ⟨hH, hd⟩ := hH
    have hw := r15HeapCell_words_bound hd
    have hi := ih hH
    simp only [r15HeapFindCell]
    split <;> simp only [List.length_cons, Nat.add_mul, Nat.mul_add,
      Nat.mul_one, Nat.one_mul] at hi ⊢ <;> omega

/-- A deliberately generous bound for the actual linear scan, unary equality,
reference validation, address construction, and cell storage charge. -/
theorem r15HeapIntern_steps {H : r15HeapStore} {c : r15HeapCell}
    {q : r15HeapInternResult} (hH : r15HeapOK H)
    (hq : r15HeapIntern H c = some q) : q.steps ≤ 20 * (H.length + 1) ^ 2 := by
  obtain ⟨hc, hcases⟩ := r15HeapIntern_cases hq
  have hw := r15HeapCell_words_bound hc
  have hf := r15HeapFindCell_steps H hH c
  have hf' : (r15HeapFindCell H c).2 ≤ (H.length + 1) * (5 * H.length + 9) :=
    Nat.le_trans hf (Nat.mul_le_mul_left _ (by omega))
  have hbase : H.length + 2 * r15HeapCell_words c + 4 ≤
      (H.length + 1) * (15 * H.length + 11) := by
    exact Nat.le_trans (by omega : H.length + 2 * r15HeapCell_words c + 4 ≤ 15 * H.length + 11)
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hpoly : (H.length + 1) * (15 * H.length + 11) +
      (H.length + 1) * (5 * H.length + 9) = 20 * (H.length + 1) ^ 2 := by
    rw [← Nat.mul_add]
    have he : 15 * H.length + 11 + (5 * H.length + 9) = 20 * (H.length + 1) := by omega
    rw [he]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [← Nat.mul_assoc (H.length + 1) 20 (H.length + 1),
      Nat.mul_comm (H.length + 1) 20, Nat.mul_assoc]
  have hbound : H.length + 2 * r15HeapCell_words c + 4 + (r15HeapFindCell H c).2 ≤
      20 * (H.length + 1) ^ 2 :=
    Nat.le_trans (Nat.add_le_add hbase hf') (Nat.le_of_eq hpoly)
  rcases hcases with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · change H.length + r15HeapCell_words c + 2 + (r15HeapFindCell H c).2 ≤ _
    omega
  · exact hbound

/-- Distinct raw addresses may have the same extensional value. -/
theorem r15Heap_alias_control :
    r15HeapOK [.leaf, .leaf] ∧
    r15HeapExpand [.leaf, .leaf] 0 = some .leaf ∧
    r15HeapExpand [.leaf, .leaf] 1 = some .leaf ∧
    ¬ r15HeapCanonical [.leaf, .leaf] := by
  refine ⟨by simp [r15HeapOK, r15HeapCell_valid], rfl, rfl, ?_⟩
  intro h
  exact Nat.noConfusion (h 0 1 .leaf rfl rfl)

theorem r15Heap_invalid_control :
    r15HeapLookup [.leaf] 1 = none ∧
    r15HeapIntern [.leaf] (.stem 1) = none ∧
    r15HeapExpand [.stem 0] 0 = none := by decide

theorem r15Heap_intern_control :
    (r15HeapIntern [.leaf] .leaf).map r15HeapInternResult.root = some 0 ∧
    (r15HeapIntern [.leaf] .leaf).map r15HeapInternResult.allocated = some 0 ∧
    (r15HeapIntern [.leaf] (.fork 0 0)).map r15HeapInternResult.root = some 1 := by decide

end Tree
end TreeCalculus
