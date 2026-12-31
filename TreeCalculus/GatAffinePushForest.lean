/-
UNCOMPILED N2 push-wave draft (roadmap A). No local Lean/lake was run; remote
elaboration awaits a parent-coordinated grant.

# All-component computed forest and assignment-or-odd-walk decision

One table stores, for every discovered vertex, the root of its component and
an actual walk from that root. Saturation either extends along a crossing edge
or, when no crossing edge remains, starts a new component at the first missing
vertex. Each step inserts an actual entry at a previously absent vertex, so the
missing-vertex count strictly decreases and fuel `n` suffices. Graphs with no
vertices, isolated vertices, loops, parallel edges and disconnected mixtures
are all inputs of the same function; nothing is supplied except `G` and `b`.

A coherence invariant (only the active component may have crossing edges) is
proved for every reachable table. At the end every vertex is present and both
endpoints of every edge carry the same label, so component labels coincide
exactly with undirected reachability. The decision returns the per-component
root-parity assignment or an actual odd closed walk. A separate checker reads
only the raw result: a table with a size test and the accepted full edge scan,
or a raw start/step list followed edge by edge. It never consults the solver's
proofs or typed walks.

Charges here are native counts only: recorded crossing-edge inspections are at
most `n*m`; stored paths have length at most `n-1`; odd witnesses have at most
`2*(n-1)+1` steps; the assignment check makes exactly `m` comparisons and the
walk check follows exactly its step count. Functional-table probes, path
copying, encoding, allocation and storage are NOT charged here. The encoded
tree implementation and its EvalC costs are separate modules.
-/
import TreeCalculus.GatAffine15DecisionConnected
import TreeCalculus.GatAffine15Algorithm

namespace TreeCalculus
namespace Gat

/-! ## Tables of rooted walks -/

/-- A discovered vertex: its component root and an actual walk from it. -/
abbrev r15AffinePushEntry {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :=
  Σ r : Fin n, r15AffineWalk G r v

abbrev r15AffinePushTable {n m : Nat} (G : r15AffineGraph n m) :=
  (v : Fin n) → Option (r15AffinePushEntry G v)

def r15AffinePushEmpty {n m : Nat} (G : r15AffineGraph n m) : r15AffinePushTable G :=
  fun _ => none

def r15AffinePushInsert {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v) :
    r15AffinePushTable G := fun w =>
  if h : w = v then some (by subst w; exact x) else t w

@[simp] theorem r15AffinePushInsert_self {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v) :
    r15AffinePushInsert t v x v = some x := by simp [r15AffinePushInsert]

theorem r15AffinePushInsert_other {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v w : Fin n) (x : r15AffinePushEntry G v) (h : w ≠ v) :
    r15AffinePushInsert t v x w = t w := by simp [r15AffinePushInsert, h]

/-- The root label currently stored at a vertex. -/
def r15AffinePushRootOf {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) : Option (Fin n) :=
  (t v).map Sigma.fst

theorem r15AffinePushRootOf_isSome {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) :
    (r15AffinePushRootOf t v).isSome = (t v).isSome := by
  cases h : t v <;> simp [r15AffinePushRootOf, h]

theorem r15AffinePushRootOf_none_iff {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) :
    r15AffinePushRootOf t v = none ↔ t v = none := by
  cases h : t v <;> simp [r15AffinePushRootOf, h]

theorem r15AffinePushRootOf_insert_self {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v) :
    r15AffinePushRootOf (r15AffinePushInsert t v x) v = some x.1 := by
  simp [r15AffinePushRootOf]

theorem r15AffinePushRootOf_insert_other {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v w : Fin n) (x : r15AffinePushEntry G v) (h : w ≠ v) :
    r15AffinePushRootOf (r15AffinePushInsert t v x) w = r15AffinePushRootOf t w := by
  simp only [r15AffinePushRootOf, r15AffinePushInsert_other t v w x h]

/-! ## Crossing edges -/

/-- The counter is incremented for each inspected edge. -/
def r15AffinePushNext {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) : List (Fin m) → Option (r15AffineForestStep m) × Nat
  | [] => (none, 0)
  | e :: es =>
      match t (G.src e), t (G.dst e) with
      | some _, none => (some (e, true), 1)
      | none, some _ => (some (e, false), 1)
      | _, _ => let r := r15AffinePushNext t es; (r.1, 1 + r.2)

theorem r15AffinePushNext_bound {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (es : List (Fin m)) :
    (r15AffinePushNext t es).2 ≤ es.length := by
  induction es with
  | nil => simp [r15AffinePushNext]
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e) <;>
      simp [r15AffinePushNext, hs, hd] <;> omega

theorem r15AffinePushNext_sound {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (es : List (Fin m)) (s : r15AffineForestStep m)
    (h : (r15AffinePushNext t es).1 = some s) :
    (t (r15AffineForestFrom G s)).isSome = true ∧ t (r15AffineForestTo G s) = none := by
  induction es generalizing s with
  | nil => cases h
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e)
    · exact ih s (by simpa [r15AffinePushNext, hs, hd] using h)
    · have he : (e, false) = s := by simpa [r15AffinePushNext, hs, hd] using h
      subst s
      simp [r15AffineForestFrom, r15AffineForestTo, hs, hd]
    · have he : (e, true) = s := by simpa [r15AffinePushNext, hs, hd] using h
      subst s
      simp [r15AffineForestFrom, r15AffineForestTo, hs, hd]
    · exact ih s (by simpa [r15AffinePushNext, hs, hd] using h)

theorem r15AffinePushNext_none_iff {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (es : List (Fin m)) :
    (r15AffinePushNext t es).1 = none ↔
      ∀ e ∈ es, (t (G.src e)).isSome = (t (G.dst e)).isSome := by
  induction es with
  | nil => simp [r15AffinePushNext]
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e) <;>
      simp [r15AffinePushNext, hs, hd, ih]

/-- Extend along a step: the new vertex inherits the source's root. -/
def r15AffinePushExtend {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m) : r15AffinePushTable G :=
  match t (r15AffineForestFrom G s) with
  | none => t
  | some x => r15AffinePushInsert t (r15AffineForestTo G s)
      ⟨x.1, r15AffineWalkAppend x.2 (r15AffineForestStepWalk G s)⟩

/-- Start a new component at `v`, with the empty walk. -/
def r15AffinePushNewRoot {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) : r15AffinePushTable G :=
  r15AffinePushInsert t v ⟨v, .nil v⟩

/-! ## Missing vertices and strict growth -/

def r15AffinePushMissing {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) : List (Fin n) :=
  (List.finRange n).filter (fun v => (t v).isNone)

theorem r15AffinePushMissing_mem {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) :
    v ∈ r15AffinePushMissing t ↔ t v = none := by
  cases hv : t v <;> simp [r15AffinePushMissing, List.mem_finRange, hv]

theorem r15AffinePushMissing_length_le {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) : (r15AffinePushMissing t).length ≤ n := by
  unfold r15AffinePushMissing
  have h := List.length_filter_le (fun v => (t v).isNone) (List.finRange n)
  rw [List.length_finRange] at h
  exact h

theorem r15AffinePushMissing_insert {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v) :
    r15AffinePushMissing (r15AffinePushInsert t v x) =
      (r15AffinePushMissing t).filter (fun w => decide (w ≠ v)) := by
  unfold r15AffinePushMissing
  rw [List.filter_filter]
  apply congrArg (fun f : Fin n → Bool => (List.finRange n).filter f)
  funext w
  by_cases hw : w = v
  · subst w
    simp
  · simp [r15AffinePushInsert, hw]

theorem r15AffinePushInsert_strict {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v)
    (hv : t v = none) :
    (r15AffinePushMissing (r15AffinePushInsert t v x)).length <
      (r15AffinePushMissing t).length := by
  rw [r15AffinePushMissing_insert]
  exact r15AffineForestFilter_strict _ _ v ((r15AffinePushMissing_mem t v).2 hv) (by simp)

theorem r15AffinePushExtend_eq {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m)
    (x : r15AffinePushEntry G (r15AffineForestFrom G s))
    (hp : t (r15AffineForestFrom G s) = some x) :
    r15AffinePushExtend t s = r15AffinePushInsert t (r15AffineForestTo G s)
      ⟨x.1, r15AffineWalkAppend x.2 (r15AffineForestStepWalk G s)⟩ := by
  simp only [r15AffinePushExtend, hp]

theorem r15AffinePushExtend_strict {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m)
    (hs : (t (r15AffineForestFrom G s)).isSome = true)
    (ht : t (r15AffineForestTo G s) = none) :
    (r15AffinePushMissing (r15AffinePushExtend t s)).length <
      (r15AffinePushMissing t).length := by
  cases hp : t (r15AffineForestFrom G s) with
  | none => simp [hp] at hs
  | some x =>
    rw [r15AffinePushExtend_eq t s x hp]
    exact r15AffinePushInsert_strict t _ _ ht

/-! ## The saturation algorithm -/

/-- Fuel is finite; correctness below needs only fuel at least the missing count.
The second output counts crossing-edge inspections. -/
def r15AffinePushSaturate {n m : Nat} {G : r15AffineGraph n m} :
    Nat → r15AffinePushTable G → r15AffinePushTable G × Nat
  | 0, t => (t, 0)
  | k + 1, t =>
      let next := r15AffinePushNext t (List.finRange m)
      match next.1 with
      | some s =>
          let r := r15AffinePushSaturate k (r15AffinePushExtend t s)
          (r.1, next.2 + r.2)
      | none =>
          match r15AffinePushMissing t with
          | [] => (t, next.2)
          | v :: _ =>
              let r := r15AffinePushSaturate k (r15AffinePushNewRoot t v)
              (r.1, next.2 + r.2)

theorem r15AffinePushSaturate_total {n m : Nat} {G : r15AffineGraph n m}
    (k : Nat) (t : r15AffinePushTable G) (hk : (r15AffinePushMissing t).length ≤ k) :
    ∀ v, ((r15AffinePushSaturate k t).1 v).isSome = true := by
  induction k generalizing t with
  | zero =>
    intro v
    show (t v).isSome = true
    cases hv : t v with
    | none =>
      have hh := (r15AffinePushMissing_mem t v).2 hv
      have hm : r15AffinePushMissing t = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hm] at hh
    | some p => rfl
  | succ k ih =>
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      have hd := r15AffinePushExtend_strict t s hs.1 hs.2
      have hh := ih (r15AffinePushExtend t s) (by omega)
      simpa [r15AffinePushSaturate, hn] using hh
    | none =>
      cases hm : r15AffinePushMissing t with
      | nil =>
        intro v
        have hv : (t v).isSome = true := by
          cases hv : t v with
          | none =>
            have hh := (r15AffinePushMissing_mem t v).2 hv
            simp [hm] at hh
          | some p => rfl
        simpa [r15AffinePushSaturate, hn, hm] using hv
      | cons v vs =>
        have hv : t v = none := (r15AffinePushMissing_mem t v).1 (by rw [hm]; simp)
        have hd := r15AffinePushInsert_strict t v ⟨v, .nil v⟩ hv
        have hh := ih (r15AffinePushNewRoot t v) (by unfold r15AffinePushNewRoot; omega)
        simpa [r15AffinePushSaturate, hn, hm] using hh

theorem r15AffinePushSaturate_scans {n m : Nat} {G : r15AffineGraph n m}
    (k : Nat) (t : r15AffinePushTable G) :
    (r15AffinePushSaturate k t).2 ≤ k * m := by
  induction k generalizing t with
  | zero => simp [r15AffinePushSaturate]
  | succ k ih =>
    have hb := r15AffinePushNext_bound t (List.finRange m)
    simp only [List.length_finRange] at hb
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      have hr := ih (r15AffinePushExtend t s)
      simp only [r15AffinePushSaturate, hn, Nat.succ_mul]
      omega
    | none =>
      cases hm : r15AffinePushMissing t with
      | nil =>
        simp only [r15AffinePushSaturate, hn, hm, Nat.succ_mul]
        omega
      | cons v vs =>
        have hr := ih (r15AffinePushNewRoot t v)
        simp only [r15AffinePushSaturate, hn, hm, Nat.succ_mul]
        omega

/-! ## Coherence: only the active component may have crossing edges -/

def r15AffinePushLinked {n : Nat} (ru rw active : Option (Fin n)) : Prop :=
  ∀ r, ru = some r → rw = some r ∨ (rw = none ∧ active = some r)

def r15AffinePushCoherent {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (active : Option (Fin n)) : Prop :=
  ∀ e, r15AffinePushLinked (r15AffinePushRootOf t (G.src e))
      (r15AffinePushRootOf t (G.dst e)) active ∧
    r15AffinePushLinked (r15AffinePushRootOf t (G.dst e))
      (r15AffinePushRootOf t (G.src e)) active

theorem r15AffinePushEmpty_coherent {n m : Nat} (G : r15AffineGraph n m) :
    r15AffinePushCoherent (r15AffinePushEmpty G) none := by
  intro e
  refine ⟨fun r h => ?_, fun r h => ?_⟩ <;>
    simp [r15AffinePushRootOf, r15AffinePushEmpty] at h

theorem r15AffinePushCoherent_step {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (active : Option (Fin n))
    (hc : r15AffinePushCoherent t active) (s : r15AffineForestStep m) :
    r15AffinePushLinked (r15AffinePushRootOf t (r15AffineForestFrom G s))
        (r15AffinePushRootOf t (r15AffineForestTo G s)) active ∧
      r15AffinePushLinked (r15AffinePushRootOf t (r15AffineForestTo G s))
        (r15AffinePushRootOf t (r15AffineForestFrom G s)) active := by
  obtain ⟨e, dir⟩ := s
  cases dir
  · exact ⟨(hc e).2, (hc e).1⟩
  · exact ⟨(hc e).1, (hc e).2⟩

theorem r15AffinePushLinked_extend {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (x : r15AffinePushEntry G v)
    (active : Option (Fin n)) (hv : t v = none) (hact : active = some x.1)
    (u w : Fin n)
    (h1 : r15AffinePushLinked (r15AffinePushRootOf t u) (r15AffinePushRootOf t w) active)
    (h2 : r15AffinePushLinked (r15AffinePushRootOf t w) (r15AffinePushRootOf t u) active) :
    r15AffinePushLinked (r15AffinePushRootOf (r15AffinePushInsert t v x) u)
      (r15AffinePushRootOf (r15AffinePushInsert t v x) w) active := by
  have hvn : r15AffinePushRootOf t v = none := (r15AffinePushRootOf_none_iff t v).2 hv
  intro r hu
  by_cases huv : u = v
  · subst huv
    rw [r15AffinePushRootOf_insert_self] at hu
    have hr : x.1 = r := Option.some.inj hu
    subst hr
    by_cases hwv : w = u
    · subst hwv
      exact Or.inl (r15AffinePushRootOf_insert_self t w x)
    · rw [r15AffinePushRootOf_insert_other t u w x hwv]
      cases hw : r15AffinePushRootOf t w with
      | none => exact Or.inr ⟨rfl, hact⟩
      | some r' =>
        rcases h2 r' hw with h | ⟨_, h⟩
        · rw [hvn] at h
          cases h
        · rw [hact] at h
          exact Or.inl h.symm
  · rw [r15AffinePushRootOf_insert_other t v u x huv] at hu
    by_cases hwv : w = v
    · subst hwv
      rw [r15AffinePushRootOf_insert_self]
      rcases h1 r hu with h | ⟨_, h⟩
      · rw [hvn] at h
        cases h
      · rw [hact] at h
        exact Or.inl h
    · rw [r15AffinePushRootOf_insert_other t v w x hwv]
      exact h1 r hu

theorem r15AffinePushLinked_root {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (hv : t v = none) (active : Option (Fin n))
    (u w : Fin n) (hc : (t u).isSome = (t w).isSome)
    (h1 : r15AffinePushLinked (r15AffinePushRootOf t u) (r15AffinePushRootOf t w) active) :
    r15AffinePushLinked (r15AffinePushRootOf (r15AffinePushNewRoot t v) u)
      (r15AffinePushRootOf (r15AffinePushNewRoot t v) w) (some v) := by
  unfold r15AffinePushNewRoot
  intro r hu
  by_cases huv : u = v
  · subst huv
    rw [r15AffinePushRootOf_insert_self] at hu
    have hr : u = r := Option.some.inj hu
    subst hr
    by_cases hwv : w = u
    · subst hwv
      exact Or.inl (r15AffinePushRootOf_insert_self _ _ _)
    · rw [r15AffinePushRootOf_insert_other _ _ _ _ hwv]
      have hw : t w = none := by
        cases hw : t w with
        | none => rfl
        | some y => simp [hv, hw] at hc
      exact Or.inr ⟨(r15AffinePushRootOf_none_iff t w).2 hw, rfl⟩
  · rw [r15AffinePushRootOf_insert_other _ _ _ _ huv] at hu
    have hus : (t u).isSome = true := by
      have h := r15AffinePushRootOf_isSome t u
      rw [hu] at h
      exact h.symm
    by_cases hwv : w = v
    · subst hwv
      simp [hus, hv] at hc
    · rw [r15AffinePushRootOf_insert_other _ _ _ _ hwv]
      rcases h1 r hu with h | ⟨h, _⟩
      · exact Or.inl h
      · have hws : (t w).isSome = true := by
          rw [← hc]
          exact hus
        rw [← r15AffinePushRootOf_isSome, h] at hws
        simp at hws

theorem r15AffinePushCoherent_extend {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (active : Option (Fin n)) (s : r15AffineForestStep m)
    (hc : r15AffinePushCoherent t active)
    (hs : (t (r15AffineForestFrom G s)).isSome = true)
    (ht : t (r15AffineForestTo G s) = none) :
    r15AffinePushCoherent (r15AffinePushExtend t s) active := by
  have hstep := r15AffinePushCoherent_step t active hc s
  cases hp : t (r15AffineForestFrom G s) with
  | none => simp [hp] at hs
  | some x =>
    have hfrom : r15AffinePushRootOf t (r15AffineForestFrom G s) = some x.1 := by
      simp [r15AffinePushRootOf, hp]
    have hto : r15AffinePushRootOf t (r15AffineForestTo G s) = none :=
      (r15AffinePushRootOf_none_iff _ _).2 ht
    have hact : active = some x.1 := by
      rcases hstep.1 x.1 hfrom with h | ⟨_, h⟩
      · rw [hto] at h
        cases h
      · exact h
    rw [r15AffinePushExtend_eq t s x hp]
    intro e
    exact ⟨r15AffinePushLinked_extend t _ _ active ht hact _ _ (hc e).1 (hc e).2,
      r15AffinePushLinked_extend t _ _ active ht hact _ _ (hc e).2 (hc e).1⟩

theorem r15AffinePushCoherent_root {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (active : Option (Fin n)) (v : Fin n)
    (hc : r15AffinePushCoherent t active)
    (hclosed : ∀ e, (t (G.src e)).isSome = (t (G.dst e)).isSome) (hv : t v = none) :
    r15AffinePushCoherent (r15AffinePushNewRoot t v) (some v) := by
  intro e
  exact ⟨r15AffinePushLinked_root t v hv active _ _ (hclosed e) (hc e).1,
    r15AffinePushLinked_root t v hv active _ _ (hclosed e).symm (hc e).2⟩

theorem r15AffinePushSaturate_coherent {n m : Nat} {G : r15AffineGraph n m}
    (k : Nat) (t : r15AffinePushTable G) (active : Option (Fin n))
    (hc : r15AffinePushCoherent t active) :
    ∃ a, r15AffinePushCoherent (r15AffinePushSaturate k t).1 a := by
  induction k generalizing t active with
  | zero => exact ⟨active, hc⟩
  | succ k ih =>
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      obtain ⟨a, ha⟩ := ih (r15AffinePushExtend t s) active
        (r15AffinePushCoherent_extend t active s hc hs.1 hs.2)
      exact ⟨a, by simpa [r15AffinePushSaturate, hn] using ha⟩
    | none =>
      have hcl := (r15AffinePushNext_none_iff t (List.finRange m)).1 hn
      cases hm : r15AffinePushMissing t with
      | nil => exact ⟨active, by simpa [r15AffinePushSaturate, hn, hm] using hc⟩
      | cons v vs =>
        have hv : t v = none := (r15AffinePushMissing_mem t v).1 (by rw [hm]; simp)
        obtain ⟨a, ha⟩ := ih (r15AffinePushNewRoot t v) (some v)
          (r15AffinePushCoherent_root t active v hc
            (fun e => hcl e (List.mem_finRange e)) hv)
        exact ⟨a, by simpa [r15AffinePushSaturate, hn, hm] using ha⟩

/-! ## Path lengths -/

def r15AffinePushLengthInv {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (B : Nat) : Prop :=
  ∀ v x, t v = some x → r15AffineWalkLength x.2 + (r15AffinePushMissing t).length ≤ B

theorem r15AffinePushExtend_length {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (s : r15AffineForestStep m) (B : Nat)
    (hB : r15AffinePushLengthInv t B)
    (hs : (t (r15AffineForestFrom G s)).isSome = true)
    (ht : t (r15AffineForestTo G s) = none) :
    r15AffinePushLengthInv (r15AffinePushExtend t s) B := by
  have hdec := r15AffinePushExtend_strict t s hs ht
  cases hp : t (r15AffineForestFrom G s) with
  | none => simp [hp] at hs
  | some x =>
    have hlen := hB _ x hp
    rw [r15AffinePushExtend_eq t s x hp] at hdec ⊢
    intro v q hq
    by_cases he : v = r15AffineForestTo G s
    · subst v
      rw [r15AffinePushInsert_self] at hq
      have hq' : (⟨x.1, r15AffineWalkAppend x.2 (r15AffineForestStepWalk G s)⟩ :
          r15AffinePushEntry G (r15AffineForestTo G s)) = q := Option.some.inj hq
      subst q
      show r15AffineWalkLength (r15AffineWalkAppend x.2 (r15AffineForestStepWalk G s)) + _ ≤ B
      rw [r15AffineWalkLength_append, r15AffineForestStepWalk_length]
      omega
    · rw [r15AffinePushInsert_other _ _ _ _ he] at hq
      have hqbound := hB v q hq
      omega

theorem r15AffinePushRoot_length {n m : Nat} {G : r15AffineGraph n m}
    (t : r15AffinePushTable G) (v : Fin n) (hv : t v = none)
    (hB : r15AffinePushLengthInv t (n - 1)) :
    r15AffinePushLengthInv (r15AffinePushNewRoot t v) (n - 1) := by
  unfold r15AffinePushNewRoot
  have hdec := r15AffinePushInsert_strict t v ⟨v, .nil v⟩ hv
  have hle := r15AffinePushMissing_length_le t
  intro w q hq
  by_cases he : w = v
  · subst w
    rw [r15AffinePushInsert_self] at hq
    have hq' : (⟨v, .nil v⟩ : r15AffinePushEntry G v) = q := Option.some.inj hq
    subst q
    show r15AffineWalkLength (r15AffineWalk.nil (G := G) v) + _ ≤ n - 1
    simp only [r15AffineWalkLength]
    omega
  · rw [r15AffinePushInsert_other _ _ _ _ he] at hq
    have hqbound := hB w q hq
    omega

theorem r15AffinePushSaturate_length {n m : Nat} {G : r15AffineGraph n m}
    (k : Nat) (t : r15AffinePushTable G) (hB : r15AffinePushLengthInv t (n - 1)) :
    r15AffinePushLengthInv (r15AffinePushSaturate k t).1 (n - 1) := by
  induction k generalizing t with
  | zero => exact hB
  | succ k ih =>
    cases hn : (r15AffinePushNext t (List.finRange m)).1 with
    | some s =>
      have hs := r15AffinePushNext_sound t (List.finRange m) s hn
      simpa [r15AffinePushSaturate, hn] using
        ih (r15AffinePushExtend t s) (r15AffinePushExtend_length t s (n - 1) hB hs.1 hs.2)
    | none =>
      cases hm : r15AffinePushMissing t with
      | nil => simpa [r15AffinePushSaturate, hn, hm] using hB
      | cons v vs =>
        have hv : t v = none := (r15AffinePushMissing_mem t v).1 (by rw [hm]; simp)
        simpa [r15AffinePushSaturate, hn, hm] using
          ih (r15AffinePushNewRoot t v) (r15AffinePushRoot_length t v hv hB)

theorem r15AffinePushEmpty_length {n m : Nat} (G : r15AffineGraph n m) (B : Nat) :
    r15AffinePushLengthInv (r15AffinePushEmpty G) B := by
  intro v x hx
  cases hx

/-! ## The computed forest of an arbitrary graph -/

def r15AffinePushForest {n m : Nat} (G : r15AffineGraph n m) :
    r15AffinePushTable G × Nat :=
  r15AffinePushSaturate n (r15AffinePushEmpty G)

theorem r15AffinePushForest_present {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    ((r15AffinePushForest G).1 v).isSome = true :=
  r15AffinePushSaturate_total n _ (r15AffinePushMissing_length_le _) v

theorem r15AffinePushForest_scans {n m : Nat} (G : r15AffineGraph n m) :
    (r15AffinePushForest G).2 ≤ n * m :=
  r15AffinePushSaturate_scans n _

theorem r15AffinePushForest_coherent {n m : Nat} (G : r15AffineGraph n m) :
    ∃ a, r15AffinePushCoherent (r15AffinePushForest G).1 a :=
  r15AffinePushSaturate_coherent n _ none (r15AffinePushEmpty_coherent G)

def r15AffinePushEntryOf {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15AffinePushEntry G v :=
  ((r15AffinePushForest G).1 v).get (r15AffinePushForest_present G v)

/-- The computed component label of every vertex. -/
def r15AffinePushLabel {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) : Fin n :=
  (r15AffinePushEntryOf G v).1

/-- The computed walk from the vertex's component label. -/
def r15AffinePushPath {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15AffineWalk G (r15AffinePushLabel G v) v :=
  (r15AffinePushEntryOf G v).2

theorem r15AffinePushOption_map_get {α β : Type} (f : α → β) (o : Option α)
    (h : o.isSome = true) : o.map f = some (f (o.get h)) := by
  cases o with
  | none => simp at h
  | some x => rfl

theorem r15AffinePushRootOf_forest {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15AffinePushRootOf (r15AffinePushForest G).1 v = some (r15AffinePushLabel G v) :=
  r15AffinePushOption_map_get Sigma.fst _ (r15AffinePushForest_present G v)

theorem r15AffinePushForest_entry {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    (r15AffinePushForest G).1 v = some (r15AffinePushEntryOf G v) :=
  (Option.some_get _).symm

/-- Both endpoints of every edge, including loops and parallel edges, share a label. -/
theorem r15AffinePushLabel_edge {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) :
    r15AffinePushLabel G (G.src e) = r15AffinePushLabel G (G.dst e) := by
  obtain ⟨a, ha⟩ := r15AffinePushForest_coherent G
  have hs := r15AffinePushRootOf_forest G (G.src e)
  have hd := r15AffinePushRootOf_forest G (G.dst e)
  rcases (ha e).1 _ hs with h | ⟨h, _⟩
  · rw [hd] at h
    exact (Option.some.inj h).symm
  · rw [hd] at h
    cases h

theorem r15AffinePushLabel_walk {n m : Nat} (G : r15AffineGraph n m) {u v : Fin n}
    (p : r15AffineWalk G u v) : r15AffinePushLabel G u = r15AffinePushLabel G v := by
  induction p with
  | nil v => rfl
  | forward e p ih => exact (r15AffinePushLabel_edge G e).trans ih
  | backward e p ih => exact (r15AffinePushLabel_edge G e).symm.trans ih

/-- Recast a walk along an equality of its start vertex. -/
def r15AffinePushRecast {n m : Nat} {G : r15AffineGraph n m} {u u' v : Fin n}
    (h : u = u') (p : r15AffineWalk G u v) : r15AffineWalk G u' v := by
  subst h
  exact p

@[simp] theorem r15AffinePushRecast_parity {n m : Nat} {G : r15AffineGraph n m}
    (b : r15AffineOffset m) {u u' v : Fin n} (h : u = u') (p : r15AffineWalk G u v) :
    r15AffineWalkParity b (r15AffinePushRecast h p) = r15AffineWalkParity b p := by
  subst h
  rfl

@[simp] theorem r15AffinePushRecast_length {n m : Nat} {G : r15AffineGraph n m}
    {u u' v : Fin n} (h : u = u') (p : r15AffineWalk G u v) :
    r15AffineWalkLength (r15AffinePushRecast h p) = r15AffineWalkLength p := by
  subst h
  rfl

/-- Computed labels are exactly undirected reachability classes. -/
theorem r15AffinePushLabel_eq_iff {n m : Nat} (G : r15AffineGraph n m) (u v : Fin n) :
    r15AffinePushLabel G u = r15AffinePushLabel G v ↔ Nonempty (r15AffineWalk G u v) := by
  constructor
  · intro h
    exact ⟨r15AffineWalkAppend (r15AffineWalkReverse (r15AffinePushPath G u))
      (r15AffinePushRecast h.symm (r15AffinePushPath G v))⟩
  · rintro ⟨p⟩
    exact r15AffinePushLabel_walk G p

theorem r15AffinePushLabel_idem {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15AffinePushLabel G (r15AffinePushLabel G v) = r15AffinePushLabel G v :=
  r15AffinePushLabel_walk G (r15AffinePushPath G v)

theorem r15AffinePushPath_length {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    r15AffineWalkLength (r15AffinePushPath G v) ≤ n - 1 := by
  have h := r15AffinePushSaturate_length n (r15AffinePushEmpty G)
    (r15AffinePushEmpty_length G (n - 1)) v (r15AffinePushEntryOf G v)
    (r15AffinePushForest_entry G v)
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-! ## Decision: assignment or actual odd closed walk -/

/-- The fundamental closed walk of an edge, at its endpoints' common label. -/
def r15AffinePushCycle {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) :
    r15AffineWalk G (r15AffinePushLabel G (G.src e)) (r15AffinePushLabel G (G.src e)) :=
  r15AffineWalkAppend (r15AffinePushPath G (G.src e))
    (.forward e (r15AffineWalkReverse
      (r15AffinePushRecast (r15AffinePushLabel_edge G e).symm (r15AffinePushPath G (G.dst e)))))

theorem r15AffinePushCycle_length {n m : Nat} (G : r15AffineGraph n m) (e : Fin m) :
    r15AffineWalkLength (r15AffinePushCycle G e) ≤ 2 * (n - 1) + 1 := by
  have hs := r15AffinePushPath_length G (G.src e)
  have hd := r15AffinePushPath_length G (G.dst e)
  simp only [r15AffinePushCycle, r15AffineWalkLength_append, r15AffineWalkLength,
    r15AffineWalkLength_reverse, r15AffinePushRecast_length]
  omega

theorem r15AffinePushCycle_even_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (e : Fin m) :
    r15AffineWalkParity b (r15AffinePushCycle G e) = false ↔
      r15AffineXor (r15AffineWalkParity b (r15AffinePushPath G (G.src e)))
        (r15AffineWalkParity b (r15AffinePushPath G (G.dst e))) = b e := by
  simp only [r15AffinePushCycle, r15AffineWalkParity_append, r15AffineWalkParity,
    r15AffineWalkParity_reverse, r15AffinePushRecast_parity]
  cases r15AffineWalkParity b (r15AffinePushPath G (G.src e)) <;>
    cases r15AffineWalkParity b (r15AffinePushPath G (G.dst e)) <;> cases b e <;> decide

/-- Each component's root has value `false`; others carry their path parity. -/
def r15AffinePushAssignment {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) : r15AffineAssignment n :=
  fun v => r15AffineWalkParity b (r15AffinePushPath G v)

def r15AffinePushDefect {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    Option (Fin m) :=
  (List.ofFn (fun e : Fin m => e)).find?
    (fun e => r15AffineWalkParity b (r15AffinePushCycle G e))

theorem r15AffinePushDefect_none_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffinePushDefect G b = none ↔
      r15AffineCompatible G b (r15AffinePushAssignment G b) := by
  rw [r15AffinePushDefect, List.find?_eq_none]
  constructor
  · intro h e
    have hp := h e (List.mem_ofFn.2 ⟨e, rfl⟩)
    exact (r15AffinePushCycle_even_iff G b e).1 (Bool.eq_false_iff.2 hp)
  · intro h e _
    exact Bool.eq_false_iff.1 ((r15AffinePushCycle_even_iff G b e).2 (h e))

theorem r15AffinePushDefect_some {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (e : Fin m) (h : r15AffinePushDefect G b = some e) :
    r15AffineWalkParity b (r15AffinePushCycle G e) = true :=
  List.find?_some
    (p := fun f : Fin m => r15AffineWalkParity b (r15AffinePushCycle G f))
    (l := List.ofFn (fun f : Fin m => f)) (a := e) h

/-- Total decision for every finite graph and offset, including `n = 0`. -/
def r15AffinePushDecide {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15AffineDecisionResult G :=
  match r15AffinePushDefect G b with
  | none => .assignment (r15AffinePushAssignment G b)
  | some e => .oddCycle (r15AffinePushLabel G (G.src e)) (r15AffinePushCycle G e)

theorem r15AffinePushDecide_correct {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffineDecisionCorrect b (r15AffinePushDecide G b) := by
  cases hd : r15AffinePushDefect G b with
  | none =>
    have hc := (r15AffinePushDefect_none_iff G b).1 hd
    simp only [r15AffinePushDecide, hd, r15AffineDecisionCorrect]
    exact hc
  | some e =>
    have hp := r15AffinePushDefect_some G b e hd
    simp only [r15AffinePushDecide, hd, r15AffineDecisionCorrect]
    exact hp

theorem r15AffinePushDecide_class_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔
      ∃ x, r15AffinePushDecide G b = .assignment x := by
  have hc := r15AffinePushDecide_correct G b
  rw [r15AffineClass_zero_iff]
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    have hx : r15AffineCompatible G b x := by
      simpa [hd, r15AffineDecisionCorrect] using hc
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨x, hx⟩⟩
  | oddCycle r p =>
    have hp : r15AffineWalkParity b p = true := by
      simpa [hd, r15AffineDecisionCorrect] using hc
    constructor
    · intro hx
      exact False.elim (r15AffineDecisionOdd_impossible b r p hp hx)
    · rintro ⟨x, h⟩
      cases h

/-- The empty-vertex case is an ordinary input; its answer is an assignment. -/
theorem r15AffinePushDecide_empty {m : Nat} (G : r15AffineGraph 0 m)
    (b : r15AffineOffset m) : ∃ x, r15AffinePushDecide G b = .assignment x := by
  cases h : r15AffinePushDecide G b with
  | assignment x => exact ⟨x, rfl⟩
  | oddCycle r _ => exact Fin.elim0 r

theorem r15AffinePushDecide_witness_length {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (r : Fin n) (p : r15AffineWalk G r r)
    (h : r15AffinePushDecide G b = .oddCycle r p) :
    r15AffineWalkLength p ≤ 2 * (n - 1) + 1 := by
  unfold r15AffinePushDecide at h
  cases hd : r15AffinePushDefect G b with
  | none =>
    rw [hd] at h
    cases h
  | some e =>
    rw [hd] at h
    cases h
    exact r15AffinePushCycle_length G e

/-! ## Independent raw checking -/

/-- Follow a raw step list, returning the end vertex and its parity. Each step
must leave the current vertex; nothing about the solver is consulted. -/
def r15AffinePushFollow {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    Fin n → List (r15AffineForestStep m) → Option (Fin n × Bool)
  | v, [] => some (v, false)
  | v, s :: ss =>
      if r15AffineForestFrom G s = v then
        (r15AffinePushFollow G b (r15AffineForestTo G s) ss).map
          (fun r => (r.1, r15AffineXor (b s.1) r.2))
      else none

theorem r15AffinePushStep_compatible {n m : Nat} {G : r15AffineGraph n m}
    {b : r15AffineOffset m} {x : r15AffineAssignment n} (hx : r15AffineCompatible G b x)
    (s : r15AffineForestStep m) :
    r15AffineXor (x (r15AffineForestFrom G s)) (x (r15AffineForestTo G s)) = b s.1 := by
  obtain ⟨e, dir⟩ := s
  cases dir
  · exact (r15AffineXor_comm _ _).trans (hx e)
  · exact hx e

theorem r15AffinePushFollow_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) (hx : r15AffineCompatible G b x)
    (v : Fin n) (ss : List (r15AffineForestStep m)) :
    ∀ (w : Fin n) (par : Bool), r15AffinePushFollow G b v ss = some (w, par) →
      par = r15AffineXor (x v) (x w) := by
  induction ss generalizing v with
  | nil =>
    intro w par h
    simp only [r15AffinePushFollow, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (r15AffineXor_self _).symm
  | cons s ss ih =>
    intro w par h
    by_cases hv : r15AffineForestFrom G s = v
    · cases hr : r15AffinePushFollow G b (r15AffineForestTo G s) ss with
      | none =>
        rw [r15AffinePushFollow, ite_eq_left hv, hr] at h
        simp at h
      | some r =>
        rcases r with ⟨w', par'⟩
        rw [r15AffinePushFollow, ite_eq_left hv, hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hrec := ih (r15AffineForestTo G s) w' par' hr
        subst hv
        rw [hrec, ← r15AffinePushStep_compatible hx s]
        cases x (r15AffineForestFrom G s) <;> cases x (r15AffineForestTo G s) <;>
          cases x w' <;> rfl
    · rw [r15AffinePushFollow, ite_eq_right hv] at h
      cases h

/-- Accept exactly raw walks that close at their start with odd parity. -/
def r15AffinePushCheckOdd {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (start : Fin n) (steps : List (r15AffineForestStep m)) : Bool :=
  (r15AffinePushFollow G b start steps).any (fun r => decide (r.1 = start) && r.2)

theorem r15AffinePushCheckOdd_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (start : Fin n) (steps : List (r15AffineForestStep m))
    (h : r15AffinePushCheckOdd G b start steps = true) :
    ¬ ∃ x, r15AffineCompatible G b x := by
  rintro ⟨x, hx⟩
  cases hr : r15AffinePushFollow G b start steps with
  | none => simp [r15AffinePushCheckOdd, hr] at h
  | some r =>
    rcases r with ⟨w, par⟩
    simp only [r15AffinePushCheckOdd, hr, Option.any_some, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨hw, hpar⟩ := h
    have hs := r15AffinePushFollow_sound G b x hx start steps w par hr
    rw [hw, r15AffineXor_self, hpar] at hs
    cases hs

/-- Raw erasure of a typed walk into its start-free step list. -/
def r15AffinePushErase {n m : Nat} {G : r15AffineGraph n m} {u v : Fin n} :
    r15AffineWalk G u v → List (r15AffineForestStep m)
  | .nil _ => []
  | .forward e p => (e, true) :: r15AffinePushErase p
  | .backward e p => (e, false) :: r15AffinePushErase p

theorem r15AffinePushErase_length {n m : Nat} {G : r15AffineGraph n m} {u v : Fin n}
    (p : r15AffineWalk G u v) : (r15AffinePushErase p).length = r15AffineWalkLength p := by
  induction p with
  | nil v => rfl
  | forward e p ih => simp [r15AffinePushErase, r15AffineWalkLength, ih, Nat.add_comm]
  | backward e p ih => simp [r15AffinePushErase, r15AffineWalkLength, ih, Nat.add_comm]

theorem r15AffinePushErase_follow {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) {u v : Fin n} (p : r15AffineWalk G u v) :
    r15AffinePushFollow G b u (r15AffinePushErase p) = some (v, r15AffineWalkParity b p) := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    simp [r15AffinePushErase, r15AffinePushFollow, r15AffineForestFrom,
      r15AffineForestTo, ih, r15AffineWalkParity]
  | backward e p ih =>
    simp [r15AffinePushErase, r15AffinePushFollow, r15AffineForestFrom,
      r15AffineForestTo, ih, r15AffineWalkParity]

theorem r15AffinePushCheckOdd_complete {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) {r : Fin n} (p : r15AffineWalk G r r)
    (hp : r15AffineWalkParity b p = true) :
    r15AffinePushCheckOdd G b r (r15AffinePushErase p) = true := by
  simp [r15AffinePushCheckOdd, r15AffinePushErase_follow, hp]

/-! ## Raw results: one table or one raw odd walk -/

inductive r15AffinePushRaw (n m : Nat) where
  | table (values : Array Bool)
  | oddWalk (start : Fin n) (steps : List (r15AffineForestStep m))
  deriving DecidableEq

def r15AffinePushRawTag {n m : Nat} : r15AffinePushRaw n m → Bool
  | .table _ => true
  | .oddWalk _ _ => false

/-- The checker: a size test and the accepted full edge scan, or a walk check. -/
def r15AffinePushCheckRaw {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15AffinePushRaw n m → Bool
  | .table values =>
      if h : values.size = n then (r15AffineCheck G b (r15AffineTableAssignment values h)).1
      else false
  | .oddWalk start steps => r15AffinePushCheckOdd G b start steps

/-- The meaning of an accepted raw answer, stated without the checker. -/
def r15AffinePushRawSound {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15AffinePushRaw n m → Prop
  | .table values => ∃ h : values.size = n,
      r15AffineCompatible G b (r15AffineTableAssignment values h)
  | .oddWalk _ _ => ¬ ∃ x, r15AffineCompatible G b x

theorem r15AffinePushCheckRaw_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (raw : r15AffinePushRaw n m)
    (h : r15AffinePushCheckRaw G b raw = true) : r15AffinePushRawSound G b raw := by
  cases raw with
  | table values =>
    by_cases hs : values.size = n
    · rw [r15AffinePushCheckRaw, dite_eq_left hs] at h
      exact ⟨hs, (r15AffineCheck_exact G b _).1.1 h⟩
    · rw [r15AffinePushCheckRaw, dite_eq_right hs] at h
      exact absurd h (by simp)
  | oddWalk start steps =>
    exact r15AffinePushCheckOdd_sound G b start steps h

/-- Whatever raw answer is accepted, its tag decides compatibility. -/
theorem r15AffinePushCheckRaw_tag {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (raw : r15AffinePushRaw n m)
    (h : r15AffinePushCheckRaw G b raw = true) :
    r15AffinePushRawTag raw = true ↔ ∃ x, r15AffineCompatible G b x := by
  have hs := r15AffinePushCheckRaw_sound G b raw h
  cases raw with
  | table values =>
    obtain ⟨hsize, hc⟩ := hs
    exact ⟨fun _ => ⟨_, hc⟩, fun _ => rfl⟩
  | oddWalk start steps =>
    exact ⟨fun ht => (by cases ht), fun hx => False.elim (hs hx)⟩

theorem r15AffinePushTable_ofFn {n : Nat} (x : r15AffineAssignment n)
    (h : (Array.ofFn x).size = n) : r15AffineTableAssignment (Array.ofFn x) h = x := by
  funext v
  simp [r15AffineTableAssignment]

/-- The solver's raw output: an assignment table or an erased odd walk. -/
def r15AffinePushSolveRaw {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    r15AffinePushRaw n m :=
  match r15AffinePushDecide G b with
  | .assignment x => .table (Array.ofFn x)
  | .oddCycle r p => .oddWalk r (r15AffinePushErase p)

/-- Every computed raw answer passes the independent checker. -/
theorem r15AffinePushSolveRaw_checked {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffinePushCheckRaw G b (r15AffinePushSolveRaw G b) = true := by
  have hc := r15AffinePushDecide_correct G b
  unfold r15AffinePushSolveRaw
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    have hx : r15AffineCompatible G b x := by
      simpa [hd, r15AffineDecisionCorrect] using hc
    have hsize : (Array.ofFn x).size = n := Array.size_ofFn
    show r15AffinePushCheckRaw G b (.table (Array.ofFn x)) = true
    rw [r15AffinePushCheckRaw, dite_eq_left hsize, r15AffinePushTable_ofFn x hsize]
    exact (r15AffineCheck_exact G b x).1.2 hx
  | oddCycle r p =>
    have hp : r15AffineWalkParity b p = true := by
      simpa [hd, r15AffineDecisionCorrect] using hc
    exact r15AffinePushCheckOdd_complete G b p hp

theorem r15AffinePushSolveRaw_tag_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffinePushRawTag (r15AffinePushSolveRaw G b) = true ↔
      r15AffineClass G b = r15AffineClass G (r15AffineZero m) := by
  rw [r15AffineClass_zero_iff]
  exact r15AffinePushCheckRaw_tag G b _ (r15AffinePushSolveRaw_checked G b)

/-- Solver and verifier costs are kept apart: the solver's recorded scans are at
most `n*m`, while the verifier spends `m` comparisons on a table and follows at
most `2*(n-1)+1` steps of a computed walk. -/
theorem r15AffinePushCosts {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    (r15AffinePushForest G).2 ≤ n * m ∧
      (∀ x, (r15AffineCheck G b x).2 = m) ∧
      (∀ start steps, r15AffinePushSolveRaw G b = .oddWalk start steps →
        steps.length ≤ 2 * (n - 1) + 1) := by
  refine ⟨r15AffinePushForest_scans G, fun x => (r15AffineCheck_exact G b x).2, ?_⟩
  intro start steps h
  unfold r15AffinePushSolveRaw at h
  cases hd : r15AffinePushDecide G b with
  | assignment x =>
    rw [hd] at h
    cases h
  | oddCycle r p =>
    rw [hd] at h
    have h' : r15AffinePushRaw.oddWalk r (r15AffinePushErase p) = .oddWalk start steps := h
    injection h' with h1 h2
    subst h1
    subst h2
    rw [r15AffinePushErase_length]
    exact r15AffinePushDecide_witness_length G b r p hd

end Gat
end TreeCalculus
