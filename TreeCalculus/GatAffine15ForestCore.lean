/-
UNCOMPILED N2 continuation. No local Lean/lake or remote slot used.

# Executable edge saturation with intrinsic rooted paths

Tables contain only optional actual walks. Each successful step discovers a
previously absent vertex and appends one actual directed or reversed edge.
No forest-correctness endpoint is a structure field.
-/
import TreeCalculus.GatAffine15Defect

namespace TreeCalculus
namespace Gat

abbrev r15AffineForestTable {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :=
  (v : Fin n) → Option (r15AffineWalk G root v)

abbrev r15AffineForestStep (m : Nat) := Fin m × Bool

def r15AffineForestFrom {n m : Nat} (G : r15AffineGraph n m) (s : r15AffineForestStep m) :
    Fin n := if s.2 then G.src s.1 else G.dst s.1

def r15AffineForestTo {n m : Nat} (G : r15AffineGraph n m) (s : r15AffineForestStep m) :
    Fin n := if s.2 then G.dst s.1 else G.src s.1

def r15AffineForestStepWalk {n m : Nat} (G : r15AffineGraph n m) (s : r15AffineForestStep m) :
    r15AffineWalk G (r15AffineForestFrom G s) (r15AffineForestTo G s) := by
  obtain ⟨e, dir⟩ := s
  cases dir
  · exact .backward e (.nil _)
  · exact .forward e (.nil _)

theorem r15AffineForestStepWalk_length {n m : Nat} (G : r15AffineGraph n m)
    (s : r15AffineForestStep m) : r15AffineWalkLength (r15AffineForestStepWalk G s) = 1 := by
  obtain ⟨e, dir⟩ := s
  cases dir <;> rfl

def r15AffineForestInsert {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (v : Fin n) (p : r15AffineWalk G root v) :
    r15AffineForestTable G root := fun w =>
  if h : w = v then some (by subst w; exact p) else t w

@[simp] theorem r15AffineForestInsert_self {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (v : Fin n) (p : r15AffineWalk G root v) :
    r15AffineForestInsert t v p v = some p := by simp [r15AffineForestInsert]

theorem r15AffineForestInsert_other {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (v w : Fin n)
    (p : r15AffineWalk G root v) (h : w ≠ v) :
    r15AffineForestInsert t v p w = t w := by simp [r15AffineForestInsert, h]

/-- The counter is incremented for each inspected edge; each uses two table probes. -/
def r15AffineForestNext {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) : List (Fin m) → Option (r15AffineForestStep m) × Nat
  | [] => (none, 0)
  | e :: es =>
      match t (G.src e), t (G.dst e) with
      | some _, none => (some (e, true), 1)
      | none, some _ => (some (e, false), 1)
      | _, _ => let r := r15AffineForestNext t es; (r.1, 1 + r.2)

theorem r15AffineForestNext_bound {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (es : List (Fin m)) :
    (r15AffineForestNext t es).2 ≤ es.length := by
  induction es with
  | nil => simp [r15AffineForestNext]
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e) <;>
      simp [r15AffineForestNext, hs, hd] <;> omega

theorem r15AffineForestNext_sound {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (es : List (Fin m)) (s : r15AffineForestStep m)
    (h : (r15AffineForestNext t es).1 = some s) :
    (t (r15AffineForestFrom G s)).isSome = true ∧ t (r15AffineForestTo G s) = none := by
  induction es generalizing s with
  | nil => cases h
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e)
    · exact ih s (by simpa [r15AffineForestNext, hs, hd] using h)
    · have he : (e, false) = s := by simpa [r15AffineForestNext, hs, hd] using h
      subst s
      simp [r15AffineForestFrom, r15AffineForestTo, hs, hd]
    · have he : (e, true) = s := by simpa [r15AffineForestNext, hs, hd] using h
      subst s
      simp [r15AffineForestFrom, r15AffineForestTo, hs, hd]
    · exact ih s (by simpa [r15AffineForestNext, hs, hd] using h)

theorem r15AffineForestNext_none_iff {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (es : List (Fin m)) :
    (r15AffineForestNext t es).1 = none ↔
      ∀ e ∈ es, (t (G.src e)).isSome = (t (G.dst e)).isSome := by
  induction es with
  | nil => simp [r15AffineForestNext]
  | cons e es ih =>
    cases hs : t (G.src e) <;> cases hd : t (G.dst e) <;>
      simp [r15AffineForestNext, hs, hd, ih]

def r15AffineForestExtend {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (s : r15AffineForestStep m) :
    r15AffineForestTable G root :=
  match t (r15AffineForestFrom G s) with
  | none => t
  | some p => r15AffineForestInsert t (r15AffineForestTo G s)
      (r15AffineWalkAppend p (r15AffineForestStepWalk G s))

def r15AffineForestMissing {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) : List (Fin n) :=
  (List.finRange n).filter (fun v => (t v).isNone)

theorem r15AffineForestMissing_mem {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (v : Fin n) :
    v ∈ r15AffineForestMissing t ↔ t v = none := by
  cases hv : t v <;> simp [r15AffineForestMissing, List.mem_finRange, hv]

theorem r15AffineForestMissing_insert {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (v : Fin n) (p : r15AffineWalk G root v) :
    r15AffineForestMissing (r15AffineForestInsert t v p) =
      (r15AffineForestMissing t).filter (fun w => decide (w ≠ v)) := by
  unfold r15AffineForestMissing
  rw [List.filter_filter]
  apply congrArg (fun f : Fin n → Bool => (List.finRange n).filter f)
  funext w
  by_cases hw : w = v
  · subst w
    simp
  · simp [r15AffineForestInsert, hw]

theorem r15AffineForestFilter_strict {α : Type} (xs : List α) (p : α → Bool)
    (a : α) (ha : a ∈ xs) (hp : p a = false) :
    (xs.filter p).length < xs.length := by
  have hle := List.length_filter_le p xs
  have hne : (xs.filter p).length ≠ xs.length := by
    intro he
    have hh := (List.length_filter_eq_length_iff.1 he) a ha
    simp [hp] at hh
  omega

/-- Actual strict visited growth, expressed by a decreasing missing-vertex list. -/
theorem r15AffineForestExtend_strict {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (s : r15AffineForestStep m)
    (hs : (t (r15AffineForestFrom G s)).isSome = true)
    (ht : t (r15AffineForestTo G s) = none) :
    (r15AffineForestMissing (r15AffineForestExtend t s)).length <
      (r15AffineForestMissing t).length := by
  cases hp : t (r15AffineForestFrom G s) with
  | none => simp [hp] at hs
  | some p =>
    simp only [r15AffineForestExtend, hp]
    rw [r15AffineForestMissing_insert]
    exact r15AffineForestFilter_strict _ _ (r15AffineForestTo G s)
      ((r15AffineForestMissing_mem t _).2 ht) (by simp)

/-- Fuel is finite. The correctness theorem below requires only missing-count fuel. -/
def r15AffineForestSaturate {n m : Nat} {G : r15AffineGraph n m} {root : Fin n} :
    Nat → r15AffineForestTable G root → r15AffineForestTable G root × Nat
  | 0, t => (t, 0)
  | k + 1, t =>
      let next := r15AffineForestNext t (List.finRange m)
      match next.1 with
      | none => (t, next.2)
      | some s =>
          let r := r15AffineForestSaturate k (r15AffineForestExtend t s)
          (r.1, next.2 + r.2)

def r15AffineForestClosed {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) : Prop :=
  ∀ e, (t (G.src e)).isSome = (t (G.dst e)).isSome

theorem r15AffineForestSaturate_closed {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (k : Nat) (t : r15AffineForestTable G root)
    (hk : (r15AffineForestMissing t).length ≤ k) :
    r15AffineForestClosed (r15AffineForestSaturate k t).1 := by
  induction k generalizing t with
  | zero =>
    have hm : r15AffineForestMissing t = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hall (v : Fin n) : (t v).isSome = true := by
      cases hv : t v with
      | none =>
        have hh := (r15AffineForestMissing_mem t v).2 hv
        simp [hm] at hh
      | some p => rfl
    intro e
    exact (hall _).trans (hall _).symm
  | succ k ih =>
    cases hn : (r15AffineForestNext t (List.finRange m)).1 with
    | none =>
      have hc := (r15AffineForestNext_none_iff t (List.finRange m)).1 hn
      simpa [r15AffineForestSaturate, hn] using
        (show r15AffineForestClosed t from fun e => hc e (List.mem_finRange e))
    | some s =>
      have hs := r15AffineForestNext_sound t (List.finRange m) s hn
      have hd := r15AffineForestExtend_strict t s hs.1 hs.2
      have hh := ih (r15AffineForestExtend t s) (by omega)
      simpa [r15AffineForestSaturate, hn] using hh

theorem r15AffineForestSaturate_scans {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (k : Nat) (t : r15AffineForestTable G root) :
    (r15AffineForestSaturate k t).2 ≤ k * m := by
  induction k generalizing t with
  | zero => simp [r15AffineForestSaturate]
  | succ k ih =>
    have hb := r15AffineForestNext_bound t (List.finRange m)
    simp only [List.length_finRange] at hb
    cases hn : (r15AffineForestNext t (List.finRange m)).1 with
    | none =>
      simp only [r15AffineForestSaturate, hn, Nat.succ_mul]
      omega
    | some s =>
      have hr := ih (r15AffineForestExtend t s)
      simp only [r15AffineForestSaturate, hn, Nat.succ_mul]
      omega

end Gat
end TreeCalculus
