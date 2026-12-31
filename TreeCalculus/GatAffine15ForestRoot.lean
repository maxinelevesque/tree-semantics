/-
UNCOMPILED N2 continuation. Connected-component discovery without a path oracle.
Each table value is an actual walk. Missing-count fuel proves closure, strict
growth proves at most n-1 additions, and a length-plus-missing invariant proves
every resulting path has length at most n-1.
-/
import TreeCalculus.GatAffine15ForestCore

namespace TreeCalculus
namespace Gat

theorem r15AffineForestExtend_present {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (s : r15AffineForestStep m)
    (v : Fin n) (hv : (t v).isSome = true) :
    ((r15AffineForestExtend t s) v).isSome = true := by
  cases hp : t (r15AffineForestFrom G s) with
  | none => simpa [r15AffineForestExtend, hp] using hv
  | some p =>
    by_cases he : v = r15AffineForestTo G s
    · subst v
      simp [r15AffineForestExtend, hp]
    · simpa [r15AffineForestExtend, hp, r15AffineForestInsert, he] using hv

theorem r15AffineForestSaturate_present {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (k : Nat) (t : r15AffineForestTable G root)
    (v : Fin n) (hv : (t v).isSome = true) :
    ((r15AffineForestSaturate k t).1 v).isSome = true := by
  induction k generalizing t with
  | zero => exact hv
  | succ k ih =>
    cases hn : (r15AffineForestNext t (List.finRange m)).1 with
    | none => simpa [r15AffineForestSaturate, hn] using hv
    | some s =>
      simpa [r15AffineForestSaturate, hn] using
        ih (r15AffineForestExtend t s) (r15AffineForestExtend_present t s v hv)

def r15AffineForestLengthInvariant {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (B : Nat) : Prop :=
  ∀ v p, t v = some p →
    r15AffineWalkLength p + (r15AffineForestMissing t).length ≤ B

theorem r15AffineForestExtend_length {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (t : r15AffineForestTable G root) (s : r15AffineForestStep m)
    (B : Nat) (hB : r15AffineForestLengthInvariant t B)
    (hs : (t (r15AffineForestFrom G s)).isSome = true)
    (ht : t (r15AffineForestTo G s) = none) :
    r15AffineForestLengthInvariant (r15AffineForestExtend t s) B := by
  have hdec := r15AffineForestExtend_strict t s hs ht
  cases hp : t (r15AffineForestFrom G s) with
  | none => simp [hp] at hs
  | some p =>
    have hlen := hB _ p hp
    intro v q hq
    by_cases he : v = r15AffineForestTo G s
    · subst v
      have hq' : r15AffineWalkAppend p (r15AffineForestStepWalk G s) = q := by
        simpa [r15AffineForestExtend, hp] using hq
      subst q
      rw [r15AffineWalkLength_append, r15AffineForestStepWalk_length]
      omega
    · have hold : t v = some q := by
        simpa [r15AffineForestExtend, hp, r15AffineForestInsert, he] using hq
      have hqbound := hB v q hold
      omega

theorem r15AffineForestSaturate_length {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (k : Nat) (t : r15AffineForestTable G root) (B : Nat)
    (hB : r15AffineForestLengthInvariant t B) :
    r15AffineForestLengthInvariant (r15AffineForestSaturate k t).1 B := by
  induction k generalizing t with
  | zero => exact hB
  | succ k ih =>
    cases hn : (r15AffineForestNext t (List.finRange m)).1 with
    | none => simpa [r15AffineForestSaturate, hn] using hB
    | some s =>
      have hs := r15AffineForestNext_sound t (List.finRange m) s hn
      simpa [r15AffineForestSaturate, hn] using
        ih (r15AffineForestExtend t s) (r15AffineForestExtend_length t s B hB hs.1 hs.2)

def r15AffineForestInitial {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :
    r15AffineForestTable G root :=
  r15AffineForestInsert (fun _ => none) root (.nil root)

theorem r15AffineForestInitial_missing {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) : (r15AffineForestMissing (r15AffineForestInitial G root)).length ≤ n - 1 := by
  have hs := r15AffineForestFilter_strict (List.finRange n)
    (fun v => ((r15AffineForestInitial G root) v).isNone) root
    (List.mem_finRange root) (by simp [r15AffineForestInitial])
  simp only [List.length_finRange] at hs
  have hr := root.isLt
  unfold r15AffineForestMissing
  omega

theorem r15AffineForestInitial_length {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) : r15AffineForestLengthInvariant (r15AffineForestInitial G root) (n - 1) := by
  intro v p hp
  by_cases he : v = root
  · subst v
    have hpath : r15AffineWalk.nil root = p := by
      simpa [r15AffineForestInitial] using hp
    subst p
    simpa [r15AffineWalkLength] using r15AffineForestInitial_missing G root
  · simp [r15AffineForestInitial, r15AffineForestInsert, he] at hp

def r15AffineForestRoot {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :
    r15AffineForestTable G root × Nat :=
  r15AffineForestSaturate (n - 1) (r15AffineForestInitial G root)

theorem r15AffineForestRoot_closed {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :
    r15AffineForestClosed (r15AffineForestRoot G root).1 :=
  r15AffineForestSaturate_closed _ _ (r15AffineForestInitial_missing G root)

theorem r15AffineForestRoot_present {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :
    ((r15AffineForestRoot G root).1 root).isSome = true :=
  r15AffineForestSaturate_present _ _ root (by simp [r15AffineForestInitial])

theorem r15AffineForestClosed_walk {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (t : r15AffineForestTable G root) (ht : r15AffineForestClosed t)
    {u v : Fin n} (p : r15AffineWalk G u v) : (t u).isSome = (t v).isSome := by
  induction p with
  | nil v => rfl
  | forward e p ih => exact (ht e).trans ih
  | backward e p ih => exact (ht e).symm.trans ih

/-- Discovery is exactly graph reachability, including reversed directed edges. -/
theorem r15AffineForestRoot_reachable {n m : Nat} (G : r15AffineGraph n m)
    (root v : Fin n) : ((r15AffineForestRoot G root).1 v).isSome = true ↔
      Nonempty (r15AffineWalk G root v) := by
  constructor
  · intro h
    exact ⟨((r15AffineForestRoot G root).1 v).get h⟩
  · rintro ⟨p⟩
    have he := r15AffineForestClosed_walk _ (r15AffineForestRoot_closed G root) p
    rw [r15AffineForestRoot_present G root] at he
    exact he.symm

theorem r15AffineForestRoot_length {n m : Nat} (G : r15AffineGraph n m)
    (root v : Fin n) (p : r15AffineWalk G root v)
    (hp : (r15AffineForestRoot G root).1 v = some p) : r15AffineWalkLength p ≤ n - 1 := by
  have h := r15AffineForestSaturate_length (n - 1) (r15AffineForestInitial G root) (n - 1)
    (r15AffineForestInitial_length G root) v p hp
  omega

/-- The previous connected residual is realized by computed option lookup. -/
def r15AffineForestConnectedPaths {n m : Nat} (G : r15AffineGraph n m) (root : Fin n)
    (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) :
    (v : Fin n) → r15AffineWalk G root v :=
  let table := (r15AffineForestRoot G root).1
  fun v => (table v).get ((r15AffineForestRoot_reachable G root v).2 (hconn v))

theorem r15AffineForestConnectedPaths_bound {n m : Nat} (G : r15AffineGraph n m)
    (root : Fin n) (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) (v : Fin n) :
    r15AffineWalkLength (r15AffineForestConnectedPaths G root hconn v) ≤ n - 1 := by
  apply r15AffineForestRoot_length G root v
  exact (Option.some_get _).symm

theorem r15AffineForestRoot_scans {n m : Nat} (G : r15AffineGraph n m) (root : Fin n) :
    (r15AffineForestRoot G root).2 ≤ (n - 1) * m := r15AffineForestSaturate_scans _ _

/-- Discharges the precise connected path-existence residual from checkpoint one. -/
theorem r15AffineForestConnected_residual {n m : Nat} (G : r15AffineGraph n m) (root : Fin n)
    (hconn : ∀ v, Nonempty (r15AffineWalk G root v)) :
    ∃ paths : (v : Fin n) → r15AffineWalk G root v,
      ∀ v, r15AffineWalkLength (paths v) ≤ n - 1 :=
  ⟨r15AffineForestConnectedPaths G root hconn,
    r15AffineForestConnectedPaths_bound G root hconn⟩

end Gat
end TreeCalculus
