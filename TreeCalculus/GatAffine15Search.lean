/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# A total finite affine solver, including disconnected graphs

All `2^n` vertex assignments are enumerated; a scan returns the first compatible
one. The proof returns the actual output assignment and proves completeness
against the independently defined edge constraints and the specified quotient
class. No choice, oracle, or assumed correctness field implements the solver.

The charge is the number of candidate checks, with a conservative `m` edge
comparisons per candidate. Enumeration, assignment representation, incidence
xor evaluation, allocation and peak storage are separate, unpriced operations.
This is not a polynomial-time algorithm or a compiled tree execution theorem.
-/
import TreeCalculus.GatAffine15Core

namespace TreeCalculus
namespace Gat

instance r15AffineCompatibleDecidable {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n) :
    Decidable (r15AffineCompatible G b x) :=
  inferInstanceAs (Decidable (∀ e : Fin m,
    r15AffineXor (x (G.src e)) (x (G.dst e)) = b e))

def r15AffineAssignments : (n : Nat) → List (r15AffineAssignment n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (r15AffineAssignments n).map (fun x => Fin.cases false x) ++
        (r15AffineAssignments n).map (fun x => Fin.cases true x)

theorem r15AffineAssignments_length (n : Nat) :
    (r15AffineAssignments n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [r15AffineAssignments, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem r15AffineAssignments_complete (n : Nat) (x : r15AffineAssignment n) :
    x ∈ r15AffineAssignments n := by
  induction n with
  | zero =>
    have he : x = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    simp [r15AffineAssignments, he]
  | succ n ih =>
    have ht := ih (fun i => x i.succ)
    have he (s : Bool) (hs : x 0 = s) :
        Fin.cases s (fun i => x i.succ) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hs.symm
      · rfl
    simp only [r15AffineAssignments, List.mem_append, List.mem_map]
    cases hs : x 0 with
    | false => exact Or.inl ⟨_, ht, he false hs⟩
    | true => exact Or.inr ⟨_, ht, he true hs⟩

/-- The second output counts candidate predicates actually evaluated. -/
def r15AffineScan {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    List (r15AffineAssignment n) → Option (r15AffineAssignment n) × Nat
  | [] => (none, 0)
  | x :: xs =>
      if r15AffineCompatible G b x then (some x, 1)
      else let rest := r15AffineScan G b xs; (rest.1, 1 + rest.2)

theorem r15AffineScan_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (xs : List (r15AffineAssignment n)) (x : r15AffineAssignment n)
    (h : (r15AffineScan G b xs).1 = some x) : r15AffineCompatible G b x := by
  induction xs generalizing x with
  | nil => cases h
  | cons y ys ih =>
    by_cases hy : r15AffineCompatible G b y
    · simp only [r15AffineScan, ite_eq_left hy, Option.some.injEq] at h
      exact h ▸ hy
    · simp only [r15AffineScan, ite_eq_right hy] at h
      exact ih x h

theorem r15AffineScan_none_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (xs : List (r15AffineAssignment n)) :
    (r15AffineScan G b xs).1 = none ↔
      ∀ x ∈ xs, ¬ r15AffineCompatible G b x := by
  induction xs with
  | nil => simp [r15AffineScan]
  | cons y ys ih =>
    by_cases hy : r15AffineCompatible G b y
    · simp [r15AffineScan, hy]
    · simp [r15AffineScan, hy, ih]

theorem r15AffineScan_visits_bound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (xs : List (r15AffineAssignment n)) :
    (r15AffineScan G b xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [r15AffineScan]
  | cons y ys ih =>
    by_cases hy : r15AffineCompatible G b y
    · simp [r15AffineScan, hy]
    · simp only [r15AffineScan, ite_eq_right hy, List.length_cons]
      omega

def r15AffineSolve {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    Option (r15AffineAssignment n) := (r15AffineScan G b (r15AffineAssignments n)).1

theorem r15AffineSolve_sound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) (x : r15AffineAssignment n)
    (h : r15AffineSolve G b = some x) : r15AffineCompatible G b x :=
  r15AffineScan_sound G b _ x h

theorem r15AffineSolve_none_iff {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffineSolve G b = none ↔ ¬ ∃ x, r15AffineCompatible G b x := by
  rw [r15AffineSolve, r15AffineScan_none_iff]
  constructor
  · rintro h ⟨x, hx⟩
    exact h x (r15AffineAssignments_complete n x) hx
  · intro h x _ hx
    exact h ⟨x, hx⟩

theorem r15AffineSolve_complete {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    (∃ x, r15AffineSolve G b = some x) ↔ ∃ x, r15AffineCompatible G b x := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, r15AffineSolve_sound G b x hx⟩
  · intro h
    cases hs : r15AffineSolve G b with
    | none => exact False.elim ((r15AffineSolve_none_iff G b).1 hs h)
    | some x => exact ⟨x, rfl⟩

/-- The exact compatibility/zero-class/computable-witness triangle. -/
theorem r15AffineClass_zero_iff_solve {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    r15AffineClass G b = r15AffineClass G (r15AffineZero m) ↔
      ∃ x, r15AffineSolve G b = some x := by
  rw [r15AffineClass_zero_iff, r15AffineSolve_complete]

def r15AffineSearchComparisons {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) : Nat :=
  (r15AffineScan G b (r15AffineAssignments n)).2 * m

theorem r15AffineSolve_bound {n m : Nat} (G : r15AffineGraph n m)
    (b : r15AffineOffset m) :
    (r15AffineScan G b (r15AffineAssignments n)).2 ≤ 2 ^ n ∧
      r15AffineSearchComparisons G b ≤ 2 ^ n * m := by
  have h := r15AffineScan_visits_bound G b (r15AffineAssignments n)
  rw [r15AffineAssignments_length] at h
  exact ⟨h, Nat.mul_le_mul_right m h⟩

end Gat
end TreeCalculus
