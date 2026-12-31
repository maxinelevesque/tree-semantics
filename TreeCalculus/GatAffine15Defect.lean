/-
UNCOMPILED N2 source checkpoint; remote elaboration requires a parent slot grant.

# Computable odd-cycle certificates for failed reconstruction

Searching the finite edge list finds a fundamental closed walk with odd
parity exactly when the supplied-root-path reconstruction fails. The returned
edge determines an actual closed walk, not an assumed obstruction field.
Its length is at most `2*L+1` when every root path has length at most `L`.

Not proved here. The edge search is not a spanning-tree construction. The
certificate-size bound is a count of walk edges, not serialized tree size or
an operational runtime, allocation or peak-storage theorem.
-/
import TreeCalculus.GatAffine15Traversal

namespace TreeCalculus
namespace Gat

theorem r15AffineWalkLength_append {n m : Nat} {G : r15AffineGraph n m}
    {u v w : Fin n} (p : r15AffineWalk G u v) (q : r15AffineWalk G v w) :
    r15AffineWalkLength (r15AffineWalkAppend p q) =
      r15AffineWalkLength p + r15AffineWalkLength q := by
  induction p with
  | nil v => simp [r15AffineWalkAppend, r15AffineWalkLength]
  | forward e p ih => simp [r15AffineWalkAppend, r15AffineWalkLength, ih, Nat.add_assoc]
  | backward e p ih => simp [r15AffineWalkAppend, r15AffineWalkLength, ih, Nat.add_assoc]

theorem r15AffineWalkLength_reverse {n m : Nat} {G : r15AffineGraph n m}
    {u v : Fin n} (p : r15AffineWalk G u v) :
    r15AffineWalkLength (r15AffineWalkReverse p) = r15AffineWalkLength p := by
  induction p with
  | nil v => rfl
  | forward e p ih =>
    simp [r15AffineWalkReverse, r15AffineWalkLength_append, ih,
      r15AffineWalkLength, Nat.add_comm]
  | backward e p ih =>
    simp [r15AffineWalkReverse, r15AffineWalkLength_append, ih,
      r15AffineWalkLength, Nat.add_comm]

def r15AffineFundamentalCycle {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (e : Fin m) :
    r15AffineWalk G root root :=
  r15AffineWalkAppend (paths (G.src e))
    (.forward e (r15AffineWalkReverse (paths (G.dst e))))

theorem r15AffineFundamentalCycle_length {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v) (e : Fin m) :
    r15AffineWalkLength (r15AffineFundamentalCycle paths e) =
      r15AffineWalkLength (paths (G.src e)) +
        (1 + r15AffineWalkLength (paths (G.dst e))) := by
  simp [r15AffineFundamentalCycle, r15AffineWalkLength_append,
    r15AffineWalkLength, r15AffineWalkLength_reverse]

theorem r15AffineFundamentalCycle_bound {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v) (L : Nat)
    (hL : ∀ v, r15AffineWalkLength (paths v) ≤ L) (e : Fin m) :
    r15AffineWalkLength (r15AffineFundamentalCycle paths e) ≤ 2 * L + 1 := by
  rw [r15AffineFundamentalCycle_length]
  have hs := hL (G.src e)
  have ht := hL (G.dst e)
  omega

theorem r15AffineFundamentalCycle_even_iff {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (e : Fin m) :
    r15AffineWalkParity b (r15AffineFundamentalCycle paths e) = false ↔
      r15AffineXor (r15AffineWalkParity b (paths (G.src e)))
        (r15AffineWalkParity b (paths (G.dst e))) = b e := by
  simp only [r15AffineFundamentalCycle, r15AffineWalkParity_append,
    r15AffineWalkParity, r15AffineWalkParity_reverse]
  cases r15AffineWalkParity b (paths (G.src e)) <;>
    cases r15AffineWalkParity b (paths (G.dst e)) <;> cases b e <;> decide

def r15AffineFindDefect {n m : Nat} {G : r15AffineGraph n m} {root : Fin n}
    (paths : (v : Fin n) → r15AffineWalk G root v) (b : r15AffineOffset m) :
    Option (Fin m) :=
  (List.ofFn (fun e : Fin m => e)).find?
    (fun e => r15AffineWalkParity b (r15AffineFundamentalCycle paths e))

theorem r15AffineFindDefect_none_iff {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) :
    r15AffineFindDefect paths b = none ↔ r15AffinePathCriterion paths b := by
  rw [r15AffineFindDefect, List.find?_eq_none]
  constructor
  · intro h e
    have hp := h e (List.mem_ofFn.2 ⟨e, rfl⟩)
    apply (r15AffineFundamentalCycle_even_iff paths b e).1
    exact Bool.eq_false_iff.2 hp
  · intro h e _
    exact Bool.eq_false_iff.1 ((r15AffineFundamentalCycle_even_iff paths b e).2 (h e))

theorem r15AffineFindDefect_class_iff {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) :
    r15AffineFindDefect paths b = none ↔
      r15AffineClass G b = r15AffineClass G (r15AffineZero m) := by
  rw [r15AffineFindDefect_none_iff, r15AffineClass_zero_iff_reconstruct paths b false,
    r15AffineReconstruct_iff]

theorem r15AffineFindDefect_sound {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (e : Fin m) (h : r15AffineFindDefect paths b = some e) :
    r15AffineWalkParity b (r15AffineFundamentalCycle paths e) = true ∧
      ¬ ∃ x, r15AffineCompatible G b x := by
  have hp : r15AffineWalkParity b (r15AffineFundamentalCycle paths e) = true :=
    List.find?_some
      (p := fun f : Fin m => r15AffineWalkParity b (r15AffineFundamentalCycle paths f))
      (l := List.ofFn (fun f : Fin m => f)) (a := e) h
  refine ⟨hp, ?_⟩
  rintro ⟨x, hx⟩
  have hz := r15AffineWalkParity_of_compatible hx (r15AffineFundamentalCycle paths e)
  rw [r15AffineXor_self] at hz
  rw [hp] at hz
  cases hz

/-- Either the computed assignment works or a finite odd closed walk is found. -/
theorem r15AffineReconstruct_or_defect {n m : Nat} {G : r15AffineGraph n m}
    {root : Fin n} (paths : (v : Fin n) → r15AffineWalk G root v)
    (b : r15AffineOffset m) (seed : Bool) :
    r15AffineCompatible G b (r15AffineReconstruct paths b seed) ∨
      ∃ e, r15AffineFindDefect paths b = some e ∧
        r15AffineWalkParity b (r15AffineFundamentalCycle paths e) = true := by
  cases hs : r15AffineFindDefect paths b with
  | none =>
    exact Or.inl ((r15AffineReconstruct_iff paths b seed).2
      ((r15AffineFindDefect_none_iff paths b).1 hs))
  | some e =>
    exact Or.inr ⟨e, rfl, (r15AffineFindDefect_sound paths b e hs).1⟩

end Gat
end TreeCalculus
