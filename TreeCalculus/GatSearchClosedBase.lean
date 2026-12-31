/-
# Size envelopes before bounded proof search

All sizes count tree constructors, fuel is semantic recursion depth, and
`EvalC` counts actual tree evaluation steps. The equality result below is
about the original compiled program, including unequal and malformed trees.

* **`gsc14Eq_min`** bounds the first-order equality run by
  `40 * min (gcSz a) (gcSz b)`.
* **`gsc14Ap_out`** bounds every successful depth-`n` evaluator output by
  `(f.size + x.size) * 2 ^ (3 ^ n)`, without a compiled-program size term.

Not proved here. These prerequisites alone do not establish a checker or
search runtime bound, a compiled exact-size enumerator, or arena crossover.
-/
import TreeCalculus.GatSearchUpperBound

namespace TreeCalculus
namespace Gat

theorem gsc14Sz (t : Tree) : Tree.gcSz t = t.size := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [Tree.gcSz, Tree.size, ih]
  | fork a b ia ib => simp only [Tree.gcSz, Tree.size, ia, ib]

theorem gsc14Size_pos (t : Tree) : 0 < t.size := by
  cases t <;> simp [Tree.size] <;> omega

/-- First-operand cost for the actual original equality implementation. -/
theorem gsc14Eq_first : ∀ a b : Tree,
    Tree.gcRunLe gpwProg [.fork a b] gtEqF (gtBool (decide (a = b))) (40 * Tree.gcSz a)
  | .leaf, .leaf => by gc_run
  | .leaf, .stem _ => by gc_run
  | .leaf, .fork _ _ => by gc_run
  | .stem _, .leaf => by gc_run
  | .stem a, .stem b => by
    have ih := gsc14Eq_first a b
    simp only [Tree.stem.injEq]
    gc_run
  | .stem _, .fork _ _ => by gc_run
  | .fork _ _, .leaf => by gc_run
  | .fork _ _, .stem _ => by gc_run
  | .fork a1 a2, .fork b1 b2 => by
    have ih1 := gsc14Eq_first a1 b1
    have ih2 := gsc14Eq_first a2 b2
    have e : decide (Tree.fork a1 a2 = Tree.fork b1 b2) =
        (decide (a1 = b1) && decide (a2 = b2)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [e]
    gc_run

theorem gsc14Eq_min (a b : Tree) :
    Tree.gcRunLe gpwProg [.fork a b] gtEqF (gtBool (decide (a = b)))
      (40 * min (Tree.gcSz a) (Tree.gcSz b)) := by
  by_cases h : Tree.gcSz a ≤ Tree.gcSz b
  · simpa only [Nat.min_eq_left h] using gsc14Eq_first a b
  · simpa only [Nat.min_eq_right (by omega : Tree.gcSz b ≤ Tree.gcSz a)] using gsuEq_cost a b

theorem gsc14Eq_tree_min {a b r : Tree} {m : Nat}
    (h : Tree.EvalC (Tree.fxEntry gpwProg 0) (.fork a b) r m) :
    m ≤ 437 * (40 * min a.size b.size) + 18 := by
  obtain ⟨k, w, hc, hk⟩ := (gsc14Eq_min a b).toRunC
  have hv : Tree.gcVarsLe 30 gtEqF = true := by decide +kernel
  have hw := (Tree.gcRunC_le (P := gpwProg) (V := 30) (W := 437)
    (by omega) (by omega) (by decide +kernel) gsuProg_vars hc hv).2
  have he := gcEntry_sim (P := gpwProg) (f := 0) (body := gtEqF) rfl hc
  obtain ⟨_, hm⟩ := Tree.EvalC.det h he
  subst m
  have hmul := Nat.mul_le_mul_left 437 hk
  simp only [gsc14Sz] at hmul
  omega

/-- A successful depth-limited semantic evaluation has fewer than `3^n`
actual semantic calls. This is independent of the compiled interpreter. -/
theorem gsc14Ap_calls : ∀ (n : Nat) (f x v : Tree), Tree.ap n f x = some v →
    ∃ m, Tree.EvalC f x v m ∧ m < 3 ^ n := by
  intro n
  induction n with
  | zero => intro f x v h; simp [Tree.ap] at h
  | succ n ih =>
    intro f x v h
    have hp : 0 < 3 ^ n := Nat.pow_pos (by omega)
    match f, x with
    | .leaf, x =>
      simp only [Tree.ap, Option.some.injEq] at h
      subst v
      exact ⟨1, .leaf _, by rw [Nat.pow_succ]; omega⟩
    | .stem u, x =>
      simp only [Tree.ap, Option.some.injEq] at h
      subst v
      exact ⟨1, .stem _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork .leaf y, x =>
      simp only [Tree.ap, Option.some.injEq] at h
      subst v
      exact ⟨1, .k _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork (.stem a) b, x =>
      simp only [Tree.ap] at h
      cases ha : Tree.ap n a x with
      | none => simp [ha] at h
      | some ax =>
        cases hb : Tree.ap n b x with
        | none => simp [ha, hb] at h
        | some bx =>
          simp only [ha, hb] at h
          obtain ⟨m1, h1, b1⟩ := ih _ _ _ ha
          obtain ⟨m2, h2, b2⟩ := ih _ _ _ hb
          obtain ⟨m3, h3, b3⟩ := ih _ _ _ h
          exact ⟨_, .s h1 h2 h3, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .leaf =>
      simp only [Tree.ap, Option.some.injEq] at h
      subst v
      exact ⟨1, .tleaf _ _ _, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .stem u =>
      simp only [Tree.ap] at h
      obtain ⟨m, hm, bm⟩ := ih _ _ _ h
      exact ⟨_, .tstem hm, by rw [Nat.pow_succ]; omega⟩
    | .fork (.fork w a) b, .fork u z =>
      simp only [Tree.ap] at h
      cases hb : Tree.ap n b u with
      | none => simp [hb] at h
      | some bu =>
        simp only [hb] at h
        obtain ⟨m1, h1, b1⟩ := ih _ _ _ hb
        obtain ⟨m2, h2, b2⟩ := ih _ _ _ h
        exact ⟨_, .tfork h1 h2, by rw [Nat.pow_succ]; omega⟩

theorem gsc14Ap_out {n : Nat} {f x v : Tree} (h : Tree.ap n f x = some v) :
    v.size ≤ (f.size + x.size) * 2 ^ (3 ^ n) := by
  obtain ⟨m, hm, hb⟩ := gsc14Ap_calls n f x v h
  exact Nat.le_trans (gsuEval_size hm) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : m ≤ 3 ^ n)))

/-- Monotone input-size envelope for the interpreter's returned value. -/
theorem gsc14Ap_out_size {n f x v : Tree} {N F X : Nat}
    (hn : n.size ≤ N) (hf : f.size ≤ F) (hx : x.size ≤ X)
    (h : Tree.ap (gpwFuel n) f x = some v) :
    v.size ≤ (F + X) * 2 ^ (3 ^ N) := by
  have hFuel : gpwFuel n ≤ N := Nat.le_trans (gsuFuel_size n) hn
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 3) hFuel
  exact Nat.le_trans (gsc14Ap_out h) (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by omega : 0 < 2) hpow))

end Gat
end TreeCalculus
