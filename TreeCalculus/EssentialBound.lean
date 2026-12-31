import TreeCalculus.Optimal

/-!
# Bounds in essential copies

`Tree.EvalP.cost_le` bounds work and result size by `2^k` for `k` copies, every
S step counted. `Tree.EvalE` counts only the essential copies: an S step on `z`
is free when one branch ignores `z`. This module asks what the essential count
bounds.

The obstacle is the routing step itself. In `x z (y z)` with `x` ignoring `z`,
both `x z` and `y z` still run on `z`, so an induction over the evaluation
charges the size of `z` twice, and nothing in `EvalE` says how large `x z` can
be without `z`. Since `x z` does not depend on `z`, I can run `x` on any other
argument instead, for instance a leaf; but the essential count of `x` on a leaf
need not be its count on `z`. It can differ (`argDep`): a tree can return the
same result at the same cost on every argument and make an essential copy on a
leaf and none on a stem.

So the bounds are proved for a count in which a free S step requires its
ignoring branch to be *uniform*: to evaluate with the same result, work,
copies and volume on every argument. `EvalU` is evaluation with its work, a
count of copies and their volume (the total size of the copied arguments). It
is nondeterministic: any S step may be counted as a copy, and an S step one of
whose branches is uniform may be left uncounted. Counting every S step is an
`EvalU` run (`EvalS.evalU`); the copies of every `EvalU` run are at least the
essential copies (`EvalU.evalE`), and its volume is at least the duplication
cost `EvalW` (`EvalU.evalW`).

* `EvalU`                        evaluation with work, copies and volume, in which an S step
                                 with a uniform branch may be free
* `EvalU.evalC`, `EvalU.eval`    the work is the cost of `EvalC`
* `EvalS.evalU`                  counting every S step is one such evaluation
* `uniform_ignores`, `EvalU.evalE`, `EvalU.evalW`   a uniform branch ignores its argument, so
                                 the copies are at least the essential copies and the volume
                                 at least the duplication cost
* `EvalU.size_le`                **the result has size at most `(|a| + |b|) · 2^copies`**
* `EvalU.cost_le`                **work plus three times the result's size is at most
                                 `2^copies · (3 (|a| + |b|) + 1)`**
* `EvalU.cost_le_volume`, `EvalU.size_le_volume`   **work plus three times the result's
                                 size is at most `3 (|a| + |b|) + 1 + 3 · volume`**: linear in
                                 the input plus the volume copied, with no exponential
* `EvalU.linear_of_no_copies`    with no counted copy, linear work and no growth
* `EvalU.poly_of_log_copies`     logarithmically many copies give polynomial work
* `routing_free`                 a routing step through `K` is free, where `EvalS` counts it
* `argDep`, `argDep_ignores`, `argDep_leaf`, `argDep_stem`   **a tree that ignores its
                                 argument and makes one essential copy on a leaf and none on a
                                 stem**
* `evalE_lt_evalU`               **so the essential count can be smaller than the copies of
                                 every `EvalU` run of the same evaluation**

Not proved: the same bounds for the essential count `EvalE` itself, or for the
duplication cost `EvalW`. The induction above fails at a routing step whose
ignoring branch makes fewer essential copies on the given argument than on a
leaf, and `argDep` shows such branches exist. I believe the bounds hold for
`EvalE` (a branch that ignores its argument cannot carry material from the
argument into its result without an essential copy, since material it has
inspected is consumed), but this is argued, not proved. The constant `3` in
place of the `2` of `Tree.EvalP.cost_le` is what the induction needs at a
uniform step, whose branch is run on a leaf of size `1`; I do not know whether
`2` suffices. The bounds in copies are exponential, so they give polynomial
work only for logarithmically many copies; `Tree.CopyIter` uses the bound in
volume instead.
-/

namespace TreeCalculus
namespace Tree

/-! ## Evaluation with uniform routing -/

/-- `EvalU a b r n c V`: applying `a` to `b` yields `r` in `n` steps, with `c`
copies of total volume `V`. An S step on `z` may always be counted, as a copy
of volume `size z` (`s`). It may be left uncounted when one of its branches is
uniform, evaluating with the same result, work, copies and volume on every
argument (`sl`, `sr`). -/
inductive EvalU : Tree → Tree → Tree → Nat → Nat → Nat → Prop where
  | leaf (z) : EvalU leaf z (stem z) 1 0 0
  | stem (u z) : EvalU (stem u) z (fork u z) 1 0 0
  | k (y z) : EvalU (fork leaf y) z y 1 0 0
  | s {x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3} :
      EvalU x z xz n1 c1 v1 → EvalU y z yz n2 c2 v2 → EvalU xz yz r n3 c3 v3 →
      EvalU (fork (stem x) y) z r (n1 + n2 + n3 + 1) (c1 + c2 + c3 + 1) (v1 + v2 + v3 + size z)
  | sl {x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3} :
      (∀ z', EvalU x z' xz n1 c1 v1) → EvalU y z yz n2 c2 v2 → EvalU xz yz r n3 c3 v3 →
      EvalU (fork (stem x) y) z r (n1 + n2 + n3 + 1) (c1 + c2 + c3) (v1 + v2 + v3)
  | sr {x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3} :
      EvalU x z xz n1 c1 v1 → (∀ z', EvalU y z' yz n2 c2 v2) → EvalU xz yz r n3 c3 v3 →
      EvalU (fork (stem x) y) z r (n1 + n2 + n3 + 1) (c1 + c2 + c3) (v1 + v2 + v3)
  | tleaf (w x y) : EvalU (fork (fork w x) y) leaf w 1 0 0
  | tstem {w x y u r n c v} :
      EvalU x u r n c v → EvalU (fork (fork w x) y) (stem u) r (n + 1) c v
  | tfork {w x y u v yu r n1 n2 c1 c2 v1 v2} :
      EvalU y u yu n1 c1 v1 → EvalU yu v r n2 c2 v2 →
      EvalU (fork (fork w x) y) (fork u v) r (n1 + n2 + 1) (c1 + c2) (v1 + v2)

theorem EvalU.cast {a b r : Tree} {n c v n' c' v' : Nat} (h : EvalU a b r n c v)
    (e1 : n = n') (e2 : c = c') (e3 : v = v') : EvalU a b r n' c' v' := by
  subst e1 e2 e3; exact h

/-- **The work is the cost of strict evaluation.** -/
theorem EvalU.evalC {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) : EvalC a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | @sl x y z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 => exact .s (ih1 z) ih2 ih3
  | @sr x y z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 => exact .s ih1 (ih2 z) ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalU.eval {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) : Eval a b r :=
  h.evalC.eval

/-- Every step costs at least one unit of work. -/
theorem EvalU.work_pos {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) : 1 ≤ n := by
  cases h <;> omega

/-- **Counting every S step is an `EvalU` run**, with the copies of `EvalS`. -/
theorem EvalS.evalU {a b r : Tree} {k : Nat} (h : EvalS a b r k) : ∃ n V, EvalU a b r n k V := by
  induction h with
  | leaf z => exact ⟨_, _, .leaf z⟩
  | stem u z => exact ⟨_, _, .stem u z⟩
  | k y z => exact ⟨_, _, .k y z⟩
  | s _ _ _ ih1 ih2 ih3 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    obtain ⟨_, _, h3⟩ := ih3
    exact ⟨_, _, .s h1 h2 h3⟩
  | tleaf w x y => exact ⟨_, _, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨_, _, h1⟩ := ih
    exact ⟨_, _, .tstem h1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, _, h1⟩ := ih1
    obtain ⟨_, _, h2⟩ := ih2
    exact ⟨_, _, .tfork h1 h2⟩

/-- A run with no copy at all is an `EvalU` run with no copy and no volume. -/
theorem EvalS.evalU_zero {a b r : Tree} {k : Nat} (h : EvalS a b r k) (h0 : k = 0) :
    ∃ n, EvalU a b r n 0 0 := by
  induction h with
  | leaf z => exact ⟨_, .leaf z⟩
  | stem u z => exact ⟨_, .stem u z⟩
  | k y z => exact ⟨_, .k y z⟩
  | s _ _ _ _ _ _ => omega
  | tleaf w x y => exact ⟨_, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨_, h1⟩ := ih h0
    exact ⟨_, .tstem h1⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨_, h1⟩ := ih1 (by omega)
    obtain ⟨_, h2⟩ := ih2 (by omega)
    exact ⟨_, .tfork h1 h2⟩

/-- **A uniform branch ignores its argument.** -/
theorem uniform_ignores {x xz : Tree} {n c v : Nat} (h : ∀ z', EvalU x z' xz n c v) :
    Ignores x := by
  intro z z' r m hm
  obtain ⟨e1, e2⟩ := (h z).evalC.det hm
  subst e1 e2
  exact (h z').evalC

/-- **The copies of an `EvalU` run are at least the essential copies.** -/
theorem EvalU.evalE {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    ∃ e, EvalE a b r e ∧ e ≤ c := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨0, .k y z, Nat.le_refl _⟩
  | @s x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2
    obtain ⟨e3, h3, l3⟩ := ih3
    by_cases hig : Ignores x ∨ Ignores y
    · exact ⟨_, .sr hig h1 h2 h3, by omega⟩
    · exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) h1 h2 h3, by omega⟩
  | @sl x y z _ _ _ _ _ _ _ _ _ _ _ _ hu _ _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1 z
    obtain ⟨e2, h2, l2⟩ := ih2
    obtain ⟨e3, h3, l3⟩ := ih3
    exact ⟨_, .sr (.inl (uniform_ignores hu)) h1 h2 h3, by omega⟩
  | @sr x y z _ _ _ _ _ _ _ _ _ _ _ _ _ hu _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2 z
    obtain ⟨e3, h3, l3⟩ := ih3
    exact ⟨_, .sr (.inr (uniform_ignores hu)) h1 h2 h3, by omega⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨e, h1, l⟩ := ih
    exact ⟨e, .tstem h1, l⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

/-- **The volume of an `EvalU` run is at least the duplication cost.** -/
theorem EvalU.evalW {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    ∃ w, EvalW a b r w ∧ w ≤ v := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, Nat.le_refl _⟩
  | stem u z => exact ⟨0, .stem u z, Nat.le_refl _⟩
  | k y z => exact ⟨0, .k y z, Nat.le_refl _⟩
  | @s x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2
    obtain ⟨e3, h3, l3⟩ := ih3
    by_cases hig : Ignores x ∨ Ignores y
    · exact ⟨_, .sr hig h1 h2 h3, by omega⟩
    · exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) h1 h2 h3, by omega⟩
  | @sl x y z _ _ _ _ _ _ _ _ _ _ _ _ hu _ _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1 z
    obtain ⟨e2, h2, l2⟩ := ih2
    obtain ⟨e3, h3, l3⟩ := ih3
    exact ⟨_, .sr (.inl (uniform_ignores hu)) h1 h2 h3, by omega⟩
  | @sr x y z _ _ _ _ _ _ _ _ _ _ _ _ _ hu _ ih1 ih2 ih3 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2 z
    obtain ⟨e3, h3, l3⟩ := ih3
    exact ⟨_, .sr (.inr (uniform_ignores hu)) h1 h2 h3, by omega⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y, Nat.le_refl _⟩
  | tstem _ ih =>
    obtain ⟨e, h1, l⟩ := ih
    exact ⟨e, .tstem h1, l⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨e1, h1, l1⟩ := ih1
    obtain ⟨e2, h2, l2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by omega⟩

/-! ## The size of the result -/

theorem size_s_arith {X Y R sx sy sz A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : X ≤ A * (sx + sz)) (h2 : Y ≤ B * (sy + sz)) (h3 : R ≤ C * (X + Y)) :
    R ≤ A * B * C * 2 * (sx + 1 + sy + 1 + sz) := by
  have l1 : C * X ≤ A * B * C * (sx + sz) := by
    calc C * X ≤ C * (A * (sx + sz)) := Nat.mul_le_mul_left C h1
      _ = A * C * (sx + sz) := by rw [← Nat.mul_assoc, Nat.mul_comm C A]
      _ ≤ A * B * C * (sx + sz) := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.mul_le_mul_left A (Nat.le_mul_of_pos_left C hB))
  have l2 : C * Y ≤ A * B * C * (sy + sz) := by
    calc C * Y ≤ C * (B * (sy + sz)) := Nat.mul_le_mul_left C h2
      _ = B * C * (sy + sz) := by rw [← Nat.mul_assoc, Nat.mul_comm C B]
      _ ≤ A * B * C * (sy + sz) := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.le_mul_of_pos_left _ hA)
  have e3 : C * (X + Y) = C * X + C * Y := Nat.mul_add _ _ _
  have fin : A * B * C * (sx + sz) + A * B * C * (sy + sz)
      ≤ A * B * C * 2 * (sx + 1 + sy + 1 + sz) := by
    rw [← Nat.mul_add, Nat.mul_assoc (A * B * C) 2]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem size_u_arith {X Y R sx sy sz A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : X ≤ A * (sx + 1)) (h2 : Y ≤ B * (sy + sz)) (h3 : R ≤ C * (X + Y)) :
    R ≤ A * B * C * (sx + 1 + sy + 1 + sz) := by
  have l1 : C * X ≤ A * B * C * (sx + 1) := by
    calc C * X ≤ C * (A * (sx + 1)) := Nat.mul_le_mul_left C h1
      _ = A * C * (sx + 1) := by rw [← Nat.mul_assoc, Nat.mul_comm C A]
      _ ≤ A * B * C * (sx + 1) := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.mul_le_mul_left A (Nat.le_mul_of_pos_left C hB))
  have l2 : C * Y ≤ A * B * C * (sy + sz) := by
    calc C * Y ≤ C * (B * (sy + sz)) := Nat.mul_le_mul_left C h2
      _ = B * C * (sy + sz) := by rw [← Nat.mul_assoc, Nat.mul_comm C B]
      _ ≤ A * B * C * (sy + sz) := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.le_mul_of_pos_left _ hA)
  have e3 : C * (X + Y) = C * X + C * Y := Nat.mul_add _ _ _
  have fin : A * B * C * (sx + 1) + A * B * C * (sy + sz)
      ≤ A * B * C * (sx + 1 + sy + 1 + sz) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem size_fork_arith {Y R sy su sv sw sx A B : Nat} (hA : 1 ≤ A)
    (h1 : Y ≤ A * (sy + su)) (h2 : R ≤ B * (Y + sv)) :
    R ≤ A * B * (sw + sx + 1 + sy + 1 + (su + sv + 1)) := by
  have l1 : B * Y ≤ A * B * (sy + su) := by
    calc B * Y ≤ B * (A * (sy + su)) := Nat.mul_le_mul_left B h1
      _ = A * B * (sy + su) := by rw [← Nat.mul_assoc, Nat.mul_comm B A]
  have l2 : B * sv ≤ A * B * sv := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left B hA)
  have e2 : B * (Y + sv) = B * Y + B * sv := Nat.mul_add _ _ _
  have fin : A * B * (sy + su) + A * B * sv ≤ A * B * (sw + sx + 1 + sy + 1 + (su + sv + 1)) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **The size of the result is at most `(|a| + |b|) · 2^copies`.** -/
theorem EvalU.size_le {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    size r ≤ 2 ^ c * (size a + size b) := by
  induction h with
  | leaf z => simp only [size]; omega
  | stem u z => simp only [size]; omega
  | k y z => simp only [size]; omega
  | @s x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    rw [show 2 ^ (c1 + c2 + c3 + 1) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * 2 by
      rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]]
    simp only [size] at ih1 ih2 ih3 ⊢
    exact size_s_arith Nat.one_le_two_pow Nat.one_le_two_pow ih1 ih2 ih3
  | @sl x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    have i1 := ih1 Tree.leaf
    rw [show 2 ^ (c1 + c2 + c3) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 by rw [Nat.pow_add, Nat.pow_add]]
    simp only [size] at i1 ih2 ih3 ⊢
    exact size_u_arith Nat.one_le_two_pow Nat.one_le_two_pow i1 ih2 ih3
  | @sr x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    have i2 := ih2 Tree.leaf
    rw [show 2 ^ (c1 + c2 + c3) = 2 ^ c2 * 2 ^ c1 * 2 ^ c3 by
      rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ c1)]]
    simp only [size] at ih1 i2 ih3 ⊢
    have := size_u_arith (sz := size z) Nat.one_le_two_pow Nat.one_le_two_pow
      i2 ih1 (by rw [Nat.add_comm]; exact ih3)
    rw [show size y + 1 + size x + 1 + size z = size x + 1 + size y + 1 + size z by omega] at this
    exact this
  | tleaf w x y => simp only [size]; omega
  | @tstem w x y u r n c v _ ih =>
    simp only [size] at ih ⊢
    have := Nat.mul_le_mul_left (2 ^ c) (show size x + size u ≤ size w + size x + 1 + size y + 1
      + (size u + 1) by omega)
    omega
  | @tfork w x y u v yu r n1 n2 c1 c2 v1 v2 _ _ ih1 ih2 =>
    rw [Nat.pow_add]
    simp only [size] at ih1 ih2 ⊢
    exact size_fork_arith Nat.one_le_two_pow ih1 ih2

/-! ## Work: exponential in the copies, linear in the volume -/

theorem cost_s3_arith {n1 n2 n3 X Y R P Q A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h1 : n1 + 3 * X ≤ A * P) (h2 : n2 + 3 * Y ≤ B * Q) (h3 : n3 + 3 * R ≤ C * (3 * X + 3 * Y + 1)) :
    n1 + n2 + n3 + 1 + 3 * R ≤ A * B * C * (P + Q + 2) := by
  have l1 : n1 + C * (3 * X) ≤ A * B * C * P := by
    calc n1 + C * (3 * X) ≤ C * (n1 + 3 * X) := Tree.add_mul_le hC
      _ ≤ C * (A * P) := Nat.mul_le_mul_left C h1
      _ = A * C * P := by rw [← Nat.mul_assoc, Nat.mul_comm C A]
      _ ≤ A * B * C * P := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.mul_le_mul_left A (Nat.le_mul_of_pos_left C hB))
  have l2 : n2 + C * (3 * Y) ≤ A * B * C * Q := by
    calc n2 + C * (3 * Y) ≤ C * (n2 + 3 * Y) := Tree.add_mul_le hC
      _ ≤ C * (B * Q) := Nat.mul_le_mul_left C h2
      _ = B * C * Q := by rw [← Nat.mul_assoc, Nat.mul_comm C B]
      _ ≤ A * B * C * Q := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.le_mul_of_pos_left _ hA)
  have m3 : C ≤ A * B * C := Nat.le_mul_of_pos_left C (Nat.mul_pos hA hB)
  have hP : 1 ≤ A * B * C := Nat.mul_pos (Nat.mul_pos hA hB) hC
  have e3 : C * (3 * X + 3 * Y + 1) = C * (3 * X) + C * (3 * Y) + C := by
    simp only [Nat.mul_add, Nat.mul_one]
  have e4 : A * B * C * (P + Q + 2) = A * B * C * P + A * B * C * Q + A * B * C * 2 := by
    simp only [Nat.mul_add]
  omega

theorem cost_fork3_arith {n1 n2 Y R P sv A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : n1 + 3 * Y ≤ A * P) (h2 : n2 + 3 * R ≤ B * (3 * Y + 3 * sv + 1)) :
    n1 + n2 + 1 + 3 * R ≤ A * B * (P + 3 * sv + 2) := by
  have l1 : n1 + B * (3 * Y) ≤ A * B * P := by
    calc n1 + B * (3 * Y) ≤ B * (n1 + 3 * Y) := Tree.add_mul_le hB
      _ ≤ B * (A * P) := Nat.mul_le_mul_left B h1
      _ = A * B * P := by rw [← Nat.mul_assoc, Nat.mul_comm B A]
  have m2 : B * (3 * sv + 1) ≤ A * B * (3 * sv + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left B hA)
  have hP : 1 ≤ A * B := Nat.mul_pos hA hB
  have e2 : B * (3 * Y + 3 * sv + 1) = B * (3 * Y) + B * (3 * sv + 1) := by
    rw [Nat.add_assoc, Nat.mul_add]
  have e4 : A * B * (P + 3 * sv + 2) = A * B * P + A * B * (3 * sv + 1) + A * B := by
    simp only [Nat.mul_add, Nat.mul_one]; omega
  omega

/-- **Work plus three times the result's size is at most
`2^copies · (3 (|a| + |b|) + 1)`.** With every S step counted this is
`Tree.EvalP.cost_le` with `3` in place of `2`; with uniform routing steps left
uncounted, the exponent is smaller. -/
theorem EvalU.cost_le {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    n + 3 * size r ≤ 2 ^ c * (3 * (size a + size b) + 1) := by
  induction h with
  | leaf z => simp only [size]; omega
  | stem u z => simp only [size]; omega
  | k y z => simp only [size]; omega
  | @s x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    rw [show 2 ^ (c1 + c2 + c3 + 1) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * 2 by
      rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]]
    simp only [size] at ih1 ih2 ih3 ⊢
    have ih3' : n3 + 3 * size r ≤ 2 ^ c3 * (3 * size xz + 3 * size yz + 1) := by
      rw [show 3 * size xz + 3 * size yz = 3 * (size xz + size yz) by omega]; exact ih3
    have := cost_s3_arith Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow ih1 ih2 ih3'
    have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2 * 2 ^ c3)
      (show 3 * (size x + size z) + 1 + (3 * (size y + size z) + 1) + 2
        ≤ 2 * (3 * (size x + 1 + size y + 1 + size z) + 1) by omega)
    rw [← Nat.mul_assoc] at hm
    omega
  | @sl x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    have i1 := ih1 Tree.leaf
    rw [show 2 ^ (c1 + c2 + c3) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 by rw [Nat.pow_add, Nat.pow_add]]
    simp only [size] at i1 ih2 ih3 ⊢
    have ih3' : n3 + 3 * size r ≤ 2 ^ c3 * (3 * size xz + 3 * size yz + 1) := by
      rw [show 3 * size xz + 3 * size yz = 3 * (size xz + size yz) by omega]; exact ih3
    have := cost_s3_arith Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow i1 ih2 ih3'
    have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2 * 2 ^ c3)
      (show 3 * (size x + 1) + 1 + (3 * (size y + size z) + 1) + 2
        ≤ 3 * (size x + 1 + size y + 1 + size z) + 1 by omega)
    omega
  | @sr x y z xz yz r n1 n2 n3 c1 c2 c3 v1 v2 v3 _ _ _ ih1 ih2 ih3 =>
    have i2 := ih2 Tree.leaf
    rw [show 2 ^ (c1 + c2 + c3) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 by rw [Nat.pow_add, Nat.pow_add]]
    simp only [size] at ih1 i2 ih3 ⊢
    have ih3' : n3 + 3 * size r ≤ 2 ^ c3 * (3 * size xz + 3 * size yz + 1) := by
      rw [show 3 * size xz + 3 * size yz = 3 * (size xz + size yz) by omega]; exact ih3
    have := cost_s3_arith Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow ih1 i2 ih3'
    have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2 * 2 ^ c3)
      (show 3 * (size x + size z) + 1 + (3 * (size y + 1) + 1) + 2
        ≤ 3 * (size x + 1 + size y + 1 + size z) + 1 by omega)
    omega
  | tleaf w x y => simp only [size]; omega
  | @tstem w x y u r n c v _ ih =>
    simp only [size] at ih ⊢
    have := Nat.mul_le_mul_left (2 ^ c)
      (show 3 * (size x + size u) + 1 + 1
        ≤ 3 * (size w + size x + 1 + size y + 1 + (size u + 1)) + 1 by omega)
    rw [Nat.mul_add (2 ^ c) (3 * (size x + size u) + 1) 1, Nat.mul_one] at this
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  | @tfork w x y u v yu r n1 n2 c1 c2 v1 v2 _ _ ih1 ih2 =>
    rw [Nat.pow_add]
    simp only [size] at ih1 ih2 ⊢
    have ih2' : n2 + 3 * size r ≤ 2 ^ c2 * (3 * size yu + 3 * size v + 1) := by
      rw [show 3 * size yu + 3 * size v = 3 * (size yu + size v) by omega]; exact ih2
    have := cost_fork3_arith Nat.one_le_two_pow Nat.one_le_two_pow ih1 ih2'
    have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2)
      (show 3 * (size y + size u) + 1 + 3 * size v + 2
        ≤ 3 * (size w + size x + 1 + size y + 1 + (size u + size v + 1)) + 1 by omega)
    omega

/-- **Work plus three times the result's size is at most `3 (|a| + |b|) + 1`
plus three times the volume copied.** No exponential: a copy costs the size
of what it copies, once. -/
theorem EvalU.cost_le_volume {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    n + 3 * size r ≤ 3 * (size a + size b) + 1 + 3 * v := by
  induction h with
  | leaf z => simp only [size]; omega
  | stem u z => simp only [size]; omega
  | k y z => simp only [size]; omega
  | s _ _ _ ih1 ih2 ih3 => simp only [size] at ih1 ih2 ih3 ⊢; omega
  | sl _ _ _ ih1 ih2 ih3 =>
    have := ih1 Tree.leaf
    simp only [size] at this ih2 ih3 ⊢; omega
  | sr _ _ _ ih1 ih2 ih3 =>
    have := ih2 Tree.leaf
    simp only [size] at ih1 this ih3 ⊢; omega
  | tleaf w x y => simp only [size]; omega
  | tstem _ ih => simp only [size] at ih ⊢; omega
  | tfork _ _ ih1 ih2 => simp only [size] at ih1 ih2 ⊢; omega

/-- The result is at most the input plus the volume copied. -/
theorem EvalU.size_le_volume {a b r : Tree} {n c v : Nat} (h : EvalU a b r n c v) :
    size r ≤ size a + size b + v := by
  have h1 := h.cost_le_volume
  have h2 := h.work_pos
  omega

/-- **With no counted copy, work is linear and the result no larger than the
input**, however many uniform routing steps the run takes. -/
theorem EvalU.linear_of_no_copies {a b r : Tree} {n v : Nat} (h : EvalU a b r n 0 v) :
    n + 3 * size r ≤ 3 * (size a + size b) + 1 ∧ size r ≤ size a + size b := by
  have h1 := h.cost_le
  have h2 := h.size_le
  simp only [Nat.pow_zero, Nat.one_mul] at h1 h2
  exact ⟨h1, h2⟩

/-- **Logarithmically many copies give polynomial work.** -/
theorem EvalU.poly_of_log_copies {a b r : Tree} {n c v d : Nat} (h : EvalU a b r n c v)
    (hlog : 2 ^ c ≤ (3 * (size a + size b) + 1) ^ d) :
    n ≤ (3 * (size a + size b) + 1) ^ (d + 1) := by
  have h1 := h.cost_le
  have h2 := Nat.mul_le_mul_right (3 * (size a + size b) + 1) hlog
  rw [Nat.pow_succ]
  omega

/-! ## Non-triviality

A routing step through a `K`-closure is free in `EvalU`, while `EvalS`
counts it. -/

/-- `S (K △) △ z = △ (△ z)`: the `K` branch is uniform, so the step is free. -/
theorem routing_free (z : Tree) :
    EvalU (fork (stem (fork leaf leaf)) leaf) z (stem (stem z)) 4 0 0 ∧
    EvalS (fork (stem (fork leaf leaf)) leaf) z (stem (stem z)) 1 := by
  refine ⟨.sl (fun _ => .k _ _) (.leaf _) (.leaf _), .s (.k _ _) (.leaf _) (.leaf _)⟩

/-! ## The essential count of an ignoring tree can depend on its argument

`argDep = S A (K △)` returns `R = △ △ (△ △)` in nine steps on every argument.
`A` triages the argument and picks one of three trees `F`, each applied to `△`
and each returning `R`: on a leaf `F = S x₁ y₁` with two branches that do not
ignore their argument (one essential copy, six steps), on a stem
`S (K P') (K (△ △))` (routing, five steps), on a fork `S (K (△ △)) (K (△ △))`
(routing, four steps). The triage costs one, two and three steps
respectively, which pads every path to nine. -/

namespace ArgDep

/-- The common result `△ △ (△ △)`. -/
def R : Tree := fork leaf (stem leaf)
/-- On a fork it returns `R` in three steps. -/
def P : Tree := fork (fork leaf leaf) (fork leaf (fork leaf R))
/-- `x₁`: a leaf gives `P` in one step; a stem takes two. -/
def x1 : Tree := fork (fork P leaf) leaf
def Q : Tree := fork leaf leaf
/-- `y₁`: a leaf gives `Q` in one step; a stem takes two. -/
def y1 : Tree := fork (fork Q leaf) leaf
def Fleaf : Tree := fork (stem x1) y1
/-- On a stem it returns `R` in two steps. -/
def P' : Tree := fork (fork leaf (fork leaf R)) leaf
def Fstem : Tree := fork (stem (fork leaf P')) (fork leaf (stem leaf))
def Ffork : Tree := fork (stem (fork leaf (stem leaf))) (fork leaf (stem leaf))
def A : Tree := fork (fork Fleaf (fork leaf Fstem)) (fork leaf (fork leaf Ffork))

theorem x1_not_ignores : ¬ Ignores x1 := by
  intro h
  have h1 := h leaf (stem leaf) _ _ (.tleaf _ _ _)
  cases (h1.det (.tstem (.leaf _))).2

theorem y1_not_ignores : ¬ Ignores y1 := by
  intro h
  have h1 := h leaf (stem leaf) _ _ (.tleaf _ _ _)
  cases (h1.det (.tstem (.leaf _))).2

theorem A_not_ignores : ¬ Ignores A := by
  intro h
  have h1 := h leaf (stem leaf) _ _ (.tleaf _ _ _)
  cases (h1.det (.tstem (.k _ _))).2

theorem idTr_not_ignores : ¬ Ignores (fork (fork leaf leaf) leaf) := by
  intro h
  have h1 := h leaf (stem leaf) _ _ (.tleaf _ _ _)
  cases (h1.det (.tstem (.leaf _))).2

theorem Fleaf_eval : EvalC Fleaf leaf R 6 :=
  .s (.tleaf _ _ _) (.tleaf _ _ _) (.tfork (.k _ _) (.k _ _))
theorem Fstem_eval : EvalC Fstem leaf R 5 :=
  .s (.k _ _) (.k _ _) (.tstem (.k _ _))
theorem Ffork_eval : EvalC Ffork leaf R 4 :=
  .s (.k _ _) (.k _ _) (.stem _ _)

theorem eval9 (z : Tree) : EvalC (fork (stem A) (fork leaf leaf)) z R 9 := by
  cases z with
  | leaf => exact .s (.tleaf _ _ _) (.k _ _) Fleaf_eval
  | stem u => exact .s (.tstem (.k _ _)) (.k _ _) Fstem_eval
  | fork u v => exact .s (.tfork (.k _ _) (.k _ _)) (.k _ _) Ffork_eval

end ArgDep

open ArgDep in
/-- `S A (K △)`: same result, same cost, on every argument. -/
def argDep : Tree := fork (stem A) (fork leaf leaf)

open ArgDep in
/-- **`argDep` ignores its argument.** -/
theorem argDep_ignores : Ignores argDep := by
  intro z z' r n h
  obtain ⟨rfl, rfl⟩ := h.det (eval9 z)
  exact eval9 z'

theorem k_ignores' (t : Tree) : Ignores (fork leaf t) := by
  intro z z' r n h
  cases h
  exact .k _ _

open ArgDep in
/-- **On a leaf it makes one essential copy**, and no other count is possible. -/
theorem argDep_leaf : EvalE argDep leaf R 1 ∧ ∀ e, EvalE argDep leaf R e → e = 1 := by
  have h : EvalE argDep leaf R 1 :=
    .sr (.inr (k_ignores' _)) (.tleaf _ _ _) (.k _ _)
      (.s x1_not_ignores y1_not_ignores (.tleaf _ _ _) (.tleaf _ _ _) (.tfork (.k _ _) (.k _ _)))
  exact ⟨h, fun e he => (he.det h).2⟩

open ArgDep in
/-- **On a stem it makes none.** -/
theorem argDep_stem (u : Tree) : EvalE argDep (stem u) R 0 ∧ ∀ e, EvalE argDep (stem u) R e → e = 0 := by
  have h : EvalE argDep (stem u) R 0 :=
    .sr (.inr (k_ignores' _)) (.tstem (.k _ _)) (.k _ _)
      (.sr (.inl (k_ignores' _)) (.k _ _) (.k _ _) (.tstem (.k _ _)))
  exact ⟨h, fun e he => (he.det h).2⟩

open ArgDep in
/-- Every `EvalU` run of `argDep` on a leaf counts a copy: its branch `A` is not
uniform, and the S step of `F = S x₁ y₁` has no uniform branch. -/
theorem argDep_leaf_copies {r : Tree} {n c v : Nat} (h : EvalU argDep leaf r n c v) : 1 ≤ c := by
  cases h with
  | s => omega
  | sl hu => exact (A_not_ignores (uniform_ignores hu)).elim
  | sr h1 _ h3 =>
    cases h1
    cases h3 with
    | s => omega
    | sl hu => exact (x1_not_ignores (uniform_ignores hu)).elim
    | sr _ hu => exact (y1_not_ignores (uniform_ignores hu)).elim

open ArgDep in
/-- **The essential count can be smaller than the copies of every `EvalU`
run.** Applied to `△ △`, the tree `S argDep I` (with `I` the triage identity)
makes no essential copy: `argDep` ignores its argument. But every `EvalU` run
counts at least one copy: leaving the top step uncounted requires a uniform
branch, and the only candidate, `argDep`, is uniform only if its run on a leaf,
which counts a copy, has the same count as its run on `△ △`. -/
theorem evalE_lt_evalU :
    EvalE (fork (stem argDep) (fork (fork leaf leaf) leaf)) (stem leaf) (stem leaf) 0 ∧
    (∃ n v, EvalU (fork (stem argDep) (fork (fork leaf leaf) leaf)) (stem leaf) (stem leaf) n 1 v) ∧
    ∀ r n c v, EvalU (fork (stem argDep) (fork (fork leaf leaf) leaf)) (stem leaf) r n c v →
      1 ≤ c := by
  refine ⟨.sr (.inl argDep_ignores) (argDep_stem leaf).1 (.tstem (.leaf _)) (.k _ _), ?_, ?_⟩
  · refine ⟨_, _, .s (.sr (.tstem (.k _ _)) (fun _ => .k _ _)
      (.sl (fun _ => .k _ _) (.k _ _) (.tstem (.k _ _)))) (.tstem (.leaf _)) (.k _ _)⟩
  · intro r n c v h
    cases h with
    | s => omega
    | sl hu =>
      have := argDep_leaf_copies (hu leaf)
      omega
    | sr _ hu => exact (idTr_not_ignores (uniform_ignores hu)).elim

end Tree
end TreeCalculus
