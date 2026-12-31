/-
# Copy-free runs cannot walk a numeral

`Tree.FixpointCopy` left one case open: the unpadded walk `stepP 0`, whose
specification forces only `2 k + 2` work on `num k`, below the three units per
input node that `EvalU.cost_le_volume` grants for free. Does some paid fixed
point of `stepP 0` run on every `num k` with no counted copy? No: not on every
`k`, not on infinitely many `k`, and on large `k` every run counts a copy. The
reason is a sharper potential, not the self-reference of the fixed point (the
proof uses a fixed point only as a diverging witness, `Ω = fixD idL`).

**The potential.** `pot t` charges three for every leaf and for every stem or
fork node, except the nodes whose (first) child is a numeral, which are free. So
`pot (num k) = 3` for every `k`, and `pot t ≤ 3 |t|`. Applied to `y`, a
numeral `num (m + 1)` becomes the closure `S (num (m - 1)) y` (or `K y`), whose
S step is free in `EvalU` only when `y` is uniform; a uniform family gives back
two units of potential more than it costs, and that pays for the step. Every
`EvalU` run with `c` counted copies satisfies
`n + pot r ≤ 2^c (pot a + pot b + 1)` (`bound_run`), and every uniform family
`n + pot r + 2 ≤ 2^c pot q` (`bound_uniform`); the two are proved together by
induction on the work (`pot_bound`). With volume `V` in place of the count,
`n + pot r ≤ pot a + pot b + 1 + 6 V` (`pot_boundV`). The cases that need more
than arithmetic are uniform families (one result, reached with the same work
on every argument) on trees that admit none; the one that matters is an S closure whose first branch is a numeral
(`not_const_numS`).

**Consequences on numerals.** A run of any tree `X` on `num k` with no counted
copy does at most `3 |X| + 1` work, whatever `k` (`copyfree_num`). So for every
`p`, `0` included, every run of a paid fixed point `X` of `stepP p` on `num k`
with `c` counted copies and volume `V` has `(3p + 2) k + 5 ≤ 2^c (pot X + 4)`
(`walk_copies_log`) and `(3p + 2) k + 1 ≤ pot X + 6 V` (`walk_volume`). A run
with no counted copy needs `(3p + 2) k + 1 ≤ pot X ≤ 3 |X|`
(`walk_copyfree_le`), so only finitely many `k` admit one; on `num (2 |X|)`
every run counts a copy (`walk_copies_pos`), and on
`num (2^m (3 |X| + 4))` every run counts at least `m + 2` (`walk_copies_ge`).
Paid fixed points of `stepP 0` exist (`walk0_nonvacuous`).

**The self-reproducing constant.** The heuristic of `Tree.FixpointCopy`'s note
asked for a tree `t` with `t z = t` for every `z`. One exists: `selfRep =
S (K ω) (K ω)` of size 38, with `ω w = S (K w) (K w)`, returns itself on every
argument in 13 steps with one counted copy, uniformly (`selfRep_uniform`). Every
run of it counts a copy (`selfRep_every_run`), and no uniform family that
returns its own tree is copy-free (`uniform_self_copies`).

* `isNum`, `wt`, `pot`, `pot_num`, `pot_ge`, `pot_le`   the potential; numerals cost `3`
* `not_const_leaf`, `not_const_stem`, `not_const_num`, `not_const_numS`   trees that are not
                                  constants: leaves, stems, numerals, S closures headed by a numeral
* `pot_bound`, `bound_run`, `bound_uniform`, `copyfree_bound`   **work against the potential,
                                  exponential in the counted copies; a uniform family gives back two**
* `num_bound`, `copyfree_num`     **on a numeral, a copy-free run does at most `3 |X| + 1` work**
* `walk_copies_log`, `walk_copyfree_le`, `walk_copies_pos`, `walk_copies_ge`   **paid fixed
                                  points of `stepP p`, `p = 0` included: copies grow at least like
                                  `log₂ k − log₂ (3 |X| + 4)`, and no run on `num (2 |X|)` is
                                  copy-free**
* `pot_boundV`, `walk_volume`     **the volume bound, now also for `p = 0`**
* `walk0_nonvacuous`             a paid fixed point of `stepP 0` exists and finishes on every numeral
* `sk1`, `sk2`, `om`, `selfRep`, `selfRep_uniform`, `selfRep_const`, `selfRep_every_run`,
  `uniform_self_copies`           a self-reproducing constant; it copies on every run

Not proved here. The logarithmic lower bound is not matched: the only upper
bound proved for a walk is `X2_copies` (`k / 2 + 1` copies on `num k`, for
`stepP 1`), and whether some paid fixed point gets by with `O(log k)` copies is
open. The bounds are for numerals. On other arguments
a copy-free run can presumably do work linear in the argument, since the
argument may be a program (`S I (K △)`, with `I` the triage identity, runs its
argument on a leaf); I have not formalized such an example, nor characterized
which arguments, beyond numerals, carry no work. The constants (`3` per node,
`6` per unit of volume, the `2` given back by a uniform family) are what the
induction needs; I do not know whether they are tight. I did not prove that
`selfRep` is the smallest self-reproducing constant. Everything is about
`EvalU` and `EvalC`, not disp's evaluator. `EvalU` is nondeterministic: every
lower bound here holds for every run.
-/
import TreeCalculus.FixpointCopy

namespace TreeCalculus
namespace Tree
namespace CopyFreeFix
open FixpointCopy SymM GradedLob

/-! ## A potential that does not charge numerals -/

/-- `isNum t` holds when `t = num m` for some `m`: a chain of stems over a leaf. -/
def isNum : Tree → Bool
  | leaf => true
  | stem u => isNum u
  | fork _ _ => false

/-- The weight of a stem or fork node whose (first) child is `u`: nothing when
`u` is a numeral, three otherwise. -/
def wt (u : Tree) : Nat := if isNum u = true then 0 else 3

/-- **The potential**: three for every leaf, and three for every stem or fork
node except those whose (first) child is a numeral. So a numeral costs three
whatever its length, and so does `K t` beyond `t`. -/
def pot : Tree → Nat
  | leaf => 3
  | stem u => pot u + wt u
  | fork u v => pot u + pot v + wt u

theorem wt_leaf : wt leaf = 0 := rfl
theorem wt_stem (u : Tree) : wt (stem u) = wt u := rfl
theorem wt_fork (u v : Tree) : wt (fork u v) = 3 := rfl
theorem wt_le (u : Tree) : wt u ≤ 3 := by unfold wt; split <;> omega

theorem wt_of_not {u : Tree} (h : isNum u = false) : wt u = 3 := by simp [wt, h]

theorem isNum_num : ∀ k, isNum (num k) = true
  | 0 => rfl
  | k + 1 => isNum_num k

theorem pot_num : ∀ k, pot (num k) = 3
  | 0 => rfl
  | k + 1 => by
    show pot (num k) + wt (num k) = 3
    simp [wt, isNum_num k, pot_num k]

theorem pot_ge : ∀ t, 3 ≤ pot t
  | leaf => Nat.le_refl _
  | stem u => by have := pot_ge u; simp only [pot]; omega
  | fork u v => by have := pot_ge u; simp only [pot]; omega

theorem pot_le : ∀ t, pot t ≤ 3 * size t
  | leaf => Nat.le_refl _
  | stem u => by have := pot_le u; have := wt_le u; simp only [pot, size]; omega
  | fork u v => by
    have := pot_le u; have := pot_le v; have := wt_le u; simp only [pot, size]; omega

theorem size_pos : ∀ t, 1 ≤ size t
  | leaf => Nat.le_refl _
  | stem _ => by simp only [size]; omega
  | fork _ _ => by simp only [size]; omega

theorem isNum_eq : ∀ {x : Tree}, isNum x = true → ∃ m, x = num m
  | leaf, _ => ⟨0, rfl⟩
  | stem u, h => by
    obtain ⟨m, e⟩ := isNum_eq (x := u) h
    exact ⟨m + 1, by rw [e]; rfl⟩
  | fork _ _, h => by simp [isNum] at h

/-! ## Trees that do not return a constant -/

theorem not_const_leaf {r : Tree} (h : ∀ z, Eval leaf z r) : False := by
  have e1 := (h leaf).det (.leaf _)
  have e2 := (h (stem leaf)).det (.leaf _)
  rw [e1] at e2
  simp at e2

theorem not_const_stem {u r : Tree} (h : ∀ z, Eval (stem u) z r) : False := by
  have e1 := (h leaf).det (.stem _ _)
  have e2 := (h (stem leaf)).det (.stem _ _)
  rw [e1] at e2
  simp at e2

/-- A numeral returns its argument inside its result, so it is never a constant. -/
theorem not_const_num {x r : Tree} (hx : isNum x = true) (h : ∀ z, Eval x z r) : False := by
  cases x with
  | leaf => exact not_const_leaf h
  | stem u => exact not_const_stem h
  | fork _ _ => simp [isNum] at hx

/-- `Ω = fixD idL` diverges on every argument. -/
theorem omega_diverges {x r : Tree} (h : Eval (fixD idL) x r) : False :=
  fixD_idL_diverges _ _ _ h.evalD.disp.choose_spec

/-- **An S-closure whose first branch is a numeral is never a constant.** On
`S △ y` the argument reappears in the result; on `S (K) y = S (△ △) y` the
result is the argument; on `S (num (m + 2)) y` the argument is applied, and
`Ω` diverges. -/
theorem not_const_numS {x y r : Tree} (hx : isNum x = true)
    (h : ∀ z, Eval (fork (stem x) y) z r) : False := by
  obtain ⟨m, rfl⟩ := isNum_eq hx
  match m with
  | 0 =>
    have key : ∀ z, ∃ yz, r = fork z yz := fun z => by
      cases h z with
      | s h1 _ h3 =>
        cases h1
        cases h3
        exact ⟨_, rfl⟩
    obtain ⟨_, e1⟩ := key leaf
    obtain ⟨_, e2⟩ := key (stem leaf)
    rw [e1] at e2
    simp at e2
  | 1 =>
    have key : ∀ z, r = z := fun z => by
      cases h z with
      | s h1 _ h3 =>
        cases h1
        cases h3
        rfl
    have e := (key leaf).symm.trans (key (stem leaf))
    simp at e
  | m + 2 =>
    cases h (fixD idL) with
    | s h1 _ h3 =>
      cases h1
      cases h3 with
      | s _ h2' _ => exact omega_diverges h2'

/-! ## Arithmetic -/

theorem s3_arith {n1 n2 n3 X Y R P Q A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h1 : n1 + X ≤ A * P) (h2 : n2 + Y ≤ B * Q) (h3 : n3 + R ≤ C * (X + Y + 1)) :
    n1 + n2 + n3 + 1 + R ≤ A * B * C * (P + Q + 2) := by
  have l1 : n1 + C * X ≤ A * B * C * P := by
    calc n1 + C * X ≤ C * (n1 + X) := Tree.add_mul_le hC
      _ ≤ C * (A * P) := Nat.mul_le_mul_left C h1
      _ = A * C * P := by rw [← Nat.mul_assoc, Nat.mul_comm C A]
      _ ≤ A * B * C * P := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.mul_le_mul_left A (Nat.le_mul_of_pos_left C hB))
  have l2 : n2 + C * Y ≤ A * B * C * Q := by
    calc n2 + C * Y ≤ C * (n2 + Y) := Tree.add_mul_le hC
      _ ≤ C * (B * Q) := Nat.mul_le_mul_left C h2
      _ = B * C * Q := by rw [← Nat.mul_assoc, Nat.mul_comm C B]
      _ ≤ A * B * C * Q := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.le_mul_of_pos_left _ hA)
  have m3 : C ≤ A * B * C := Nat.le_mul_of_pos_left C (Nat.mul_pos hA hB)
  have hP : 1 ≤ A * B * C := Nat.mul_pos (Nat.mul_pos hA hB) hC
  have e3 : C * (X + Y + 1) = C * X + C * Y + C := by simp only [Nat.mul_add, Nat.mul_one]
  have e4 : A * B * C * (P + Q + 2) = A * B * C * P + A * B * C * Q + A * B * C * 2 := by
    simp only [Nat.mul_add]
  omega

/-- The S step with a uniform branch: the uniform branch (second hypothesis)
gives back two units more than it costs. -/
theorem u_arith {n1 n2 n3 X Y R P Q A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (h1 : n1 + X ≤ A * P) (h2 : n2 + Y + 2 ≤ B * Q) (h3 : n3 + R ≤ C * (X + Y + 1)) :
    n1 + n2 + n3 + 1 + R ≤ A * B * C * (P + Q) := by
  have l1 : n1 + C * X ≤ A * B * C * P := by
    calc n1 + C * X ≤ C * (n1 + X) := Tree.add_mul_le hC
      _ ≤ C * (A * P) := Nat.mul_le_mul_left C h1
      _ = A * C * P := by rw [← Nat.mul_assoc, Nat.mul_comm C A]
      _ ≤ A * B * C * P := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.mul_le_mul_left A (Nat.le_mul_of_pos_left C hB))
  have l2 : n2 + C * (Y + 2) ≤ A * B * C * Q := by
    calc n2 + C * (Y + 2) ≤ C * (n2 + (Y + 2)) := Tree.add_mul_le hC
      _ ≤ C * (B * Q) := Nat.mul_le_mul_left C (by omega)
      _ = B * C * Q := by rw [← Nat.mul_assoc, Nat.mul_comm C B]
      _ ≤ A * B * C * Q := Nat.mul_le_mul_right _ (by
          rw [Nat.mul_assoc A B C]
          exact Nat.le_mul_of_pos_left _ hA)
  have e2 : C * (Y + 2) = C * Y + C * 2 := Nat.mul_add _ _ _
  have e3 : C * (X + Y + 1) = C * X + C * Y + C := by simp only [Nat.mul_add, Nat.mul_one]
  have e4 : A * B * C * (P + Q) = A * B * C * P + A * B * C * Q := Nat.mul_add _ _ _
  omega

theorem f_arith {n1 n2 Y R P S A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : n1 + Y ≤ A * P) (h2 : n2 + R ≤ B * (Y + S + 1)) :
    n1 + n2 + 1 + R ≤ A * B * (P + S + 2) := by
  have l1 : n1 + B * Y ≤ A * B * P := by
    calc n1 + B * Y ≤ B * (n1 + Y) := Tree.add_mul_le hB
      _ ≤ B * (A * P) := Nat.mul_le_mul_left B h1
      _ = A * B * P := by rw [← Nat.mul_assoc, Nat.mul_comm B A]
  have m2 : B * (S + 1) ≤ A * B * (S + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left B hA)
  have hP : 1 ≤ A * B := Nat.mul_pos hA hB
  have e2 : B * (Y + S + 1) = B * Y + B * (S + 1) := by rw [Nat.add_assoc, Nat.mul_add]
  have e4 : A * B * (P + S + 2) = A * B * P + A * B * (S + 1) + A * B := by
    simp only [Nat.mul_add, Nat.mul_one]; omega
  omega

theorem pow3 (c1 c2 c3 : Nat) : 2 ^ (c1 + c2 + c3) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 := by
  rw [Nat.pow_add, Nat.pow_add]

theorem pow3s (c1 c2 c3 : Nat) : 2 ^ (c1 + c2 + c3 + 1) = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * 2 := by
  rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]

/-! ## The bound -/

/-- **Work plus the potential of the result, against the potentials of the
inputs, exponentially in the counted copies; and a uniform family gives back
two units.** Proved together by induction on the work. -/
theorem pot_bound : ∀ N : Nat,
    (∀ {a b r : Tree} {n c V : Nat}, EvalU a b r n c V → n ≤ N →
      n + pot r ≤ 2 ^ c * (pot a + pot b + 1)) ∧
    (∀ {q r : Tree} {n c V : Nat}, (∀ z, EvalU q z r n c V) → n ≤ N →
      n + pot r + 2 ≤ 2 ^ c * pot q)
  | 0 => ⟨fun h hn => absurd h.work_pos (by omega),
      fun h hn => absurd (h leaf).work_pos (by omega)⟩
  | N + 1 => by
    obtain ⟨ihM, ihU⟩ := pot_bound N
    have h1A : ∀ c : Nat, 1 ≤ 2 ^ c := fun _ => Nat.one_le_two_pow
    refine ⟨fun {a b r n c V} h hn => ?_, fun {q r n c V} hq hn => ?_⟩
    · cases h with
      | leaf _ =>
        have := wt_le b
        simp only [pot, Nat.pow_zero, Nat.one_mul]
        omega
      | stem u z =>
        simp only [pot, Nat.pow_zero, Nat.one_mul]
        omega
      | k y z =>
        simp only [pot, wt_leaf, Nat.pow_zero, Nat.one_mul]
        omega
      | @s x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihM h2 (by omega)
        have i3 := ihM h3 (by omega)
        have l := s3_arith (h1A c1) (h1A c2) (h1A c3) i1 i2 i3
        rw [pow3s]
        have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2 * 2 ^ c3)
          (show pot x + pot b + 1 + (pot y + pot b + 1) + 2
            ≤ 2 * (pot (fork (stem x) y) + pot b + 1) by
              have := pot_ge x; have := pot_ge y
              simp only [pot, wt_stem]; omega)
        rw [← Nat.mul_assoc] at hm
        omega
      | @sl x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihU h1 (by omega)
        have i2 := ihM h2 (by omega)
        have i3 := ihM h3 (by omega)
        have l := u_arith (h1A c2) (h1A c1) (h1A c3) i2 i1
          (show n3 + pot r ≤ 2 ^ c3 * (pot yz + pot xz + 1) by
            rw [Nat.add_comm (pot yz) (pot xz)]; exact i3)
        rw [pow3, Nat.mul_comm (2 ^ c1) (2 ^ c2)]
        have hm := Nat.mul_le_mul_left (2 ^ c2 * 2 ^ c1 * 2 ^ c3)
          (show pot y + pot b + 1 + pot x ≤ pot (fork (stem x) y) + pot b + 1 by
              simp only [pot, wt_stem]; omega)
        omega
      | @sr x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihU h2 (by omega)
        have i3 := ihM h3 (by omega)
        have l := u_arith (h1A c1) (h1A c2) (h1A c3) i1 i2 i3
        rw [pow3]
        have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2 * 2 ^ c3)
          (show pot x + pot b + 1 + pot y ≤ pot (fork (stem x) y) + pot b + 1 by
              simp only [pot, wt_stem]; omega)
        omega
      | tleaf w x y =>
        simp only [pot, wt_fork, Nat.pow_zero, Nat.one_mul]
        omega
      | @tstem w x y u r n c v h1 =>
        have i1 := ihM h1 (by omega)
        have hm := Nat.mul_le_mul_left (2 ^ c)
          (show pot x + pot u + 1 + 1 ≤ pot (fork (fork w x) y) + pot (stem u) + 1 by
              simp only [pot, wt_fork]; omega)
        rw [Nat.mul_add (2 ^ c) (pot x + pot u + 1) 1, Nat.mul_one] at hm
        have := h1A c
        omega
      | @tfork w x y u v yu r n1 n2 c1 c2 v1 v2 h1 h2 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihM h2 (by omega)
        have l := f_arith (h1A c1) (h1A c2) i1 i2
        rw [Nat.pow_add]
        have hm := Nat.mul_le_mul_left (2 ^ c1 * 2 ^ c2)
          (show pot y + pot u + 1 + pot v + 2 ≤ pot (fork (fork w x) y) + pot (fork u v) + 1 by
              have := pot_ge w
              simp only [pot, wt_fork]; omega)
        omega
    · match q, hq with
      | leaf, hq => exact (not_const_leaf fun z => (hq z).eval).elim
      | stem u, hq => exact (not_const_stem fun z => (hq z).eval).elim
      | fork leaf y, hq =>
        have h := hq leaf
        cases h
        simp only [pot, wt_leaf, Nat.pow_zero, Nat.one_mul]
        omega
      | fork (fork w x) y, hq =>
        have h1 := (hq leaf).evalC
        have h2 := (hq (stem leaf)).evalC
        cases h1
        cases h2 with
        | tstem h' => have := evalC_pos h'; omega
      | fork (stem x) y, hq =>
        have hx : isNum x = false := by
          cases e : isNum x
          · rfl
          · exact (not_const_numS e fun z => (hq z).eval).elim
        have hpq : pot (fork (stem x) y) = pot x + pot y + 6 := by
          simp only [pot, wt_stem, wt_of_not hx]; omega
        rw [hpq]
        have h := hq leaf
        cases h with
        | @s _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihM h1 (by omega)
          have i2 := ihM h2 (by omega)
          have i3 := ihM h3 (by omega)
          have l := s3_arith (h1A c1) (h1A c2) (h1A c3) i1 i2 i3
          rw [pow3s]
          have hK : 1 ≤ 2 ^ c1 * 2 ^ c2 * 2 ^ c3 :=
            Nat.mul_pos (Nat.mul_pos (h1A c1) (h1A c2)) (h1A c3)
          have := pot_ge x; have := pot_ge y
          have e : 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * 2 * (pot x + pot y + 6)
              = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * (pot x + pot leaf + 1 + (pot y + pot leaf + 1) + 2)
                + 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * (pot x + pot y + 2) := by
            rw [← Nat.mul_add, Nat.mul_assoc]
            congr 1
            simp only [pot]
            omega
          have := Nat.le_mul_of_pos_left (pot x + pot y + 2) hK
          omega
        | @sl _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihU h1 (by omega)
          have i2 := ihM h2 (by omega)
          have i3 := ihM h3 (by omega)
          have l := u_arith (h1A c2) (h1A c1) (h1A c3) i2 i1
            (show n3 + pot r ≤ 2 ^ c3 * (pot yz + pot xz + 1) by
              rw [Nat.add_comm (pot yz) (pot xz)]; exact i3)
          rw [pow3, Nat.mul_comm (2 ^ c1) (2 ^ c2)]
          have hK : 1 ≤ 2 ^ c2 * 2 ^ c1 * 2 ^ c3 :=
            Nat.mul_pos (Nat.mul_pos (h1A c2) (h1A c1)) (h1A c3)
          have e : 2 ^ c2 * 2 ^ c1 * 2 ^ c3 * (pot x + pot y + 6)
              = 2 ^ c2 * 2 ^ c1 * 2 ^ c3 * (pot y + pot leaf + 1 + pot x)
                + 2 ^ c2 * 2 ^ c1 * 2 ^ c3 * 2 := by
            rw [← Nat.mul_add]
            congr 1
            simp only [pot]
            omega
          omega
        | @sr _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihM h1 (by omega)
          have i2 := ihU h2 (by omega)
          have i3 := ihM h3 (by omega)
          have l := u_arith (h1A c1) (h1A c2) (h1A c3) i1 i2 i3
          rw [pow3]
          have hK : 1 ≤ 2 ^ c1 * 2 ^ c2 * 2 ^ c3 :=
            Nat.mul_pos (Nat.mul_pos (h1A c1) (h1A c2)) (h1A c3)
          have e : 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * (pot x + pot y + 6)
              = 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * (pot x + pot leaf + 1 + pot y)
                + 2 ^ c1 * 2 ^ c2 * 2 ^ c3 * 2 := by
            rw [← Nat.mul_add]
            congr 1
            simp only [pot]
            omega
          omega

/-- **Every `EvalU` run**: `n + pot r ≤ 2^c (pot a + pot b + 1)`. -/
theorem bound_run {a b r : Tree} {n c V : Nat} (h : EvalU a b r n c V) :
    n + pot r ≤ 2 ^ c * (pot a + pot b + 1) :=
  (pot_bound n).1 h (Nat.le_refl _)

/-- **Every uniform family** (one result, work, count and volume on every
argument) gives back two units: `n + pot r + 2 ≤ 2^c pot q`. Such families
exist: `K t` on every argument, and `selfRep_uniform`. -/
theorem bound_uniform {q r : Tree} {n c V : Nat} (h : ∀ z, EvalU q z r n c V) :
    n + pot r + 2 ≤ 2 ^ c * pot q :=
  (pot_bound n).2 h (Nat.le_refl _)

/-- **A run with no counted copy**: `n + pot r ≤ pot a + pot b + 1`. -/
theorem copyfree_bound {a b r : Tree} {n V : Nat} (h : EvalU a b r n 0 V) :
    n + pot r ≤ pot a + pot b + 1 := by
  have := bound_run h
  simp only [Nat.pow_zero, Nat.one_mul] at this
  exact this

/-- **On a numeral, every run with `c` counted copies has
`n + pot r ≤ 2^c (pot X + 4)`, whatever the length of the numeral.** -/
theorem num_bound {X r : Tree} {k n c V : Nat} (h : EvalU X (num k) r n c V) :
    n + pot r ≤ 2 ^ c * (pot X + 4) := by
  have := bound_run h
  rw [pot_num] at this
  exact this

/-- **A run on a numeral with no counted copy does at most `3 |X| + 1` work**,
whatever the length of the numeral. -/
theorem copyfree_num {X r : Tree} {k n V : Nat} (h : EvalU X (num k) r n 0 V) :
    n + pot r ≤ pot X + 4 ∧ n ≤ 3 * size X + 1 := by
  have h1 := copyfree_bound h
  rw [pot_num] at h1
  have := pot_ge r
  have := pot_le X
  omega

/-! ## Paid fixed points of the walk -/

/-- **Every run of a paid fixed point of `stepP p` on `num k`, with `c` counted
copies, has `(3p + 2) k + 5 ≤ 2^c (pot X + 4)`.** So `c` grows at least like
`log₂ k`. -/
theorem walk_copies_log {p k : Nat} {X r : Tree} {n c V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n c V) : (3 * p + 2) * k + 5 ≤ 2 ^ c * (pot X + 4) := by
  obtain ⟨er, l⟩ := paidFix_cost hX k h.evalC
  subst er
  have := num_bound h
  simp only [pot] at this
  omega

/-- **A run with no counted copy** of a paid fixed point of `stepP p` on
`num k` has `(3p + 2) k + 1 ≤ pot X ≤ 3 |X|`. This includes the unpadded walk
`p = 0`. -/
theorem walk_copyfree_le {p k : Nat} {X r : Tree} {n V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n 0 V) : (3 * p + 2) * k + 1 ≤ pot X ∧ 2 * k + 1 ≤ 3 * size X := by
  have h1 := walk_copies_log hX h
  simp only [Nat.pow_zero, Nat.one_mul] at h1
  have := pot_le X
  have : 2 * k ≤ (3 * p + 2) * k := Nat.mul_le_mul_right k (by omega)
  omega

/-- **No paid fixed point of `stepP p`, for any `p` including `0`, runs on
every numeral without a counted copy**: on `num (2 |X|)` it finishes, and every
`EvalU` run there counts at least one copy. -/
theorem walk_copies_pos {p : Nat} {X : Tree} (hX : PaidFix (stepP p) X) :
    (∃ n, EvalC X (num (2 * size X)) .leaf n) ∧
    ∀ r n c V, EvalU X (num (2 * size X)) r n c V → 1 ≤ c := by
  refine ⟨paidFix_total hX _, fun r n c V h => ?_⟩
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have := (walk_copyfree_le hX h).2
    have := size_pos X
    omega
  · exact hc

/-- **The number of copies grows**: every run of a paid fixed point of
`stepP p` on `num (2^m (3 |X| + 4))` counts at least `m + 2` copies (and there
is a run). -/
theorem walk_copies_ge {p : Nat} {X : Tree} (hX : PaidFix (stepP p) X) (m : Nat) :
    (∃ n, EvalC X (num (2 ^ m * (3 * size X + 4))) .leaf n) ∧
    ∀ r n c V, EvalU X (num (2 ^ m * (3 * size X + 4))) r n c V → m + 2 ≤ c := by
  refine ⟨paidFix_total hX _, fun r n c V h => ?_⟩
  have h1 := walk_copies_log hX h
  have hW : pot X + 4 ≤ 3 * size X + 4 := by have := pot_le X; omega
  have h2 := Nat.mul_le_mul_left (2 ^ c) hW
  have h3 : 2 * (2 ^ m * (3 * size X + 4)) ≤ (3 * p + 2) * (2 ^ m * (3 * size X + 4)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine Nat.not_lt.mp fun hc => ?_
  have h4 : 2 ^ c ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 := Nat.mul_le_mul_right (3 * size X + 4) h4
  have e : 2 ^ (m + 1) * (3 * size X + 4) = 2 * (2 ^ m * (3 * size X + 4)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
  omega

/-- **Non-vacuity**: `GradedLob.fixA (stepP 0)` is a paid fixed point of the
unpadded walk, and it finishes on every numeral. -/
theorem walk0_nonvacuous : PaidFix (stepP 0) (GradedLob.fixA (stepP 0)) ∧
    ∀ k, ∃ n, EvalC (GradedLob.fixA (stepP 0)) (num k) .leaf n :=
  ⟨stepP_fixA_paidFix 0, paidFix_total (stepP_fixA_paidFix 0)⟩

/-! ## Volume -/

/-- **Work plus the potential of the result is at most the potentials of the
inputs plus `1 + 6 V`**, for every run with copied volume `V`; a uniform family
gives back two units. -/
theorem pot_boundV : ∀ N : Nat,
    (∀ {a b r : Tree} {n c V : Nat}, EvalU a b r n c V → n ≤ N →
      n + pot r ≤ pot a + pot b + 1 + 6 * V) ∧
    (∀ {q r : Tree} {n c V : Nat}, (∀ z, EvalU q z r n c V) → n ≤ N →
      n + pot r + 2 ≤ pot q + 6 * V)
  | 0 => ⟨fun h hn => absurd h.work_pos (by omega),
      fun h hn => absurd (h leaf).work_pos (by omega)⟩
  | N + 1 => by
    obtain ⟨ihM, ihU⟩ := pot_boundV N
    refine ⟨fun {a b r n c V} h hn => ?_, fun {q r n c V} hq hn => ?_⟩
    · cases h with
      | leaf _ =>
        have := wt_le b
        simp only [pot]
        omega
      | stem u _ =>
        simp only [pot]
        omega
      | k y _ =>
        simp only [pot, wt_leaf]
        omega
      | @s x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihM h2 (by omega)
        have i3 := ihM h3 (by omega)
        have := pot_le b
        have := size_pos b
        simp only [pot, wt_stem]
        omega
      | @sl x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihU h1 (by omega)
        have i2 := ihM h2 (by omega)
        have i3 := ihM h3 (by omega)
        simp only [pot, wt_stem]
        omega
      | @sr x y _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihU h2 (by omega)
        have i3 := ihM h3 (by omega)
        simp only [pot, wt_stem]
        omega
      | tleaf w x y =>
        simp only [pot, wt_fork]
        omega
      | @tstem w x y u r n c v h1 =>
        have i1 := ihM h1 (by omega)
        simp only [pot, wt_fork]
        omega
      | @tfork w x y u v yu r n1 n2 c1 c2 v1 v2 h1 h2 =>
        have i1 := ihM h1 (by omega)
        have i2 := ihM h2 (by omega)
        have := pot_ge w
        simp only [pot, wt_fork]
        omega
    · match q, hq with
      | leaf, hq => exact (not_const_leaf fun z => (hq z).eval).elim
      | stem u, hq => exact (not_const_stem fun z => (hq z).eval).elim
      | fork leaf y, hq =>
        have h := hq leaf
        cases h
        simp only [pot, wt_leaf]
        omega
      | fork (fork w x) y, hq =>
        have h1 := (hq leaf).evalC
        have h2 := (hq (stem leaf)).evalC
        cases h1
        cases h2 with
        | tstem h' => have := evalC_pos h'; omega
      | fork (stem x) y, hq =>
        have hx : isNum x = false := by
          cases e : isNum x
          · rfl
          · exact (not_const_numS e fun z => (hq z).eval).elim
        have hpq : pot (fork (stem x) y) = pot x + pot y + 6 := by
          simp only [pot, wt_stem, wt_of_not hx]; omega
        rw [hpq]
        have h := hq leaf
        cases h with
        | @s _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihM h1 (by omega)
          have i2 := ihM h2 (by omega)
          have i3 := ihM h3 (by omega)
          simp only [pot, size] at i1 i2 ⊢
          omega
        | @sl _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihU h1 (by omega)
          have i2 := ihM h2 (by omega)
          have i3 := ihM h3 (by omega)
          simp only [pot] at i2
          omega
        | @sr _ _ _ xz yz _ n1 n2 n3 c1 c2 c3 v1 v2 v3 h1 h2 h3 =>
          have i1 := ihM h1 (by omega)
          have i2 := ihU h2 (by omega)
          have i3 := ihM h3 (by omega)
          simp only [pot] at i1
          omega

/-- **Every run of a paid fixed point of `stepP p` on `num k` copies volume
`V` with `(3p + 2) k + 1 ≤ pot X + 6 V ≤ 3 |X| + 6 V`.** For the unpadded walk
`p = 0` the volume grows by at least a third per unfolding. -/
theorem walk_volume {p k : Nat} {X r : Tree} {n c V : Nat} (hX : PaidFix (stepP p) X)
    (h : EvalU X (num k) r n c V) : (3 * p + 2) * k + 1 ≤ pot X + 6 * V := by
  obtain ⟨er, l⟩ := paidFix_cost hX k h.evalC
  subst er
  have := (pot_boundV n).1 h (Nat.le_refl _)
  rw [pot_num] at this
  simp only [pot] at this
  omega

/-! ## A self-reproducing constant, and why it copies -/

/-- `S (K △) (△ △)`: on `w` it returns `△ (K w)`. -/
def sk1 : Tree := fork (stem (fork leaf leaf)) (stem leaf)
/-- `S (K △) sk1`: on `w` it returns `△ (△ (K w))`. -/
def sk2 : Tree := fork (stem (fork leaf leaf)) sk1
/-- `ω = S sk2 (△ △)`: on `w` it returns `S (K w) (K w)`, copying `w`. -/
def om : Tree := fork (stem sk2) (stem leaf)
/-- **The self-reproducing constant** `S (K ω) (K ω) = ω ω`. -/
def selfRep : Tree := fork (stem (fork leaf om)) (fork leaf om)

theorem sk1_run (w : Tree) : EvalU sk1 w (stem (fork leaf w)) 4 0 0 :=
  EvalU.sl (fun _ => .k _ _) (.stem _ _) (.leaf _)

theorem sk2_run (w : Tree) : EvalU sk2 w (stem (stem (fork leaf w))) 7 0 0 :=
  EvalU.sl (fun _ => .k _ _) (sk1_run w) (.leaf _)

theorem om_run (w : Tree) :
    EvalU om w (fork (stem (fork leaf w)) (fork leaf w)) 10 1 (size w) :=
  (EvalU.s (sk2_run w) (.stem _ _) (.stem _ _)).cast rfl rfl (by omega)

/-- **`selfRep z = selfRep` for every `z`, uniformly, with one counted copy**
(of `ω`, size 16) in 13 steps. -/
theorem selfRep_uniform (z : Tree) : EvalU selfRep z selfRep 13 1 16 :=
  EvalU.sl (fun _ => .k _ _) (.k _ _) (om_run om)

theorem selfRep_const (z : Tree) : Eval selfRep z selfRep := (selfRep_uniform z).eval

theorem size_selfRep : size selfRep = 38 := rfl

/-- **No uniform family returns its own tree without a counted copy**: if
`t z` gives `t` on every `z` with one work, count and volume, the count is at
least one. -/
theorem uniform_self_copies {t : Tree} {n c V : Nat} (h : ∀ z, EvalU t z t n c V) : 1 ≤ c := by
  have := bound_uniform h
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    simp only [Nat.pow_zero, Nat.one_mul] at this
    omega
  · exact hc

/-- Every run of `ω ω` counts a copy: neither branch of its S step is uniform. -/
theorem om_om_copies {r : Tree} {n c V : Nat} (h : EvalU om om r n c V) : 1 ≤ c := by
  change EvalU (fork (stem sk2) (stem leaf)) om r n c V at h
  cases h with
  | s => omega
  | sl hu =>
    have e1 := (hu leaf).eval.det (sk2_run leaf).eval
    have e2 := (hu (stem leaf)).eval.det (sk2_run (stem leaf)).eval
    rw [e1] at e2
    simp at e2
  | sr _ hu => exact (not_const_stem fun z => (hu z).eval).elim

/-- **Every run of `selfRep` on every argument counts a copy.** -/
theorem selfRep_every_run {z r : Tree} {n c V : Nat} (h : EvalU selfRep z r n c V) : 1 ≤ c := by
  change EvalU (fork (stem (fork leaf om)) (fork leaf om)) z r n c V at h
  cases h with
  | s => omega
  | sl h1 h2 h3 =>
    have h1' := h1 leaf
    cases h1'
    cases h2
    have := om_om_copies h3
    omega
  | sr h1 h2 h3 =>
    cases h1
    have h2' := h2 leaf
    cases h2'
    have := om_om_copies h3
    omega

end CopyFreeFix
end Tree
end TreeCalculus
