/-
# Copies bound cost, and reflection is free

`Tree.affine_linear` shows that an evaluation that never copies runs in time
linear in its input. This module extends it to every evaluation: the cost is
exponential in the number of copies and linear in the input,

    work + 2 · size(result) ≤ 2^copies · (2 · size(input) + 1).

Triage, the rule by which a program inspects another program's code, makes
no copies. So the bound does not care how much a program inspects code: a
reflective program whose copies are logarithmic in its input runs in
polynomial time.

* `EvalP.cost_le`                **work plus twice the result's size is at most
                                 `2^copies · (2 · input size + 1)`**
* `cost_le_copies`               the same for any evaluation and its count of copies
* `poly_of_log_copies`           if `2^copies ≤ N^c` for the input measure `N`, the work is at
                                 most `N^(c+1)`
* `isForkT`, `isForkT_no_copies`, `isForkT_linear`   a reflective program, telling forks from
                                 other trees, that makes no copy and so runs in linear time
-/
import TreeCalculus.Streams

namespace TreeCalculus
namespace Tree

/-! ## The arithmetic of the three compound rules -/

/-- `w + C·v ≤ C·(w + v)` when `C ≥ 1`. -/
theorem add_mul_le {w v C : Nat} (hC : 1 ≤ C) : w + C * v ≤ C * (w + v) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left w hC) _

theorem cost_s_arith {w1 w2 w3 rx ry rr sx sy sz A B C : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hC : 1 ≤ C) (h1 : w1 + 2 * rx ≤ A * (2 * (sx + sz) + 1))
    (h2 : w2 + 2 * ry ≤ B * (2 * (sy + sz) + 1)) (h3 : w3 + 2 * rr ≤ C * (2 * (rx + ry) + 1)) :
    w1 + w2 + w3 + 1 + 2 * rr ≤ A * B * C * 2 * (2 * (sx + 1 + sy + 1 + sz) + 1) := by
  have e3 : C * (2 * (rx + ry) + 1) = C * (2 * rx) + C * (2 * ry) + C := by
    simp only [Nat.mul_add, Nat.mul_one]
  have l1 : w1 + C * (2 * rx) ≤ C * (A * (2 * (sx + sz) + 1)) :=
    Nat.le_trans (add_mul_le hC) (Nat.mul_le_mul_left C h1)
  have l2 : w2 + C * (2 * ry) ≤ C * (B * (2 * (sy + sz) + 1)) :=
    Nat.le_trans (add_mul_le hC) (Nat.mul_le_mul_left C h2)
  -- each product is at most the full product `A * B * C` times its factor
  have m1 : C * (A * (2 * (sx + sz) + 1)) ≤ A * B * C * (2 * (sx + sz) + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm C A]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right C (Nat.le_mul_of_pos_right A hB))
  have m2 : C * (B * (2 * (sy + sz) + 1)) ≤ A * B * C * (2 * (sy + sz) + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm C B]
    exact Nat.mul_le_mul_right _
      (by rw [Nat.mul_assoc A B C]; exact Nat.le_mul_of_pos_left _ hA)
  have hP : 1 ≤ A * B * C := Nat.mul_pos (Nat.mul_pos hA hB) hC
  have m3 : C ≤ A * B * C := Nat.le_mul_of_pos_left C (Nat.mul_pos hA hB)
  have fin : A * B * C * (2 * (sx + sz) + 1) + A * B * C * (2 * (sy + sz) + 1) + A * B * C * 2
      ≤ A * B * C * 2 * (2 * (sx + 1 + sy + 1 + sz) + 1) :=
    calc A * B * C * (2 * (sx + sz) + 1) + A * B * C * (2 * (sy + sz) + 1) + A * B * C * 2
        = A * B * C * ((2 * (sx + sz) + 1) + (2 * (sy + sz) + 1) + 2) := by
          simp only [Nat.mul_add]
      _ ≤ A * B * C * (2 * (2 * (sx + 1 + sy + 1 + sz) + 1)) := Nat.mul_le_mul_left _ (by omega)
      _ = A * B * C * 2 * (2 * (sx + 1 + sy + 1 + sz) + 1) := (Nat.mul_assoc _ _ _).symm
  have : A * B * C * 2 = A * B * C + A * B * C := by omega
  omega

theorem cost_stem_arith {n r sw sx sy su A : Nat} (hA : 1 ≤ A)
    (h : n + 2 * r ≤ A * (2 * (sx + su) + 1)) :
    n + 1 + 2 * r ≤ A * (2 * (sw + sx + 1 + sy + 1 + (su + 1)) + 1) := by
  have := Nat.mul_le_mul_left A (show 2 * (sx + su) + 1 + 1 ≤ 2 * (sw + sx + 1 + sy + 1 + (su + 1)) + 1
    by omega)
  rw [Nat.mul_succ] at this
  omega

theorem cost_fork_arith {n1 n2 ryu r sw sx sy su sv A B : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h1 : n1 + 2 * ryu ≤ A * (2 * (sy + su) + 1)) (h2 : n2 + 2 * r ≤ B * (2 * (ryu + sv) + 1)) :
    n1 + n2 + 1 + 2 * r ≤ A * B * (2 * (sw + sx + 1 + sy + 1 + (su + sv + 1)) + 1) := by
  have e2 : B * (2 * (ryu + sv) + 1) = B * (2 * ryu) + B * (2 * sv) + B := by
    simp only [Nat.mul_add, Nat.mul_one]
  have l1 : n1 + B * (2 * ryu) ≤ B * (A * (2 * (sy + su) + 1)) :=
    Nat.le_trans (add_mul_le hB) (Nat.mul_le_mul_left B h1)
  have m1 : B * (A * (2 * (sy + su) + 1)) = A * B * (2 * (sy + su) + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_comm B A]
  have m2 : B * (2 * sv) ≤ A * B * (2 * sv) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left B hA)
  have m3 : B ≤ A * B := Nat.le_mul_of_pos_left B hA
  have hP : 1 ≤ A * B := Nat.mul_pos hA hB
  have fin : A * B * (2 * (sy + su) + 1) + A * B * (2 * sv) + A * B * 2
      ≤ A * B * (2 * (sw + sx + 1 + sy + 1 + (su + sv + 1)) + 1) :=
    calc A * B * (2 * (sy + su) + 1) + A * B * (2 * sv) + A * B * 2
        = A * B * ((2 * (sy + su) + 1) + 2 * sv + 2) := by simp only [Nat.mul_add]
      _ ≤ A * B * (2 * (sw + sx + 1 + sy + 1 + (su + sv + 1)) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## The bound -/

/-- **Copies bound cost.** Work plus twice the size of the result is at most
`2^copies` times `2 · (size of the input) + 1`. -/
theorem EvalP.cost_le {a b r : Tree} {w s k : Nat} (h : EvalP a b r w s k) :
    w + 2 * size r ≤ 2 ^ k * (2 * (size a + size b) + 1) := by
  induction h with
  | leaf z => simp only [size]; omega
  | stem u z => simp only [size]; omega
  | k y z => simp only [size]; omega
  | @s x y z xz yz r w1 w2 w3 s1 s2 s3 k1 k2 k3 _ _ _ ih1 ih2 ih3 =>
    rw [show 2 ^ (k1 + k2 + k3 + 1) = 2 ^ k1 * 2 ^ k2 * 2 ^ k3 * 2 by
      rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add]]
    simp only [size] at ih1 ih2 ih3 ⊢
    exact cost_s_arith Nat.one_le_two_pow Nat.one_le_two_pow Nat.one_le_two_pow ih1 ih2 ih3
  | tleaf w x y => simp only [size]; omega
  | tstem _ ih =>
    simp only [size] at ih ⊢
    exact cost_stem_arith Nat.one_le_two_pow ih
  | @tfork w x y u v yu r n1 n2 s1 s2 k1 k2 _ _ ih1 ih2 =>
    rw [Nat.pow_add]
    simp only [size] at ih1 ih2 ⊢
    exact cost_fork_arith Nat.one_le_two_pow Nat.one_le_two_pow ih1 ih2

/-- **For any evaluation**: its cost, with `k` copies, is at most
`2^k · (2 · size + 1)`. -/
theorem cost_le_copies {a b r : Tree} {n k : Nat} (hc : EvalC a b r n) (hk : EvalS a b r k) :
    n + 2 * size r ≤ 2 ^ k * (2 * (size a + size b) + 1) := by
  obtain ⟨s, hp, _, _⟩ := parallelism_bound hc hk
  exact hp.cost_le

/-- **Logarithmically many copies give polynomial time.** -/
theorem poly_of_log_copies {a b r : Tree} {n k c : Nat} (hc : EvalC a b r n) (hk : EvalS a b r k)
    (hlog : 2 ^ k ≤ (2 * (size a + size b) + 1) ^ c) :
    n ≤ (2 * (size a + size b) + 1) ^ (c + 1) := by
  have h := cost_le_copies hc hk
  have h2 := Nat.mul_le_mul_right (2 * (size a + size b) + 1) hlog
  rw [Nat.pow_succ]
  omega

/-! ## A reflective program that copies nothing -/

/-- Tells forks from other trees: `△ (△ ff (K ff)) (K (K tt))`. On a leaf it
answers `ff`, on a stem `ff`, on a fork `tt`. It inspects its argument and
never copies. -/
def isForkT : Tree := fork (fork ff (fork leaf ff)) (fork leaf (fork leaf tt))

theorem isForkT_no_copies (t : Tree) :
    ∃ r, EvalS isForkT t r 0 ∧ (r = tt ↔ ∃ u v, t = fork u v) := by
  cases t with
  | leaf => exact ⟨ff, .tleaf _ _ _, by simp [ff, tt]⟩
  | stem u => exact ⟨ff, .tstem (.k _ _), by simp [ff, tt]⟩
  | fork u v => exact ⟨tt, .tfork (.k _ _) (.k _ _), by simp⟩

/-- **So it runs in linear time**, however large the tree it inspects. -/
theorem isForkT_linear (t : Tree) :
    ∃ r n, EvalC isForkT t r n ∧ n ≤ 2 * (size isForkT + size t) + 1 := by
  obtain ⟨r, hr, _⟩ := isForkT_no_copies t
  obtain ⟨n, hn, hle, _⟩ := affine_linear hr
  exact ⟨r, n, hn, hle⟩

end Tree
end TreeCalculus
