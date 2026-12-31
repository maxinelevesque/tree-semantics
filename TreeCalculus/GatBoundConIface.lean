/-
# Interface: how much self-trust a budget buys in `S₁⁺`

A small module for tiling and other clients of `GatBoundConSys`. The system
is `S₁⁺ = gpwPrv gbkAx` (sound, `gbkSound`); `gpwBx k φ` is its own box "`φ` has
a proof of cost at most `k`", with `k` written as a binary numeral.

**The trust relation** `gbkTrusts k k' :⇔ gbkC + 8520 k' ≤ k` (with
`gbkC = 39100`) and **the trust function** `gbkTrust k = (k − gbkC) / 8520`, its
largest `k'` when `gbkC ≤ k`.

* **`gbkTrust_refl`**: if `gbkTrusts k k'`, then for every sentence `φ`,
  `S₁⁺ ⊢ □_{k'} φ ⇒ φ` at cost `k + |φ|`;
* **`gbkTrust_con`**: if `gbkTrusts k k'`, then `S₁⁺ ⊢ Con_{k'}` at cost `k`;
* `gbkTrust_spec`, `gbkTrust_mono`: `gbkTrust k` satisfies the relation and is monotone;
* **`gbkTrust_upper`** (bounded Löb): if `S₁⁺ ⊢ Con_{k'}` at cost `k`, then
  `k' < 4k + 207360000`.

So trust is linear in the budget both ways: a budget `k` buys reflection for
grades up to about `k / 8520`, and never for grades above `4k + 2.1·10⁸`.

Not proved here. The constants are those of `GatBoundConSys` (not optimal).
Reflection here is the system's own (its box is its own provability);
nothing is said about reflecting other systems, such as the base system
`S₁ = gpwPrv gpbAx`, whose box `S₁⁺` cannot express.
-/
import TreeCalculus.GatBoundConSys

namespace TreeCalculus
namespace Gat

/-- The constant part of the price of reflection. -/
def gbkC : Nat := 39100

/-- **The trust relation**: budget `k` pays for reflection at grade `k'`. -/
def gbkTrusts (k k' : Nat) : Prop := gbkC + 8520 * k' ≤ k

/-- **The trust function**: the largest grade a budget `k ≥ gbkC` pays for. -/
def gbkTrust (k : Nat) : Nat := (k - gbkC) / 8520

theorem gbkB_le (k : Nat) : gpwB k ≤ 2 * k + 1 := by
  unfold gpwB
  have := gpwLenf_le k k
  omega

/-- **Reflection within budget.** -/
theorem gbkTrust_refl {k k' : Nat} (φ : Tree) (h : gbkTrusts k k') :
    gpwPrv gbkAx (k + φ.size) (gpwImp (gpwBx k' φ) φ) := by
  have h1 := gbkRefl k' φ
  rw [gbkGT_size] at h1
  have hb := gbkB_le k'
  unfold gbkTrusts gbkC at h
  exact gpwPrv_mono (by omega) h1

/-- **Bounded consistency within budget.** -/
theorem gbkTrust_con {k k' : Nat} (h : gbkTrusts k k') : gpwPrv gbkAx k (gpbCon k') := by
  have h1 := gbkCon_prv k'
  rw [gbkGT_size] at h1
  have hb := gbkB_le k'
  unfold gbkTrusts gbkC at h
  exact gpwPrv_mono (by omega) h1

theorem gbkTrust_spec {k : Nat} (hk : gbkC ≤ k) : gbkTrusts k (gbkTrust k) := by
  unfold gbkTrusts gbkTrust
  have := Nat.div_mul_le_self (k - gbkC) 8520
  omega

theorem gbkTrust_mono {k l : Nat} (h : k ≤ l) : gbkTrust k ≤ gbkTrust l := by
  unfold gbkTrust
  exact Nat.div_le_div_right (by omega)

/-- **No more trust than Löb allows**: a proof of `Con_{k'}` of cost `k` forces
`k' < 4k + 207360000`. -/
theorem gbkTrust_upper {k k' : Nat} (h : gpwPrv gbkAx k (gpbCon k')) : k' < 4 * k + 207360000 := by
  apply Nat.lt_of_not_le
  intro hk
  have h2 := gpwLogThr (Q := 1800) (gpwB_sq k') (by omega)
  exact gbkCon_lower (K := k') (m := k) (by omega) h

end Gat
end TreeCalculus
