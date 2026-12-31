/-
# Numerical majorants for local checker arithmetic

The maps in this module take only natural numbers. They contain no evaluator
calls, checker outputs, enumeration lists, maxima, or target-size argument.
They will be iterated over the size of a certificate.

* **`gsc14Eval_bound`** bounds interpreter cost by the fuel-tree size.

Not proved here. An unconditional checker/search cost envelope and an
arbitrary-budget funded simulator require composing these local bounds.
-/
import TreeCalculus.GatSearchClosedRuntime

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gsc14Eval (S : Nat) : Nat := (S+1)*2^(3^S)+1000*3^(S+1)
def gsc14Wide (S R : Nat) : Nat := 4^(4*(S+R+gsc14Eval S+10))
def gsc14Local (S R : Nat) : Nat :=
  100000*(gsc14Wide S R+1)*16^(2*gsc14Wide S R+2)

theorem gsc14ApCost_bound (n : Nat) : gsuApCost n+1000 ≤ 1000*3^(n+1) := by
  induction n with
  | zero => simp [gsuApCost]
  | succ n ih =>
    simp only [gsuApCost, Nat.pow_succ] at *
    omega

theorem gsc14Eval_bound {n : Tree} {S : Nat} (hn : n.size ≤ S) :
    gsuApCost (gpwFuel n) ≤ gsc14Eval S := by
  have h1 := gsc14ApCost_bound (gpwFuel n)
  have h2 : gpwFuel n+1 ≤ S+1 := by have := gsuFuel_size n; omega
  have h3 := Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_right (by omega : 0 < 3) h2)
  simp only [gsc14Eval]
  omega

theorem gsc14Eval_out {n f x v : Tree} {S : Nat}
    (hn : n.size ≤ S) (hfx : f.size+x.size ≤ S)
    (hv : Tree.ap (gpwFuel n) f x = some v) : v.size ≤ gsc14Eval S := by
  have h1 := gsc14Ap_out_size hn (Nat.le_refl f.size) (Nat.le_refl x.size) hv
  have h2 := Nat.mul_le_mul_right (2^(3^S)) (by omega : f.size+x.size ≤ S+1)
  simp only [gsc14Eval]
  omega

theorem gsc14Wide_ge (S R : Nat) : 4*(S+R+gsc14Eval S+10)+1 ≤ gsc14Wide S R := by
  have h := gsc14Nat_pow (4*(S+R+gsc14Eval S+10))
  simp only [gsc14Wide]
  omega

theorem gsc14Local_linear (S R : Nat) : 100000*(gsc14Wide S R+1) ≤ gsc14Local S R := by
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem gsc14Local_size (S R : Nat) {t : Tree} (ht : t.size ≤ gsc14Wide S R) :
    gsuSizeBCost t ≤ gsc14Local S R := by
  have h1 := gsc14SizeB_cost_size t
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 100000 (by omega : t.size ≤ gsc14Wide S R+1))
    (Nat.pow_le_pow_right (by omega : 0 < 16) (by omega : 2*t.size+2 ≤ 2*gsc14Wide S R+2))
  exact Nat.le_trans h1 h2

theorem gsc14Local_add (S R : Nat) {a b : Tree}
    (ha : a.size ≤ gsc14Wide S R) (hb : b.size ≤ gsc14Wide S R) :
    gsuAddCost a b ≤ gsc14Local S R := by
  have h1 := gsc14Add_cost_size a b
  have h2 := Nat.pow_le_pow_right (by omega : 0 < 16)
    (by omega : a.size+b.size ≤ 2*gsc14Wide S R+2)
  have h3 : 10000 ≤ 100000*(gsc14Wide S R+1) := by omega
  exact Nat.le_trans h1 (Nat.mul_le_mul h3 h2)

theorem gsc14Local_LL (S R : Nat) {a b : Tree}
    (ha : a.size ≤ gsc14Wide S R) (hb : b.size ≤ gsc14Wide S R) :
    gsuLLCost a b ≤ gsc14Local S R := by
  have h1 := gsc14LL_cost_size a b
  have h2 := gsc14Local_linear S R
  omega

theorem gsc14Wide_add (S R : Nat) {a b : Tree}
    (ha : a.size ≤ R) (hb : b.size ≤ R) : (gpwAdd a b).size ≤ gsc14Wide S R := by
  have h1 := gsc14Add_size a b
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega))

theorem gsc14Wide_add_size (S R : Nat) {a b : Tree}
    (ha : a.size ≤ R) (hb : b.size ≤ S) :
    (gpwAdd a (gpwSizeB b)).size ≤ gsc14Wide S R := by
  have h1 := gsc14Add_size a (gpwSizeB b)
  have h2 := gsc14SizeB_size b
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega : 0 < 4) (by omega))

/-- The bound is an iterate of explicit monotone arithmetic growth. -/
def gsc14K (S : Nat) : Nat → Nat
  | 0 => 10000
  | n+1 => 2*gsc14K S n+
      10*gsc14Local S ((gsc14CheckerCode+S+2)*2^(437*gsc14K S n+18))+10000

theorem gsc14K_ge (S n : Nat) : 10000 ≤ gsc14K S n := by
  cases n <;> simp only [gsc14K] <;> omega

theorem gsc14K_mono (S : Nat) {a b : Nat} (h : a ≤ b) : gsc14K S a ≤ gsc14K S b := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a ≤ b
    · have hi := ih hab
      simp only [gsc14K]
      omega
    · have : a=b+1 := by omega
      subst a
      exact Nat.le_refl _

theorem gsc14Nec_local (S R : Nat) {kN result : Tree}
    (hk : kN.size ≤ S) (hr : result.size ≤ R) :
    gsuNecExtra kN result ≤ 4*gsc14Local S R := by
  have hw := gsc14Wide_ge S R
  have hl := gsc14Local_linear S R
  rcases result with _ | (_ | _ | ⟨s, c⟩) | ⟨a, b⟩
  all_goals first
    | (simp only [gsuNecExtra]; omega)
    | (have hc : c.size ≤ R := by simp only [Tree.size] at hr; omega
       have hkb := gsc14SizeB_size kN
       have h1 := gsc14Local_LL S R (a := c) (b := kN) (by omega) (by omega)
       have h2 := gsc14Local_size S R (t := kN) (by omega)
       have h3 := gsc14Local_add S R (a := c) (b := gpwSizeB kN) (by omega) (by omega)
       have h4 := gsc14Local_add S R (a := gpwAdd c (gpwSizeB kN)) (b := gpwSeven)
         (gsc14Wide_add_size S R hc hk) (by simp only [gpwSeven, Tree.size]; omega)
       simp only [gsuNecExtra]
       omega)

theorem gsc14MP_local (S R : Nat) {r1 r2 : Tree}
    (h1 : r1.size ≤ R) (h2 : r2.size ≤ R) :
    gsuMPExtra r1 r2 ≤ 3*gsc14Local S R := by
  have hw := gsc14Wide_ge S R
  have hl := gsc14Local_linear S R
  rcases r1 with _ | (_ | _ | ⟨_ | _ | ⟨_ | _ | ⟨x,y⟩, _ | _ | ⟨A,B⟩⟩, c1⟩) | ⟨a,b⟩
  all_goals first
    | (simp only [gsuMPExtra]; omega)
    | (rcases r2 with _ | (_ | _ | ⟨A2,c2⟩) | ⟨a,b⟩
       all_goals first
         | (simp only [gsuMPExtra]; omega)
         | (have hc1 : c1.size ≤ R := by simp only [Tree.size] at h1; omega
            have hc2 : c2.size ≤ R := by simp only [Tree.size] at h2; omega
            have he : 40*Tree.gcSz A2 ≤ gsc14Local S R := by
              simp only [Tree.size] at h2
              simp only [gsc14Sz]
              omega
            have ha := gsc14Local_add S R (a := c1) (b := c2) (by omega) (by omega)
            have hb := gsc14Local_add S R (a := gpwAdd c1 c2) (b := gpwFive)
              (gsc14Wide_add S R hc1 hc2) (by simp only [gpwFive, Tree.size]; omega)
            simp only [gsuMPExtra]
            omega))

theorem gsc14Seal_local (S R : Nat) {hs kN T result : Tree}
    (ht : (gpwPSeal hs kN T).size ≤ S) (hr : result.size ≤ R) :
    gsuSealExtra hs kN T result ≤ 3*gsc14Local S R := by
  have hw := gsc14Wide_ge S R
  have hl := gsc14Local_linear S R
  have hsize := gsc14Local_size S R (t := gpwPSeal hs kN T) (by omega)
  have hk : kN.size ≤ S := by simp only [gpwPSeal, Tree.size] at ht; omega
  have hhs : hs.size ≤ S := by simp only [gpwPSeal, Tree.size] at ht; omega
  have hchain : 1000*(Tree.gcSz hs+1) ≤ gsc14Local S R := by simp only [gsc14Sz]; omega
  rcases result with _ | (_ | _ | ⟨s,c⟩) | ⟨a,b⟩
  all_goals first
    | (simp only [gsuSealExtra]; omega)
    | (have hc : c.size ≤ R := by simp only [Tree.size] at hr; omega
       have hll := gsc14Local_LL S R (a := c) (b := kN) (by omega) (by omega)
       simp only [gsuSealExtra]
       omega)

theorem gsc14Bc_local (S R : Nat) {n f x m g y : Tree}
    (ht : n.size+f.size+x.size+m.size+g.size+y.size ≤ S) :
    gsuBcExtra n f x m g y ≤ gsc14Local S R := by
  have hw := gsc14Wide_ge S R
  have hl := gsc14Local_linear S R
  cases h1 : Tree.ap (gpwFuel n) f x <;> cases h2 : Tree.ap (gpwFuel m) g y
  all_goals first
    | (simp only [gsuBcExtra, h1, h2]; omega)
    | (have hv := gsc14Eval_out (by omega : m.size ≤ S) (by omega : g.size+y.size ≤ S) h2
       simp only [gsuBcExtra, h1, h2, gsc14Sz]
       omega)

end Gat
end TreeCalculus
