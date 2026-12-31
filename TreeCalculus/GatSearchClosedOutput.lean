/-
# A runtime-independent ceiling on checked conclusions

A hypothesis context may contain arbitrary numeral trees and arbitrary grades.
The argument counts context size explicitly, including a context stored in a
seal. The ceiling uses semantic evaluator depth and tree size, independently
of search targets and of the checker's running time.

* **`gsc14Conclusion`**: if `GpwChkR Ax ctx t s c`, `ctx.size+t.size ≤ S`,
  and `t.size ≤ N`, then `s.size ≤ (Ax.size+S+1)*gsc14Factor N`.
* **`gsc14Closed_conclusion`** gives a uniform output ceiling for every
  closed proof of grade at most `k`.

Not proved here. This ceiling is not a checker runtime theorem, a compiled
exact-size enumeration, or a search runtime estimate.
-/
import TreeCalculus.GatSearchClosedBase

namespace TreeCalculus
namespace Gat

def gsc14Factor (n : Nat) : Nat := 100 ^ (n + 1) * 2 ^ (3 ^ n)

theorem gsc14Factor_pos (n : Nat) : 1 ≤ gsc14Factor n := by
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))

theorem gsc14Factor_step (n : Nat) : 100 * gsc14Factor n ≤ gsc14Factor (n+1) := by
  have hp : 3 ^ n ≤ 3 ^ (n+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < 2) hp
  calc
    100 * gsc14Factor n = 100 ^ (n+1+1) * 2 ^ (3 ^ n) := by
      simp only [gsc14Factor, Nat.pow_succ]
      ac_rfl
    _ ≤ 100 ^ (n+1+1) * 2 ^ (3 ^ (n+1)) := Nat.mul_le_mul_left _ h2
    _ = gsc14Factor (n+1) := rfl

theorem gsc14Factor_mono {a b : Nat} (h : a ≤ b) : gsc14Factor a ≤ gsc14Factor b := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) h))

theorem gsc14EntS (e : Tree) : (gpwEntS e).size ≤ e.size := by
  cases e <;> simp [gpwEntS, Tree.size] <;> omega

theorem gsc14EntK (e : Tree) : (gpwEntK e).size ≤ e.size := by
  cases e <;> simp [gpwEntK, Tree.size] <;> omega

theorem gsc14Nth : ∀ (ctx : Tree) (i : Nat) (e : Tree), gpwNth ctx i = some e → e.size ≤ ctx.size
  | .leaf, _, _, h => by simp [gpwNth] at h
  | .stem _, _, _, h => by simp [gpwNth] at h
  | .fork a r, 0, e, h => by
    simp only [gpwNth, Option.some.injEq] at h
    subst e
    simp only [Tree.size]
    omega
  | .fork a r, i+1, e, h => by
    have ih := gsc14Nth r i e h
    simp only [Tree.size]
    omega

theorem gsc14Chain : ∀ (hs c : Tree), (gpwChain hs c).size ≤ 20 * hs.size + c.size
  | .leaf, _ => by simp [gpwChain, Tree.size]
  | .stem _, _ => by simp [gpwChain, Tree.size]
  | .fork e r, c => by
    have ih := gsc14Chain r c
    have h1 := gsc14EntK e
    have h2 := gsc14EntS e
    have he := gsc14Size_pos e
    simp only [gpwChain, gpwImp, gpwQ, gpwBox, Tree.size] at *
    omega

/-- Absorb all local sentence constructors into one numerical depth step. -/
theorem gsc14Absorb (A S n : Nat) :
    (A+S+1)*gsc14Factor n + 20*S+100 ≤ (A+S+1)*gsc14Factor (n+1) := by
  have hpos := gsc14Factor_pos n
  have hb : S+1 ≤ (A+S+1)*gsc14Factor n := by
    calc
      S+1 ≤ A+S+1 := by omega
      _ ≤ (A+S+1)*gsc14Factor n := Nat.le_mul_of_pos_right _ hpos
  have h100 : 100 ≤ gsc14Factor n := by
    have h1 : 100 ≤ 100^(n+1) := by
      have h := Nat.pow_le_pow_right (by omega : 0 < 100) (by omega : 1 ≤ n+1)
      simpa using h
    have h2 : 1 ≤ 2^(3^n) := Nat.pow_pos (by omega)
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
  have hb100 := Nat.mul_le_mul (by omega : S+1 ≤ A+S+1) h100
  have hs := Nat.mul_le_mul_left (A+S+1) (gsc14Factor_step n)
  rw [← Nat.mul_assoc, Nat.mul_comm (A+S+1) 100, Nat.mul_assoc] at hs
  omega

/-- Uniform size envelope for every derivation, with arbitrary context. -/
theorem gsc14Conclusion {Ax ctx t s : Tree} {c : Nat} (h : GpwChkR Ax ctx t s c) :
    ∀ S N, ctx.size+t.size ≤ S → t.size ≤ N →
      s.size ≤ (Ax.size+S+1)*gsc14Factor N := by
  induction h with
  | k ctx φ ψ =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPK φ ψ); omega
    | succ n =>
      have ha := gsc14Absorb Ax.size S n
      have hp := gsc14Factor_pos n
      simp only [gpwPK, gpwImp, Tree.size] at hs hn ⊢
      omega
  | s ctx φ ψ χ =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPS φ ψ χ); omega
    | succ n =>
      have ha := gsc14Absorb Ax.size S n
      simp only [gpwPS, gpwSAx, gpwImp, Tree.size] at hs hn ⊢
      omega
  | @mp ctx p q A B c1 c2 h1 h2 ih1 ih2 =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPMP p q); omega
    | succ n =>
      have hp : ctx.size+p.size ≤ S ∧ p.size ≤ n := by
        simp only [gpwPMP, Tree.size] at hs hn
        omega
      have hi := ih1 S n hp.1 hp.2
      have ha := gsc14Absorb Ax.size S n
      simp only [gpwImp, Tree.size] at hi
      omega
  | @run ctx n f x v hv =>
    intro S N hs hn
    have hn' : n.size ≤ N := by simp only [gpwPRun, Tree.size] at hn; omega
    have hv' := gsc14Ap_out_size hn' (Nat.le_refl f.size) (Nat.le_refl x.size) hv
    have hb : f.size+x.size ≤ Ax.size+S+1 := by
      simp only [gpwPRun, Tree.size] at hs
      omega
    have he : 2 ^ (3 ^ N) ≤ gsc14Factor N := by
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    have hm := Nat.mul_le_mul hb he
    have hp := gsc14Factor_pos N
    have hnpos : 0 < N := Nat.lt_of_lt_of_le (gsc14Size_pos n) hn'
    cases N with
    | zero => omega
    | succ j =>
      have hvj := gsc14Ap_out_size (show n.size ≤ j by simp only [gpwPRun, Tree.size] at hn; omega)
        (Nat.le_refl f.size) (Nat.le_refl x.size) hv
      have hej : 2 ^ (3 ^ j) ≤ gsc14Factor j :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      have hmj := Nat.mul_le_mul hb hej
      have ha := gsc14Absorb Ax.size S j
      simp only [gpwEv, Tree.size] at hs hn ⊢
      simp only [gpwPRun, Tree.size] at hs hn
      omega
  | @nec ctx kN p s c h hc ih =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPNec kN p); omega
    | succ n =>
      have hp : ctx.size+p.size ≤ S ∧ p.size ≤ n := by
        simp only [gpwPNec, Tree.size] at hs hn
        omega
      have hi := ih S n hp.1 hp.2
      have ha := gsc14Absorb Ax.size S n
      simp only [gpwQ, gpwBox, Tree.size] at ⊢
      simp only [gpwPNec, Tree.size] at hs hn
      omega
  | @bc ctx kN n f x m g y r h1 h2 =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPBc kN n f x m g y); omega
    | succ j =>
      have ha := gsc14Absorb Ax.size S j
      simp only [gpwPBc, gpwImp, gpwBox, Tree.size] at hs hn ⊢
      omega
  | @tmpl ctx hs kN T s c h hc ih =>
    intro S N hS hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPSeal hs kN T); omega
    | succ n =>
      have hp : hs.size+T.size ≤ S ∧ T.size ≤ n := by
        simp only [gpwPSeal, Tree.size] at hS hn
        omega
      have hi := ih S n hp.1 hp.2
      have ha := gsc14Absorb Ax.size S n
      have hchain := gsc14Chain hs (gpwQ kN s)
      have hq : (gpwQ kN s).size = kN.size+s.size+9 := by
        simp only [gpwQ, gpwBox, Tree.size]
        omega
      rw [hq] at hchain
      simp only [gpwPSeal, Tree.size] at hS hn
      omega
  | @hyp ctx i e he =>
    intro S N hs hn
    have h1 := gsc14Nth ctx (gpwFuel i) e he
    have h2 := gsc14EntS e
    have hp := gsc14Factor_pos N
    have hm : Ax.size+S+1 ≤ (Ax.size+S+1)*gsc14Factor N := Nat.le_mul_of_pos_right _ hp
    omega
  | @ax ctx n Y s hv =>
    intro S N hs hn
    cases N with
    | zero => have hp := gsc14Size_pos (gpwPAx n Y); omega
    | succ j =>
      have hn' : n.size ≤ j := by simp only [gpwPAx, Tree.size] at hn; omega
      have hv' := gsc14Ap_out_size hn' (Nat.le_refl Ax.size) (Nat.le_refl Y.size) hv
      have hb : Ax.size+Y.size ≤ Ax.size+S+1 := by
        simp only [gpwPAx, Tree.size] at hs
        omega
      have he : 2 ^ (3 ^ j) ≤ gsc14Factor j := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      have hm := Nat.mul_le_mul hb he
      have ha := gsc14Absorb Ax.size S j
      omega

def gsc14Out (A k : Nat) : Nat := (A+k+2)*gsc14Factor k

theorem gsc14Closed_conclusion {Ax t s : Tree} {c k : Nat}
    (h : GpwChkR Ax .leaf t s c) (hc : c ≤ k) : s.size ≤ gsc14Out Ax.size k := by
  have ht := gpwR_size h rfl
  simpa only [Tree.size, gsc14Out, Nat.add_assoc] using
    gsc14Conclusion h (k+1) k (by simp only [Tree.size]; omega) (by omega)

end Gat
end TreeCalculus
