/-
# Monotonicity of the size-only original-search envelope

The independent arguments are axiom-tree size, binary budget-tree size and
numeric proof budget. Their monotonicity is arithmetic and says nothing
about monotonic cooperation as opponent source code changes.

* **`gsc14SearchBound_mono`**: increasing any of those three numerical
arguments cannot decrease the original-search runtime ceiling.

Not proved here. This does not make bot behaviour monotone in simulator
budget, since simulator source code itself contains that budget.
-/
import TreeCalculus.GatSearchClosedBound

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem gsc14Eval_mono {S T : Nat} (h : S≤T) : gsc14Eval S≤gsc14Eval T := by
  have h1 := Nat.mul_le_mul (by omega : S+1≤T+1)
    (Nat.pow_le_pow_right (by omega : 0<2) (Nat.pow_le_pow_right (by omega : 0<3) h))
  have h2 := Nat.mul_le_mul_left 1000
    (Nat.pow_le_pow_right (by omega : 0<3) (by omega : S+1≤T+1))
  simp only [gsc14Eval]
  omega

theorem gsc14Wide_mono {S T R Q : Nat} (hs : S≤T) (hr : R≤Q) :
    gsc14Wide S R≤gsc14Wide T Q := by
  have he := gsc14Eval_mono hs
  exact Nat.pow_le_pow_right (by omega : 0<4) (by omega)

theorem gsc14Local_mono {S T R Q : Nat} (hs : S≤T) (hr : R≤Q) :
    gsc14Local S R≤gsc14Local T Q := by
  have hw := gsc14Wide_mono hs hr
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 100000 (by omega : gsc14Wide S R+1≤gsc14Wide T Q+1))
    (Nat.pow_le_pow_right (by omega : 0<16) (by omega : 2*gsc14Wide S R+2≤2*gsc14Wide T Q+2))

def gsc14Step (S C : Nat) : Nat :=
  2*C+10*gsc14Local S ((gsc14CheckerCode+S+2)*2^(437*C+18))+10000

def gsc14Iter (f : Nat→Nat) : Nat→Nat→Nat
  | 0,x => x
  | n+1,x => f (gsc14Iter f n x)

theorem gsc14Step_mono (S : Nat) {C D : Nat} (h : C≤D) : gsc14Step S C≤gsc14Step S D := by
  have hr := Nat.mul_le_mul_left (gsc14CheckerCode+S+2)
    (Nat.pow_le_pow_right (by omega : 0<2) (by omega : 437*C+18≤437*D+18))
  have hl := gsc14Local_mono (Nat.le_refl S) hr
  simp only [gsc14Step]
  omega

theorem gsc14K_iterate (S n : Nat) : gsc14K S n=gsc14Iter (gsc14Step S) n 10000 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gsc14K,gsc14Iter,gsc14Step,ih]

theorem gsc14K_pool {S T : Nat} (h : S≤T) (n : Nat) : gsc14K S n≤gsc14K T n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have hr := Nat.mul_le_mul (by omega : gsc14CheckerCode+S+2≤gsc14CheckerCode+T+2)
      (Nat.pow_le_pow_right (by omega : 0<2) (by omega : 437*gsc14K S n+18≤437*gsc14K T n+18))
    have hl := gsc14Local_mono h hr
    simp only [gsc14K]
    omega

theorem gsc14AcceptBound_mono {A B Z W N M : Nat} (ha : A≤B) (hz : Z≤W) (hn : N≤M) :
    gsc14AcceptBound A Z N≤gsc14AcceptBound B W M := by
  have hs : A+1+N≤B+1+M := by omega
  have hc := Nat.le_trans (gsc14K_pool hs N) (gsc14K_mono (B+1+M) hn)
  have hr := Nat.mul_le_mul
    (by omega : gsc14CheckerCode+(A+1+N)+2≤gsc14CheckerCode+(B+1+M)+2)
    (Nat.pow_le_pow_right (by omega : 0<2) (by omega :
      437*gsc14K (A+1+N) N+18≤437*gsc14K (B+1+M) M+18))
  simp only [gsc14AcceptBound,gsc14AcceptanceCost]
  omega

theorem gsc14AllBound_width (k : Nat) {Z W : Nat} (h : Z≤W) :
    gsc14AllBound k Z≤gsc14AllBound k W := by
  induction k generalizing Z W with
  | zero => simp only [gsc14AllBound]; omega
  | succ k ih =>
    have hi := ih (Z := Z+1) (W := W+1) (by omega)
    have hp := Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_right (by omega : 0<4) h)
    simp only [gsc14AllBound]
    omega

theorem gsc14AllBound_step (k Z : Nat) : gsc14AllBound k Z≤gsc14AllBound (k+1) Z := by
  have hi := gsc14AllBound_width k (Z := Z) (W := Z+1) (by omega)
  simp only [gsc14AllBound]
  omega

theorem gsc14AllBound_budget (Z : Nat) {k l : Nat} (h : k≤l) :
    gsc14AllBound k Z≤gsc14AllBound l Z := by
  induction l with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ l ih =>
    by_cases hh : k≤l
    · exact Nat.le_trans (ih hh) (gsc14AllBound_step l Z)
    · have hk : k=l+1 := by omega
      subst k
      exact Nat.le_refl _

theorem gsc14Count_mono {k l : Nat} (h : k≤l) : gsuCount k≤gsuCount l := by
  induction l with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ l ih =>
    by_cases hh : k≤l
    · have hi := ih hh
      simp only [gsuCount]
      omega
    · have hk : k=l+1 := by omega
      subst k
      exact Nat.le_refl _

theorem gsc14Size_mono {k l : Nat} (h : k≤l) : gsuSize k≤gsuSize l := by
  induction l with
  | zero =>
    have hk : k=0 := by omega
    subst k
    exact Nat.le_refl _
  | succ l ih =>
    by_cases hh : k≤l
    · have hi := ih hh
      simp only [gsuSize]
      omega
    · have hk : k=l+1 := by omega
      subst k
      exact Nat.le_refl _

theorem gsc14Any_formula (c n : Nat) : gsuAnyCost c n=1000+n*(c+1000) := by
  induction n with
  | zero => simp [gsuAnyCost]
  | succ n ih =>
    simp only [gsuAnyCost,ih,Nat.succ_mul]
    omega

theorem gsc14Any_mono {a b n m : Nat} (hc : a≤b) (hn : n≤m) : gsuAnyCost a n≤gsuAnyCost b m := by
  have hp := Nat.mul_le_mul hn (by omega : a+1000≤b+1000)
  rw [gsc14Any_formula,gsc14Any_formula]
  omega

theorem gsc14SearchBound_mono {A B Z W k l : Nat} (ha : A≤B) (hz : Z≤W) (hk : k≤l) :
    gsc14SearchBound A Z k≤gsc14SearchBound B W l := by
  have hg := Nat.le_trans (gsc14AllBound_width k hz) (gsc14AllBound_budget W hk)
  have ha' := gsc14AcceptBound_mono ha hz (gsc14Size_mono hk)
  have hl := gsc14Any_mono ha' (gsc14Count_mono hk)
  simp only [gsc14SearchBound]
  omega

end Gat
end TreeCalculus
