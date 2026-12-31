/-
# Accumulated safe-data bounds for structural folds

**`rpu14Fold_value_bound`** transfers the original checked fold's output
majorant to every actual source run. **`rpu14PeakFold_constants`** derives
all helper peak bounds and the environment reserve from the computed fold
signature. The coefficient reserve applies once to the accumulated safe
data; it is not multiplied at every recursive level.

Not proved here. The complete fold trace coverage and global program
soundness induction still have to combine these inequalities with the
actual recursive source derivations.
-/
import TreeCalculus.ReflPolyUniformPeakPlain

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14Fold_value_bound {P : List FO} {f g0 g1 g2 : Nat} {ms ml mr : RptMode}
    {σ0 σ1 σ2 : RptSig}
    (hf : P[f]?=some (rptFoldBody f g0 g1 g2 ms ml mr))
    (h0 : rptFnSem P g0 σ0) (h1 : rptFnSem P g1 σ1) (h2 : rptFnSem P g2 σ2)
    (c0 : σ0.c≤1) (c1 : σ1.c≤1) (c2 : σ2.c≤1)
    {x p s r : Tree} {k w : Nat}
    (h : gcRunC P [fork (fork x p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r k w) :
    r.size≤(2*x.size+1)*(rptFoldZ σ0 σ1 σ2).ev (fork x p).size+s.size := by
  obtain ⟨r',k',w',h',_,hz⟩ := rptFold_run hf h0 h1 h2 c0 c1 c2 x p s
  have he := Eval.det (gcSim h).eval (gcSim h').eval
  rw [he]
  exact hz

theorem rpu14PeakFold_constants (p0 p1 p2 : Rpu14PeakSig) (N : Nat) :
    10≤rpu14PeakFoldD p0 p1 p2 ∧
    p0.safe≤rpu14PeakFoldD p0 p1 p2 ∧ p1.safe≤rpu14PeakFoldD p0 p1 p2 ∧
    p2.safe≤rpu14PeakFoldD p0 p1 p2 ∧
    20*N+100≤(rpu14PeakFoldA p0 p1 p2).ev N ∧
    p0.normal.ev N≤(rpu14PeakFoldA p0 p1 p2).ev N ∧
    p1.normal.ev N≤(rpu14PeakFoldA p0 p1 p2).ev N ∧
    p2.normal.ev N≤(rpu14PeakFoldA p0 p1 p2).ev N := by
  simp only [rpu14PeakFoldD,rpu14PeakFoldA,RptPoly.ev]
  omega

def rpu14FoldPeakLocal (D : Nat) (Z A : RptPoly) (N X S : Nat) : Nat :=
  D*((2*X+1)*Z.ev N)+A.ev N+D*S

theorem rpu14FoldPeak_mono (D : Nat) (Z A : RptPoly) {N M X Y S T : Nat}
    (hN : N≤M) (hX : X≤Y) (hS : S≤T) :
    rpu14FoldPeakLocal D Z A N X S≤rpu14FoldPeakLocal D Z A M Y T := by
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.mul_le_mul_left D
        (Nat.mul_le_mul (by omega) (RptPoly.ev_mono Z hN))
    · exact RptPoly.ev_mono A hN
  · exact Nat.mul_le_mul_left D hS

theorem rpu14FoldPeak_right (D : Nat) (Z A : RptPoly) (N U V S R : Nat)
    (hR : R≤(2*U+1)*Z.ev N+S) :
    rpu14FoldPeakLocal D Z A N V R≤rpu14FoldPeakLocal D Z A N (U+V+1) S := by
  have hm := Nat.mul_le_mul_left D hR
  have he : (2*(U+V+1)+1)*Z.ev N=
      (2*U+1)*Z.ev N+(2*V+1)*Z.ev N+Z.ev N := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega
  unfold rpu14FoldPeakLocal
  rw [he,Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at hm
  omega

theorem rpu14FoldPeak_helper (D : Nat) (Z A : RptPoly) (q : Rpu14PeakSig)
    (N X S R : Nat) (hq : q.normal.ev N≤A.ev N) (hc : q.safe≤D)
    (hr : R≤(2*X+1)*Z.ev N+S) :
    q.normal.ev N+q.safe*R≤rpu14FoldPeakLocal D Z A N X S := by
  have hm := Nat.mul_le_mul hc hr
  simp only [Nat.mul_add] at hm
  unfold rpu14FoldPeakLocal
  omega

theorem rpu14FoldPeak_environment (D : Nat) (Z A : RptPoly) (N X S : Nat)
    (hD : 10≤D) (hA : 20*N+100≤A.ev N) :
    10*N+3*S+20≤rpu14FoldPeakLocal D Z A N X S := by
  have hm := Nat.mul_le_mul_right S hD
  unfold rpu14FoldPeakLocal
  omega

end Tree
end TreeCalculus
