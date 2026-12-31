/-
# Computed peak soundness for every structural fold input

**`rpu14PeakFold_sound`** proves the full operational meaning of the
computed fold signature, for every normal and safe input and every actual
weighted source run. Malformed normal input takes the original fold's leaf
branch; well-formed input uses the constructed recursive trace and
deterministic coverage transfer.

Not proved here. The remaining program induction must extract the earlier
signatures from the computed table checker, and the actual descriptor
frontend must validate their serialized certificate.
-/
import TreeCalculus.ReflPolyUniformPeakFoldFull

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PeakFoldSig (σ0 σ1 σ2 : RptSig) (p0 p1 p2 : Rpu14PeakSig) : Rpu14PeakSig :=
  let D := rpu14PeakFoldD p0 p1 p2
  ⟨.add (.mul (.mul (.add (.mul (.c 2) .x) (.c 1)) (.c D)) (rptFoldZ σ0 σ1 σ2))
    (rpu14PeakFoldA p0 p1 p2),D⟩

theorem rpu14PeakFold_budget (σ0 σ1 σ2 : RptSig) (p0 p1 p2 : Rpu14PeakSig)
    (N X S : Nat) (hX : X≤N) :
    rpu14FoldPeakLocal (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2)
      (rpu14PeakFoldA p0 p1 p2) N X S≤
      (rpu14PeakFoldSig σ0 σ1 σ2 p0 p1 p2).normal.ev N+
        (rpu14PeakFoldSig σ0 σ1 σ2 p0 p1 p2).safe*S := by
  have h := rpu14FoldPeak_mono (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2)
    (rpu14PeakFoldA p0 p1 p2) (Nat.le_refl N) hX (Nat.le_refl S)
  apply Nat.le_trans h
  apply Nat.le_of_eq
  simp only [rpu14FoldPeakLocal,rpu14PeakFoldSig,RptPoly.ev]
  ac_rfl

theorem rpu14PeakFold_sound {P : List FO} {f g0 g1 g2 : Nat} {ms ml mr : RptMode}
    {σ0 σ1 σ2 : RptSig} {p0 p1 p2 : Rpu14PeakSig}
    (hf : P[f]?=some (rptFoldBody f g0 g1 g2 ms ml mr))
    (h0 : rptFnSem P g0 σ0) (h1 : rptFnSem P g1 σ1) (h2 : rptFnSem P g2 σ2)
    (hp0 : rpu14PeakSem P g0 p0) (hp1 : rpu14PeakSem P g1 p1) (hp2 : rpu14PeakSem P g2 p2)
    (hc0 : σ0.c≤1) (hc1 : σ1.c≤1) (hc2 : σ2.c≤1) :
    rpu14PeakSem P f (rpu14PeakFoldSig σ0 σ1 σ2 p0 p1 p2) := by
  let D := rpu14PeakFoldD p0 p1 p2
  let Z := rptFoldZ σ0 σ1 σ2
  let A := rpu14PeakFoldA p0 p1 p2
  let pk := rpu14PeakFoldSig σ0 σ1 σ2 p0 p1 p2
  refine ⟨_,hf,?_⟩
  intro n s r k w h
  cases n with
  | leaf =>
    let Q := pk.normal.ev leaf.size+pk.safe*s.size
    have hconst := rpu14PeakFold_constants p0 p1 p2 leaf.size
    have hEnv : 10*leaf.size+3*s.size+20≤Q :=
      Nat.le_trans (rpu14FoldPeak_environment D Z A leaf.size 0 s.size hconst.1 hconst.2.2.2.2.1)
        (rpu14PeakFold_budget σ0 σ1 σ2 p0 p1 p2 leaf.size 0 s.size (Nat.zero_le _))
    have hGood : gcRunC P [fork leaf s] (rptFoldBody f g0 g1 g2 ms ml mr) leaf _ _ :=
      .caseFork (.var rfl) (.caseLeaf (.var rfl) .leaf)
    have hp : rpu14SourceCovered hGood Q := by
      change Rpu14BoundedRun P Q _ _ _ _ _
      refine Rpu14BoundedRun.caseFork (k1:=1) (k2:=3) (w1:=17) (w2:=58)
        (by rpu14_peak_arith) (by rpu14_peak_arith)
        (.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)) ?_
      exact Rpu14BoundedRun.caseLeaf (k1:=1) (k2:=1) (w1:=31) (w2:=1)
        (by rpu14_peak_arith) (by rpu14_peak_arith)
        (.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith))
        (.leaf (by rpu14_peak_arith) (by rpu14_peak_arith))
    exact rpu14SourceCovered_transfer hGood hp h
  | stem t =>
    let Q := pk.normal.ev (stem t).size+pk.safe*s.size
    have hconst := rpu14PeakFold_constants p0 p1 p2 (stem t).size
    have hEnv : 10*(stem t).size+3*s.size+20≤Q :=
      Nat.le_trans (rpu14FoldPeak_environment D Z A (stem t).size 0 s.size hconst.1 hconst.2.2.2.2.1)
        (rpu14PeakFold_budget σ0 σ1 σ2 p0 p1 p2 (stem t).size 0 s.size (Nat.zero_le _))
    have hGood : gcRunC P [fork (stem t) s] (rptFoldBody f g0 g1 g2 ms ml mr) leaf _ _ :=
      .caseFork (.var rfl) (.caseStem (.var rfl) .leaf)
    have hp : rpu14SourceCovered hGood Q := by
      change Rpu14BoundedRun P Q _ _ _ _ _
      refine Rpu14BoundedRun.caseFork (k1:=1) (k2:=3) (w1:=17) (w2:=162)
        (by rpu14_peak_arith) (by rpu14_peak_arith)
        (.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)) ?_
      exact Rpu14BoundedRun.caseStem (k1:=1) (k2:=1) (w1:=31) (w2:=1)
        (by rpu14_peak_arith) (by rpu14_peak_arith)
        (.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith))
        (.leaf (by rpu14_peak_arith) (by rpu14_peak_arith))
    exact rpu14SourceCovered_transfer hGood hp h
  | fork x p =>
    obtain ⟨r',k',w',hGood,hPeak,_⟩ := rpu14PeakFold_forward hf h0 h1 h2 hp0 hp1 hp2 hc0 hc1 hc2
      x p s (fork x p).size (Nat.le_refl _)
    have hX : x.size≤(fork x p).size := by simp only [size];omega
    have hp := rpu14SourceCovered_mono hPeak
      (rpu14PeakFold_budget σ0 σ1 σ2 p0 p1 p2 (fork x p).size x.size s.size hX)
    exact rpu14SourceCovered_transfer hGood hp h

end Tree
end TreeCalculus
