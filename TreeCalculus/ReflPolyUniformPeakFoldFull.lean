/-
# Full intermediate coverage for structural folds

**`rpu14PeakFold_forward`** constructs the actual recursive source trace
under the computed peak reserve for every normal tree and safe input.
Both recursive children and all descended parameters are included; the
right child receives the actual accumulated result of the left child.

Not proved here. Whole-program extraction and descriptor validation must
still connect these fold traces to the serialized resource certificate.
-/
import TreeCalculus.ReflPolyUniformPeakFoldRun

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakFold_forward {P : List FO} {f g0 g1 g2 : Nat} {ms ml mr : RptMode}
    {σ0 σ1 σ2 : RptSig} {p0 p1 p2 : Rpu14PeakSig}
    (hf : P[f]?=some (rptFoldBody f g0 g1 g2 ms ml mr))
    (h0 : rptFnSem P g0 σ0) (h1 : rptFnSem P g1 σ1) (h2 : rptFnSem P g2 σ2)
    (hp0 : rpu14PeakSem P g0 p0) (hp1 : rpu14PeakSem P g1 p1) (hp2 : rpu14PeakSem P g2 p2)
    (hc0 : σ0.c≤1) (hc1 : σ1.c≤1) (hc2 : σ2.c≤1) :
    ∀ (x p s : Tree) (N : Nat), (fork x p).size≤N →
    ∃ r k w, ∃ h : gcRunC P [fork (fork x p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r k w,
      rpu14SourceCovered h
        (rpu14FoldPeakLocal (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2)
          (rpu14PeakFoldA p0 p1 p2) N x.size s.size) ∧
      r.size≤(2*x.size+1)*(rptFoldZ σ0 σ1 σ2).ev N+s.size := by
  intro x
  induction x with
  | leaf =>
    intro p s N hN
    obtain ⟨r,k,w,h,hcov⟩ := rpu14PeakFold_leaf (f:=f) (g1:=g1) (g2:=g2)
      (ms:=ms) (ml:=ml) (mr:=mr) (σ1:=σ1) (σ2:=σ2) (p1:=p1) (p2:=p2) h0 hp0 hc0 p s N hN
    have hz := rpu14Fold_value_bound hf h0 h1 h2 hc0 hc1 hc2 h
    have hm := Nat.mul_le_mul_left (2*leaf.size+1) (RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2) hN)
    exact ⟨r,k,w,h,hcov,by omega⟩
  | stem u ih =>
    intro p s N hN
    let Q := rpu14FoldPeakLocal (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N (stem u).size s.size
    have hconst := rpu14PeakFold_constants p0 p1 p2 N
    have hEnv : 10*N+3*s.size+20≤Q := rpu14FoldPeak_environment (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N _ _ hconst.1 hconst.2.2.2.2.1
    have hProj := rptProj_size ms p
    have hChildN : (fork u (rptProj ms p)).size≤N := by simp only [size] at hN ⊢;omega
    obtain ⟨ru,ku,wu,hru,hcu,hsu⟩ := ih (rptProj ms p) s N hChildN
    have hchild : Rpu14BoundedRun P Q [fork (fork u (rptProj ms p)) s]
        (rptFoldBody f g0 g1 g2 ms ml mr) ru ku wu :=
      rpu14SourceCovered_mono hcu (rpu14FoldPeak_mono (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) (Nat.le_refl N)
        (show u.size≤(stem u).size by simp only [size];omega) (Nat.le_refl _))
    have hruRoot : ru.size≤(2*(stem u).size+1)*(rptFoldZ σ0 σ1 σ2).ev N+s.size := by
      have hh := Nat.mul_le_mul_right ((rptFoldZ σ0 σ1 σ2).ev N) (show 2*u.size+1≤2*(stem u).size+1 by simp only [size];omega)
      omega
    have hSafe : N+ru.size+10≤Q := rpu14FoldPeak_headroom (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N _ _ _ hconst.1 hconst.2.2.2.2.1 hruRoot
    obtain ⟨kd,wd,hd,hcd⟩ := rpu14PeakDesc_run P ms (env:=[u,p,stem u,s,fork (stem u) p,
      fork (fork (stem u) p) s]) (i:=1) rfl Q (by rpu14_peak_arith)
    obtain ⟨body,r,k,w,hr,hbody,hcov,hsize⟩ := rpu14Peak_function_run h1 hp1 (fork (stem u) p) ru
    have hmono := RptPoly.ev_mono p1.normal hN
    have hcallee : p1.normal.ev (fork (stem u) p).size+p1.safe*ru.size≤Q := by
      have ht := rpu14FoldPeak_helper (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) p1 N (stem u).size s.size ru.size
        hconst.2.2.2.2.2.2.1 hconst.2.2.1 hruRoot
      exact Nat.le_trans (Nat.add_le_add_right hmono _) ht
    have hp : Rpu14BoundedRun P Q [fork (fork (stem u) p) ru] body r k w :=
      rpu14SourceCovered_mono hcov hcallee
    have hRes := rpu14BoundedRun_result hp
    have hRoot : gcRunC P [fork (fork (stem u) p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r _ _ :=
      .caseFork (.var rfl) (.caseFork (.var rfl) (.caseStem (.var rfl)
        (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hd) (.var rfl)) hf hru)) hbody hr)))
    have hRootCov : rpu14SourceCovered hRoot Q := by
      change Rpu14BoundedRun P Q _ _ _ _ _
      repeat rpu14_peak_step
    have hz := rpu14Fold_value_bound hf h0 h1 h2 hc0 hc1 hc2 hRoot
    have hm := Nat.mul_le_mul_left (2*(stem u).size+1) (RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2) hN)
    exact ⟨r,_,_,hRoot,hRootCov,by omega⟩
  | fork u v ihu ihv =>
    intro p s N hN
    let Q := rpu14FoldPeakLocal (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N (fork u v).size s.size
    have hconst := rpu14PeakFold_constants p0 p1 p2 N
    have hEnv : 10*N+3*s.size+20≤Q := rpu14FoldPeak_environment (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N _ _ hconst.1 hconst.2.2.2.2.1
    have hProjL := rptProj_size ml p
    have hProjR := rptProj_size mr p
    have hChildL : (fork u (rptProj ml p)).size≤N := by simp only [size] at hN ⊢;omega
    have hChildR : (fork v (rptProj mr p)).size≤N := by simp only [size] at hN ⊢;omega
    obtain ⟨ru,ku,wu,hru,hcu,hsu⟩ := ihu (rptProj ml p) s N hChildL
    obtain ⟨rv,kv,wv,hrv,hcv,hsv⟩ := ihv (rptProj mr p) ru N hChildR
    have hleft : Rpu14BoundedRun P Q [fork (fork u (rptProj ml p)) s]
        (rptFoldBody f g0 g1 g2 ms ml mr) ru ku wu :=
      rpu14SourceCovered_mono hcu (rpu14FoldPeak_mono (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) (Nat.le_refl N)
        (show u.size≤(fork u v).size by simp only [size];omega) (Nat.le_refl _))
    have hright : Rpu14BoundedRun P Q [fork (fork v (rptProj mr p)) ru]
        (rptFoldBody f g0 g1 g2 ms ml mr) rv kv wv :=
      rpu14SourceCovered_mono hcv (rpu14FoldPeak_right (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N u.size v.size s.size ru.size hsu)
    have hruRoot : ru.size≤(2*(fork u v).size+1)*(rptFoldZ σ0 σ1 σ2).ev N+s.size := by
      have hh := Nat.mul_le_mul_right ((rptFoldZ σ0 σ1 σ2).ev N)
        (show 2*u.size+1≤2*(fork u v).size+1 by simp only [size];omega)
      omega
    have hrvRoot : rv.size≤(2*(fork u v).size+1)*(rptFoldZ σ0 σ1 σ2).ev N+s.size := by
      have he : (2*(fork u v).size+1)*(rptFoldZ σ0 σ1 σ2).ev N=
          (2*u.size+1)*(rptFoldZ σ0 σ1 σ2).ev N+(2*v.size+1)*(rptFoldZ σ0 σ1 σ2).ev N+(rptFoldZ σ0 σ1 σ2).ev N := by
        simp only [size,Nat.mul_add,Nat.add_mul,Nat.one_mul]
        omega
      rw [he]
      omega
    have hSafeU : N+ru.size+10≤Q := rpu14FoldPeak_headroom (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N _ _ _ hconst.1 hconst.2.2.2.2.1 hruRoot
    have hSafeV : N+rv.size+10≤Q := rpu14FoldPeak_headroom (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) N _ _ _ hconst.1 hconst.2.2.2.2.1 hrvRoot
    obtain ⟨kl,wl,hl,hcl⟩ := rpu14PeakDesc_run P ml (env:=[v,u,p,fork u v,s,fork (fork u v) p,
      fork (fork (fork u v) p) s]) (i:=2) rfl Q (by rpu14_peak_arith)
    obtain ⟨kr,wr,hrr,hcr⟩ := rpu14PeakDesc_run P mr (env:=[v,u,p,fork u v,s,fork (fork u v) p,
      fork (fork (fork u v) p) s]) (i:=2) rfl Q (by rpu14_peak_arith)
    obtain ⟨body,r,k,w,hr,hbody,hcov,hsize⟩ := rpu14Peak_function_run h2 hp2 (fork (fork u v) p) rv
    have hmono := RptPoly.ev_mono p2.normal hN
    have hcallee : p2.normal.ev (fork (fork u v) p).size+p2.safe*rv.size≤Q := by
      have ht := rpu14FoldPeak_helper (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2) (rpu14PeakFoldA p0 p1 p2) p2 N (fork u v).size s.size rv.size
        hconst.2.2.2.2.2.2.2 hconst.2.2.2.1 hrvRoot
      exact Nat.le_trans (Nat.add_le_add_right hmono _) ht
    have hp : Rpu14BoundedRun P Q [fork (fork (fork u v) p) rv] body r k w :=
      rpu14SourceCovered_mono hcov hcallee
    have hRes := rpu14BoundedRun_result hp
    have hRoot : gcRunC P [fork (fork (fork u v) p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r _ _ :=
      .caseFork (.var rfl) (.caseFork (.var rfl) (.caseFork (.var rfl)
        (.call (.fork (.var rfl) (.call (.fork (.fork (.var rfl) hrr)
          (.call (.fork (.fork (.var rfl) hl) (.var rfl)) hf hru)) hf hrv)) hbody hr)))
    have hRootCov : rpu14SourceCovered hRoot Q := by
      change Rpu14BoundedRun P Q _ _ _ _ _
      repeat rpu14_peak_step
    have hz := rpu14Fold_value_bound hf h0 h1 h2 hc0 hc1 hc2 hRoot
    have hm := Nat.mul_le_mul_left (2*(fork u v).size+1) (RptPoly.ev_mono (rptFoldZ σ0 σ1 σ2) hN)
    exact ⟨r,_,_,hRoot,hRootCov,by omega⟩

end Tree
end TreeCalculus
