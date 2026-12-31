/-
# Constructing covered fold traces

**`rpu14Peak_function_run`** obtains an actual weighted source execution
with both the original output bound and the independently proved peak
bound. **`rpu14PeakFold_leaf`** constructs the full base fold trace,
including entry packaging and every variable/call node, under the computed
fold reserve.

Not proved here. The recursive stem/binary fold cases and global table
induction remain necessary; this base trace is not a descriptor oracle.
-/
import TreeCalculus.ReflPolyUniformPeakFold

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14Peak_function_run {P : List FO} {f : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hσ : rptFnSem P f σ) (hp : rpu14PeakSem P f p) (n s : Tree) :
    ∃ body r k w, ∃ h : gcRunC P [fork n s] body r k w, P[f]?=some body ∧
      rpu14SourceCovered h (p.normal.ev n.size+p.safe*s.size) ∧
      r.size≤σ.sz.ev n.size+σ.c*s.size := by
  obtain ⟨body,hbody,hsem⟩ := hσ
  obtain ⟨body',hbody',hpeak⟩ := hp
  have hEq : body'=body := Option.some.inj (hbody'.symm.trans hbody)
  subst body'
  obtain ⟨r,k,w,h,_,hz⟩ := hsem n s
  exact ⟨body,r,k,w,h,hbody,hpeak n s r k w h,hz⟩

theorem rpu14FoldPeak_headroom (D : Nat) (Z A : RptPoly) (N X S R : Nat)
    (hD : 10≤D) (hA : 20*N+100≤A.ev N) (hR : R≤(2*X+1)*Z.ev N+S) :
    N+R+10≤rpu14FoldPeakLocal D Z A N X S := by
  have hm : (2*X+1)*Z.ev N+S≤D*((2*X+1)*Z.ev N+S) :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add] at hm
  unfold rpu14FoldPeakLocal
  omega

theorem rpu14Peak_fork_var_left {P Q env i t e u k w}
    (hv : env[i]?=some t) (he : (encEnv env).size≤Q) (hr : (fork t u).size≤Q)
    (hc : Rpu14BoundedRun P Q env e u k w) :
    Rpu14BoundedRun P Q env (.fork (.var i) e) (fork t u)
      (1+k+1) ((14*i+17)+w+17) :=
  Rpu14BoundedRun.fork (k1:=1) (k2:=k) (w1:=14*i+17) (w2:=w) he hr
    (.var hv he (Nat.le_trans (rpu14EncEnv_lookup env i t hv) he)) hc

theorem rpu14Peak_fork_var_right {P Q env i t e u k w}
    (hc : Rpu14BoundedRun P Q env e u k w) (hv : env[i]?=some t)
    (he : (encEnv env).size≤Q) (hr : (fork u t).size≤Q) :
    Rpu14BoundedRun P Q env (.fork e (.var i)) (fork u t)
      (k+1+1) (w+(14*i+17)+17) :=
  Rpu14BoundedRun.fork (k1:=k) (k2:=1) (w1:=w) (w2:=14*i+17) he hr
    hc (.var hv he (Nat.le_trans (rpu14EncEnv_lookup env i t hv) he))

syntax "rpu14_peak_arith" : tactic
macro_rules
  | `(tactic| rpu14_peak_arith) => `(tactic|
      (simp only [encEnv,size] at *;omega))

syntax "rpu14_peak_step" : tactic
macro_rules
  | `(tactic| rpu14_peak_step) => `(tactic| first
    | assumption
    | exact Rpu14BoundedRun.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)
    | exact Rpu14BoundedRun.leaf (by rpu14_peak_arith) (by rpu14_peak_arith)
    | refine Rpu14BoundedRun.stem (by rpu14_peak_arith) (by rpu14_peak_arith) ?_
    | refine rpu14Peak_fork_var_left rfl (by rpu14_peak_arith) (by rpu14_peak_arith) ?_
    | refine rpu14Peak_fork_var_right ?_ rfl (by rpu14_peak_arith) (by rpu14_peak_arith)
    | refine Rpu14BoundedRun.fork (by rpu14_peak_arith) (by rpu14_peak_arith) ?_ ?_
    | refine Rpu14BoundedRun.caseLeaf (by rpu14_peak_arith) (by rpu14_peak_arith)
        (Rpu14BoundedRun.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)) ?_
    | refine Rpu14BoundedRun.caseStem (by rpu14_peak_arith) (by rpu14_peak_arith)
        (Rpu14BoundedRun.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)) ?_
    | refine Rpu14BoundedRun.caseFork (by rpu14_peak_arith) (by rpu14_peak_arith)
        (Rpu14BoundedRun.var rfl (by rpu14_peak_arith) (by rpu14_peak_arith)) ?_
    | refine Rpu14BoundedRun.call (by rpu14_peak_arith) (by rpu14_peak_arith) ?_ (by assumption) (by assumption))

theorem rpu14PeakDesc_run (P : List FO) (m : RptMode) {env : List Tree} {i : Nat} {t : Tree}
    (hv : env[i]?=some t) (Q : Nat) (hq : (encEnv env).size+t.size+3≤Q) :
    ∃ k w, ∃ h : gcRunC P env (rptDesc m (.var i)) (rptProj m t) k w, rpu14SourceCovered h Q := by
  have he : (encEnv env).size≤Q := by omega
  have ht : t.size≤Q := by omega
  have hp : Rpu14BoundedRun P Q env (.var i) t 1 (14*i+17) := .var hv he ht
  cases m with
  | keep => exact ⟨_,_,.var hv,hp⟩
  | fst =>
    cases t with
    | leaf =>
      have hleaf : leaf.size≤Q := ht
      have hc := Rpu14BoundedRun.caseLeaf (b:=FO.var 0) (c:=FO.var 1) he hleaf hp
        (Rpu14BoundedRun.leaf he hleaf)
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩
    | stem u =>
      have hu : u.size≤Q := by simp only [size] at ht;omega
      have heu : (encEnv (u::env)).size≤Q := by simp only [encEnv,size] at hq ⊢;omega
      have hc := Rpu14BoundedRun.caseStem (a:=FO.leaf) (c:=FO.var 1) he hu hp
        (Rpu14BoundedRun.var (i:=0) rfl heu hu)
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩
    | fork u v =>
      have hu : u.size≤Q := by simp only [size] at ht;omega
      have heuv : (encEnv (v::u::env)).size≤Q := by simp only [encEnv,size] at hq ⊢;omega
      have hc := Rpu14BoundedRun.caseFork (a:=FO.leaf) (b:=FO.var 0) he hu hp
        (Rpu14BoundedRun.var (i:=1) rfl heuv hu)
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩
  | snd =>
    cases t with
    | leaf =>
      have hleaf : leaf.size≤Q := ht
      have hc := Rpu14BoundedRun.caseLeaf (b:=FO.var 0) (c:=FO.var 0) he hleaf hp
        (Rpu14BoundedRun.leaf he hleaf)
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩
    | stem u =>
      have hu : u.size≤Q := by simp only [size] at ht;omega
      have heu : (encEnv (u::env)).size≤Q := by simp only [encEnv,size] at hq ⊢;omega
      have hc := Rpu14BoundedRun.caseStem (a:=FO.leaf) (c:=FO.var 0) he hu hp
        (Rpu14BoundedRun.var (i:=0) rfl heu hu)
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩
    | fork u v =>
      have hv' : v.size≤Q := by simp only [size] at ht;omega
      have heuv : (encEnv (v::u::env)).size≤Q := by simp only [encEnv,size] at hq ⊢;omega
      have hc := Rpu14BoundedRun.caseFork (a:=FO.leaf) (b:=FO.var 0) he hv' hp
        (Rpu14BoundedRun.var (i:=0) rfl heuv hv')
      exact ⟨_,_,rpu14BoundedRun_erase hc,hc⟩

theorem rpu14PeakFold_leaf {P : List FO} {f g0 g1 g2 : Nat} {ms ml mr : RptMode}
    {σ0 σ1 σ2 : RptSig} {p0 p1 p2 : Rpu14PeakSig}
    (h0 : rptFnSem P g0 σ0) (hp0 : rpu14PeakSem P g0 p0) (hc0 : σ0.c≤1)
    (p s : Tree) (N : Nat) (hN : (fork leaf p).size≤N) :
    ∃ r k w, ∃ h : gcRunC P [fork (fork leaf p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r k w,
      rpu14SourceCovered h
        (rpu14FoldPeakLocal (rpu14PeakFoldD p0 p1 p2) (rptFoldZ σ0 σ1 σ2)
          (rpu14PeakFoldA p0 p1 p2) N leaf.size s.size) := by
  let D := rpu14PeakFoldD p0 p1 p2
  let Z := rptFoldZ σ0 σ1 σ2
  let A := rpu14PeakFoldA p0 p1 p2
  let Q := rpu14FoldPeakLocal D Z A N leaf.size s.size
  have hconst := rpu14PeakFold_constants p0 p1 p2 N
  have hEnv : 10*N+3*s.size+20≤Q := rpu14FoldPeak_environment D Z A N _ _ hconst.1 hconst.2.2.2.2.1
  obtain ⟨body,r,k,w,hr,hbody,hcov,hsize⟩ := rpu14Peak_function_run h0 hp0 (fork leaf p) s
  have hmono := RptPoly.ev_mono p0.normal hN
  have hcallee : p0.normal.ev (fork leaf p).size+p0.safe*s.size≤Q := by
    have ht := rpu14FoldPeak_helper D Z A p0 N leaf.size s.size s.size
      hconst.2.2.2.2.2.1 hconst.2.1 (by omega)
    exact Nat.le_trans (Nat.add_le_add_right hmono _) ht
  have hp : Rpu14BoundedRun P Q [fork (fork leaf p) s] body r k w :=
    rpu14SourceCovered_mono hcov hcallee
  have hres := rpu14BoundedRun_result hp
  have hRoot : gcRunC P [fork (fork leaf p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r _ _ :=
    .caseFork (.var rfl) (.caseFork (.var rfl) (.caseLeaf (.var rfl)
      (.call (.fork (.var rfl) (.var rfl)) hbody hr)))
  refine ⟨r,_,_,hRoot,?_⟩
  change Rpu14BoundedRun P Q [fork (fork leaf p) s] (rptFoldBody f g0 g1 g2 ms ml mr) r _ _
  repeat rpu14_peak_step

end Tree
end TreeCalculus
