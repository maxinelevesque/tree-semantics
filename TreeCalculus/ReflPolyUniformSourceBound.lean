/-
# Source-derived execution of the actual all-rule interpreter

**`rpu14Source_bounded`** discharges every S-copy premise of the literal
compiled source entry using its computed peak analysis and charged source
constants. **`rpu14Source_interpreted`** runs the actual fixed all-rule tree
interpreter and returns exactly the source entry's result at the derived
common time/copy clock. Calls, folds, self-code and table lookup are included.

Not proved here. The final fixed own-tier frontend must validate the
serialized source-only certificate and generate these clocks internally;
this theorem does not treat the host resource test as an executable validator.
-/
import TreeCalculus.ReflPolyUniformSourceResource

namespace TreeCalculus
namespace Tree
open Expr

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14Source_bounded {defs : List RptDef} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    {f d C : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hs : rptCheck defs=some sigs) (hp : rpu14PeakCheck defs=some peaks)
    (hf : sigs[f]?=some σ) (hpf : peaks[f]?=some p)
    (hres : rpu14SourceResource d C (rptProg defs) σ p) (x : Tree) (L : Nat) (hx : x.size≤L) :
    ∃ r m, Rpu14Bounded (C*(L+1)^d) (fxEntry (rptProg defs) f) (fork x leaf) r m ∧
      m≤C*(L+1)^d ∧ r.size≤C*(L+1)^d := by
  obtain ⟨body,hbody,hsem⟩ := rptCheck_sound hs f σ hf
  obtain ⟨body',hbody',hpeak⟩ := rpu14PeakCheck_sound hs hp f p hpf
  have heq : body'=body := Option.some.inj (hbody'.symm.trans hbody)
  subst body'
  obtain ⟨r,k,w,hr,hk,hz⟩ := hsem x leaf
  have hcov := hpeak x leaf r k w hr
  simp only [size,Nat.mul_one] at hcov hz
  let Q := p.normal.ev x.size+p.safe
  let B := C*(L+1)^d
  have hb := rpu14SourceResource_bounds hres x.size L hx
  have hnumAll : ∀ n, (num n).size=n+1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [num,size,ih]
  have hn : ∀ g b, (rptProg defs)[g]?=some b → 2*(num g).size≤B := by
    intro g b hg
    have hgl : g<(rptProg defs).length := (List.getElem?_eq_some_iff.mp hg).1
    have hsnum : (num g).size=g+1 := hnumAll g
    have hh := hb.2.2.2.2
    dsimp only [B]
    omega
  have hcompiled := rpu14Compiled_copy_bound hr Q B hcov hb.2.2.1 hb.2.2.2.1 hn
  have hQ := rpu14BoundedRun_env hcov
  have harg : 2*(fork x leaf).size≤B := by
    have hstate := hb.2.2.1
    simp only [encEnv,size] at hQ ⊢
    dsimp only [Q,B] at *
    omega
  have hentry : Rpu14Bounded B (fxEntry (rptProg defs) f) (fork x leaf) r (w+18) := by
    rw [fxEntry_eq hbody]
    exact rpu14Bounded_entry hcompiled harg
  have hW := gcRunC_le (V:=rptVmax (rptProg defs)) (W:=rptW (rptProg defs))
    (by unfold rptW;omega) (by unfold rptW;omega) (by unfold rptW;omega)
    (fun g b hg => rptVarsLe b _ (rptVmax_ge _ g b hg)) hr
    (rptVarsLe body _ (rptVmax_ge _ f body hbody))
  have hw := Nat.mul_le_mul_left (rptW (rptProg defs)) hk
  have htime : w+18≤B := by
    have ht := hb.1
    dsimp only [B]
    omega
  exact ⟨r,w+18,hentry,htime,Nat.le_trans hz hb.2.1⟩

theorem rpu14Source_interpreted {defs : List RptDef} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    {f d C : Nat} {σ : RptSig} {p : Rpu14PeakSig}
    (hs : rptCheck defs=some sigs) (hp : rpu14PeakCheck defs=some peaks)
    (hf : sigs[f]?=some σ) (hpf : peaks[f]?=some p)
    (hres : rpu14SourceResource d C (rptProg defs) σ p) (x : Tree) (L : Nat) (hx : x.size≤L) :
    ∃ r, Eval (fxEntry (rptProg defs) f) (fork x leaf) r ∧
      Eval rpu14FullTree
        (fork (fork (num (C*(L+1)^d)) (fork (num (C*(L+1)^d))
          (fork (fxEntry (rptProg defs) f) (fork x leaf)))) leaf) r ∧
      r.size≤C*(L+1)^d := by
  obtain ⟨r,m,hb,ht,hz⟩ := rpu14Source_bounded hs hp hf hpf hres x L hx
  exact ⟨r,(rpu14Bounded_evalC hb).eval,rpu14Full_eval hb ht leaf,hz⟩

end Tree
end TreeCalculus
