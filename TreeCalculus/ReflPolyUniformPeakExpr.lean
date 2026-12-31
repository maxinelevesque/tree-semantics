/-
# Semantic soundness of the local peak derivation rules

**`rpu14PeakDerives_sound`** bounds every actual source environment and
intermediate result for all FO rules, including normal/safe inspection and
calls. It uses the original checker only to keep normal arguments independent
of safe data, and charges complete intermediate scrutinees in safe cases.

Not proved here. Computed derivation extraction and the global fold/program
induction still must establish these rules for every accepted descriptor.
-/
import TreeCalculus.ReflPolyUniformPeakCert

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem rpu14PeakCall_budget (pn ps pf : Rpu14PeakSig) (zn zs : RptPoly) (cs : List Nat)
    (N E rn rs : Nat) (hn : rn≤zn.ev N) (hs : rs≤zs.ev N+rpu14PeakSum cs*E) :
    (rpu14PeakValue pn N E+rpu14PeakValue ps N E+1)+rpu14PeakValue pf rn rs≤
      rpu14PeakValue (rpu14PeakCall pn ps pf zn zs cs) N E := by
  have hp := RptPoly.ev_mono pf.normal hn
  have hq := Nat.mul_le_mul_left pf.safe hs
  simp only [rpu14PeakValue,rpu14PeakCall,RptPoly.ev,rptMulC_ev,
    Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at hq ⊢
  omega

theorem rpu14PeakDerives_sound {P : List FO} {sigs : List RptSig} {peaks : List Rpu14PeakSig}
    (hσ : ∀ f σ, sigs[f]?=some σ → rptFnSem P f σ)
    (hτ : ∀ f p, peaks[f]?=some p → rpu14PeakSem P f p)
    {Γ : List RptK} {e : FO} {p : Rpu14PeakSig} (hd : Rpu14PeakDerives sigs peaks Γ e p) :
    ∀ N env, rptEnvOK Γ N env → ∀ r k w (h : gcRunC P env e r k w),
      rpu14SourceCovered h (rpu14PeakValue p N (encEnv env).size) := by
  induction hd with
  | var Γ i =>
    intro N env hE r k w h
    cases h with
    | var hv => simpa only [rpu14PeakValue,RptPoly.ev,Nat.one_mul,Nat.zero_add] using rpu14Covered_var hv
  | leaf Γ =>
    intro N env hE r k w h
    cases h
    simpa only [rpu14PeakValue,RptPoly.ev,Nat.one_mul,Nat.zero_add] using rpu14Covered_leaf P env
  | @stem Γ e p hd ih =>
    intro N env hE r k w h
    cases h with
    | stem hc =>
      have hp := rpu14Covered_stem hc (ih N env hE _ _ _ hc)
      simpa only [rpu14PeakValue,RptPoly.ev,Nat.add_right_comm] using hp
  | @fork Γ a b p q hda hdb iha ihb =>
    intro N env hE r k w h
    cases h with
    | fork ha hb =>
      have hp := rpu14Covered_fork ha hb (iha N env hE _ _ _ ha) (ihb N env hE _ _ _ hb)
      simpa only [rpu14PeakValue,RptPoly.ev,Nat.add_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hp
  | @caseN Γ e a b c pe p0 p1 p2 st ze ce ha hz hde hd0 hd1 hd2 ihe ih0 ih1 ih2 =>
    intro N env hE r k w h
    have hNb := rptNb_spec ze N
    cases h with
    | caseLeaf he hb =>
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih0 N env hE _ _ _ hb
      have hq := (rpu14PeakCaseN_budget pe p0 p1 p2 ze N (encEnv env).size
        (encEnv env).size (encEnv env).size (by omega) (by omega)).1
      exact rpu14SourceCovered_mono (rpu14Covered_caseLeaf he hb hpe hpb) hq
    | @caseStem _ _ _ _ _ u _ _ _ _ _ he hb =>
      have hsz := rpu14An_value_bound hσ ha hE he
      rw [rptWt_zero ce env hz] at hsz
      have hu : u.size≤ze.ev N := by simp only [size,Nat.add_zero] at hsz;omega
      have hE1 := rptEnvOK_nrm hE hNb.1 (Nat.le_trans hu hNb.2)
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih1 ((rptNb ze).ev N) (u::env) hE1 _ _ _ hb
      have hlen : (encEnv (u::env)).size≤(encEnv env).size+ze.ev N+1 := by
        simp only [encEnv,size];omega
      have hq := (rpu14PeakCaseN_budget pe p0 p1 p2 ze N (encEnv env).size
        (encEnv (u::env)).size (encEnv env).size hlen (by omega)).2.1
      exact rpu14SourceCovered_mono (rpu14Covered_caseStem he hb hpe hpb) hq
    | @caseFork _ _ _ _ _ u v _ _ _ _ _ he hb =>
      have hsz := rpu14An_value_bound hσ ha hE he
      rw [rptWt_zero ce env hz] at hsz
      have hu : u.size≤ze.ev N := by simp only [size,Nat.add_zero] at hsz;omega
      have hv : v.size≤ze.ev N := by simp only [size,Nat.add_zero] at hsz;omega
      have hE1 := rptEnvOK_nrm hE hNb.1 (Nat.le_trans hu hNb.2)
      have hE2 := rptEnvOK_nrm hE1 (Nat.le_refl _) (Nat.le_trans hv hNb.2)
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih2 ((rptNb ze).ev N) (v::u::env) hE2 _ _ _ hb
      have hlen : (encEnv (v::u::env)).size≤(encEnv env).size+ze.ev N+1 := by
        simp only [encEnv,size,Nat.add_zero] at hsz ⊢;omega
      have hq := (rpu14PeakCaseN_budget pe p0 p1 p2 ze N (encEnv env).size
        (encEnv env).size (encEnv (v::u::env)).size (by omega) hlen).2.2
      exact rpu14SourceCovered_mono (rpu14Covered_caseFork he hb hpe hpb) hq
  | @caseS Γ e a b c pe p0 p1 p2 hde hd0 hd1 hd2 ihe ih0 ih1 ih2 =>
    intro N env hE r k w h
    cases h with
    | caseLeaf he hb =>
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih0 N env hE _ _ _ hb
      have hq := (rpu14PeakCaseS_budget pe p0 p1 p2 N (encEnv env).size
        (encEnv env).size (encEnv env).size (by omega) (by omega)).1
      exact rpu14SourceCovered_mono (rpu14Covered_caseLeaf he hb hpe hpb) hq
    | @caseStem _ _ _ _ _ u _ _ _ _ _ he hb =>
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih1 N (u::env) (rptEnvOK_sf u hE) _ _ _ hb
      have hlen : (encEnv (u::env)).size≤(encEnv env).size+
          rpu14PeakValue pe N (encEnv env).size+2 := by
        have hh := (rpu14BoundedRun_result hpe)
        simp only [encEnv,size] at hh ⊢
        omega
      have hq := (rpu14PeakCaseS_budget pe p0 p1 p2 N (encEnv env).size
        (encEnv (u::env)).size (encEnv env).size hlen (by omega)).2.1
      exact rpu14SourceCovered_mono (rpu14Covered_caseStem he hb hpe hpb) hq
    | @caseFork _ _ _ _ _ u v _ _ _ _ _ he hb =>
      have hpe := ihe N env hE _ _ _ he
      have hpb := ih2 N (v::u::env) (rptEnvOK_sf v (rptEnvOK_sf u hE)) _ _ _ hb
      have hlen : (encEnv (v::u::env)).size≤(encEnv env).size+
          rpu14PeakValue pe N (encEnv env).size+2 := by
        have hh := (rpu14BoundedRun_result hpe)
        simp only [encEnv,size] at hh ⊢
        omega
      have hq := (rpu14PeakCaseS_budget pe p0 p1 p2 N (encEnv env).size
        (encEnv env).size (encEnv (v::u::env)).size (by omega) hlen).2.2
      exact rpu14SourceCovered_mono (rpu14Covered_caseFork he hb hpe hpb) hq
  | @call Γ f en es pn ps pf sn zn cn ss zs cs han hzero has hf hdn hds ihn ihs =>
    intro N env hE r k w h
    cases h with
    | @call _ _ _ arg body _ _ _ _ _ harg hbody hrun =>
      cases harg with
      | @fork _ _ _ rn rs _ _ _ _ hrn hrs =>
        have hpn := ihn N env hE _ _ _ hrn
        have hps := ihs N env hE _ _ _ hrs
        have hnormal := rpu14An_value_bound hσ han hE hrn
        rw [rptWt_zero cn env hzero] at hnormal
        simp only [Nat.add_zero] at hnormal
        have hsafe := rpu14An_value_bound hσ has hE hrs
        have hweight := rpu14PeakSum_weight cs env
        have hsbound : rs.size≤zs.ev N+rpu14PeakSum cs*(encEnv env).size := by omega
        obtain ⟨chosen,hchosen,hsem⟩ := hτ f pf hf
        have hchosenEq : chosen=body := Option.some.inj (hchosen.symm.trans hbody)
        subst chosen
        have hpbody := hsem rn rs _ _ _ hrun
        have hp := rpu14Covered_call (.fork hrn hrs) hbody hrun
          (rpu14Covered_fork hrn hrs hpn hps) hpbody
        exact rpu14SourceCovered_mono hp
          (rpu14PeakCall_budget pn ps pf zn zs cs N (encEnv env).size rn.size rs.size hnormal hsbound)

end Tree
end TreeCalculus
