/-
# Sound original plain and fold intermediate-peak definition rules

**`rpu14PeakDefinition_rules_sound`** authenticates both original computed
definition peaks. Plain code charges the entire retained entry environment;
folds charge the actual result-growth signature and all three foreign peak
multipliers, with every sum and table lookup explicitly checked.

Not proved here. Canonical definition/table peak generation, compiler and
resource-root assembly, all-source admission and hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakTableRules
import TreeCalculus.ReflPolyUniformCertPeakSound
import TreeCalculus.ReflPolyUniformCertDefModel

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakDefinition_rules_sound (S : Tree → Prop)
    (hd : ∀ s p d out, S (rpu14Claim 61 [s,p,d] out) ↔ rpu14PeakDefGraph s p d out)
    (hp : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hmul : ∀ a b out, S (rpu14Claim 1 [a,b] out) ↔ rpu14ArithMul a b=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    ∀ rule, rule∈rpu14PeakDefinitionRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14PeakDefinitionRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · intro ρ hc
    have hpeak := rpu14Peak_premise hp hc (.var 0) (.var 1) rpu14PContext (.var 2) (.var 3) (.var 4)
      (by simp [rpu14PeakDefPlainRule])
    have hscalar := hc (rpu14ClaimPattern 26 [.var 4,rpu14PAdd (rpu14PMul (rpu14PC 2) rpu14PX) (rpu14PC 5)] (.var 5))
      (by simp [rpu14PeakDefPlainRule])
    have hproduct := hc (rpu14ClaimPattern 1 [rpu14PatternNum 2,.var 4] (.var 6)) (by simp [rpu14PeakDefPlainRule])
    simp only [Rpu14Pattern.value] at hpeak
    simp only [rpu14ClaimPattern_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hscalar hproduct
    simp only [rpu14PeakDefPlainRule,rpu14PeakDefPattern_value,Rpu14Pattern.value]
    apply (hd _ _ _ _).mpr
    intro ss ps d hss hps he
    obtain ⟨e,rfl,he'⟩ := rpu14DefCode_plain_shape he
    obtain ⟨p,ha,ho⟩ := hpeak ss ps [.sf,.nrm,.no] e hss hps rfl he'
    have fp := rpu14PeakCode_fields ho
    have hme := (hm _ _ _).mp hscalar
    simp only [rpu14PAdd,rpu14PMul,rpu14PC,rpu14PX,Rpu14Pattern.value,rpu14PatternNum_value] at hme
    rw [fp.2] at hme
    change rpu14PolyMulC (num p.safe) (rpu14PolyCode (.add (.mul (.c 2) .x) (.c 5)))=ρ 5 at hme
    rw [rpu14PolyMulC_code] at hme
    have hpe := (hmul _ _ _).mp hproduct
    rw [fp.2,rpu14ArithMul_num] at hpe
    refine ⟨⟨.add p.normal (rptMulC p.safe (.add (.mul (.c 2) .x) (.c 5))),2*p.safe⟩,
      by simp [rpu14PeakDef,ha],?_⟩
    simp only [rpu14PAdd,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [fp.1,←hme,←hpe]
    rfl
  · intro ρ hc
    have hs0 := hc (rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PSig (.var 11) (.var 8) (.var 13))) (by simp [rpu14PeakDefFoldRule])
    have hs1 := hc (rpu14ClaimPattern 18 [.var 0,.var 3] (rpu14PSig (.var 12) (.var 9) (.var 14))) (by simp [rpu14PeakDefFoldRule])
    have hs2 := hc (rpu14ClaimPattern 18 [.var 0,.var 4] (rpu14PSig (.var 15) (.var 10) (.var 22))) (by simp [rpu14PeakDefFoldRule])
    have hp0 := hc (rpu14ClaimPattern 18 [.var 1,.var 2] (rpu14PPeak (.var 16) (.var 17))) (by simp [rpu14PeakDefFoldRule])
    have hp1 := hc (rpu14ClaimPattern 18 [.var 1,.var 3] (rpu14PPeak (.var 18) (.var 19))) (by simp [rpu14PeakDefFoldRule])
    have hp2 := hc (rpu14ClaimPattern 18 [.var 1,.var 4] (rpu14PPeak (.var 20) (.var 21))) (by simp [rpu14PeakDefFoldRule])
    have hadd01 := hc (rpu14ClaimPattern 0 [.var 17,.var 19] (.var 23)) (by simp [rpu14PeakDefFoldRule])
    have hadd012 := hc (rpu14ClaimPattern 0 [.var 23,.var 21] (.var 24)) (by simp [rpu14PeakDefFoldRule])
    have haddD := hc (rpu14ClaimPattern 0 [.var 24,rpu14PatternNum 10] (.var 25)) (by simp [rpu14PeakDefFoldRule])
    simp only [rpu14ClaimPattern_value,rpu14PSig,rpu14PPeak,rpu14PatternFrame_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hs0 hs1 hs2 hp0 hp1 hp2 hadd01 hadd012 haddD
    simp only [rpu14PeakDefFoldRule,rpu14PeakDefPattern_value,Rpu14Pattern.value]
    apply (hd _ _ _ _).mpr
    intro ss ps d hss hps he
    obtain ⟨f0,f1,f2,m0,m1,m2,rfl,hf0,hf1,hf2,hm0,hm1,hm2⟩ := rpu14DefCode_fold_shape he
    have hls0 := (hl _ _ _).mp hs0
    have hls1 := (hl _ _ _).mp hs1
    have hls2 := (hl _ _ _).mp hs2
    have hlp0 := (hl _ _ _).mp hp0
    have hlp1 := (hl _ _ _).mp hp1
    have hlp2 := (hl _ _ _).mp hp2
    rw [hss,hf0] at hls0
    rw [hss,hf1] at hls1
    rw [hss,hf2] at hls2
    rw [hps,hf0] at hlp0
    rw [hps,hf1] at hlp1
    rw [hps,hf2] at hlp2
    obtain ⟨σ0,hσ0,hcs0⟩ := rpu14Lookup_encoded rpu14SigCode ss f0 _ hls0
    obtain ⟨σ1,hσ1,hcs1⟩ := rpu14Lookup_encoded rpu14SigCode ss f1 _ hls1
    obtain ⟨σ2,hσ2,hcs2⟩ := rpu14Lookup_encoded rpu14SigCode ss f2 _ hls2
    obtain ⟨p0,hp0',hcp0⟩ := rpu14Lookup_encoded rpu14PeakCode ps f0 _ hlp0
    obtain ⟨p1,hp1',hcp1⟩ := rpu14Lookup_encoded rpu14PeakCode ps f1 _ hlp1
    obtain ⟨p2,hp2',hcp2⟩ := rpu14Lookup_encoded rpu14PeakCode ps f2 _ hlp2
    have fs0 := rpu14SigCode_fields hcs0
    have fs1 := rpu14SigCode_fields hcs1
    have fs2 := rpu14SigCode_fields hcs2
    have fp0 := rpu14PeakCode_fields hcp0
    have fp1 := rpu14PeakCode_fields hcp1
    have fp2 := rpu14PeakCode_fields hcp2
    have he01 := (hadd _ _ _).mp hadd01
    rw [fp0.2,fp1.2,rpu14ArithAdd_num] at he01
    have he012 := (hadd _ _ _).mp hadd012
    rw [←he01,fp2.2,rpu14ArithAdd_num] at he012
    have heD := (hadd _ _ _).mp haddD
    rw [←he012,rpu14ArithAdd_num] at heD
    change num (rpu14PeakFoldD p0 p1 p2)=ρ 25 at heD
    refine ⟨⟨.add (.mul (.mul (.add (.mul (.c 2) .x) (.c 1)) (.c (rpu14PeakFoldD p0 p1 p2)))
      (rptFoldZ σ0 σ1 σ2)) (rpu14PeakFoldA p0 p1 p2),rpu14PeakFoldD p0 p1 p2⟩,
      by simp [rpu14PeakDef,hσ0,hσ1,hσ2,hp0',hp1',hp2'],?_⟩
    simp only [rpu14PAdd,rpu14PMul,rpu14PC,rpu14PX,rpu14PFoldZ,rpu14PPeakFoldA,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [fs0.2.1,fs1.2.1,fs2.2.1,fp0.1,fp1.1,fp2.1,←heD]
    rfl

end Tree
end TreeCalculus
