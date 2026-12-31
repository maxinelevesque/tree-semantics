/-
# Sound original plain and fold definition-signature certificates

**`rpu14Definition_rules_sound`** proves both literal signature rules
against the original rptDefSig graph. Plain definitions authenticate all
coefficient heads and both sums; folds authenticate all three actual earlier
signatures and every original coefficient-at-most-one guard.

Not proved here. Canonical definition/table generation, peak/compiler and
resource-root certificates, all-source admission and hierarchy remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertDefModel
import TreeCalculus.ReflPolyUniformCertAnalysisSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Definition_rules_sound (S : Tree → Prop)
    (hd : ∀ s d out, S (rpu14Claim 51 [s,d] out) ↔ rpu14DefGraph s d out)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hsp : ∀ a out, S (rpu14Claim 24 [a] out) ↔ rpu14VectorSplit a=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hle : ∀ a b, S (rpu14Claim 4 [a,b] (stem leaf)) ↔ rpu14ArithLe a b=stem leaf) :
    ∀ rule, rule∈rpu14DefinitionRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14DefinitionRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · intro ρ hp
    have ha := rpu14An_premise han hp (.var 0) rpu14PContext (.var 1) (.var 2) (.var 3) (.var 4)
      (by simp [rpu14DefPlainRule])
    have hs0 := hp (rpu14ClaimPattern 24 [.var 4] (rpu14PatternFrame [.var 5,.var 6])) (by simp [rpu14DefPlainRule])
    have hs1 := hp (rpu14ClaimPattern 24 [.var 6] (rpu14PatternFrame [.var 7,.var 8])) (by simp [rpu14DefPlainRule])
    have hs2 := hp (rpu14ClaimPattern 24 [.var 8] (rpu14PatternFrame [.var 9,.var 10])) (by simp [rpu14DefPlainRule])
    have hsum := hp (rpu14ClaimPattern 0 [.var 7,.var 9] (.var 11)) (by simp [rpu14DefPlainRule])
    have hcoef := hp (rpu14ClaimPattern 0 [.var 5,.var 9] (.var 12)) (by simp [rpu14DefPlainRule])
    have hmul := hp (rpu14ClaimPattern 26 [.var 11,rpu14PAdd rpu14PX (rpu14PC 1)] (.var 13)) (by simp [rpu14DefPlainRule])
    simp only [rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hs0 hs1 hs2 hsum hcoef hmul
    simp only [Rpu14Pattern.value] at ha
    simp only [rpu14DefPlainRule,rpu14DefPattern_value,Rpu14Pattern.value]
    apply (hd _ _ _).mpr
    intro ss d hss he
    obtain ⟨e,rfl,he'⟩ := rpu14DefCode_plain_shape he
    obtain ⟨st,sz,cs,haa,hoa⟩ := ha ss [.sf,.nrm,.no] e hss rfl he'
    have fa := rpu14AnCode_fields hoa
    have hsp0 := (hsp _ _).mp hs0
    rw [fa.2.2,rpu14VectorSplit_code] at hsp0
    have f0 := rpu14FramePair_fields hsp0.symm
    have hsp1 := (hsp _ _).mp hs1
    rw [f0.2,rpu14VectorSplit_code] at hsp1
    have f1 := rpu14FramePair_fields hsp1.symm
    have hsp2 := (hsp _ _).mp hs2
    rw [f1.2,rpu14VectorSplit_code] at hsp2
    have f2 := rpu14FramePair_fields hsp2.symm
    have hse := (hadd _ _ _).mp hsum
    rw [f1.1,f2.1,rpu14ArithAdd_num] at hse
    have hce := (hadd _ _ _).mp hcoef
    rw [f0.1,f2.1,rpu14ArithAdd_num] at hce
    have hme := (hm _ _ _).mp hmul
    rw [←hse] at hme
    change rpu14PolyMulC (num ((rptSplit (rptSplit cs).2).1+(rptSplit (rptSplit (rptSplit cs).2).2).1))
      (rpu14PolyCode (.add .x (.c 1)))=ρ 13 at hme
    rw [rpu14PolyMulC_code] at hme
    refine ⟨⟨.add st (.c 2),.add sz
      (rptMulC ((rptSplit (rptSplit cs).2).1+(rptSplit (rptSplit (rptSplit cs).2).2).1) (.add .x (.c 1))),
      (rptSplit cs).1+(rptSplit (rptSplit (rptSplit cs).2).2).1⟩,
      by simp only [rptDefSig,haa],?_⟩
    simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [fa.1,fa.2.1,←hme,←hce]
    rfl
  · intro ρ hp
    have hl0 := hp (rpu14ClaimPattern 18 [.var 0,.var 1] (rpu14PSig (.var 7) (.var 8) (.var 9))) (by simp [rpu14DefFoldRule])
    have hl1 := hp (rpu14ClaimPattern 18 [.var 0,.var 2] (rpu14PSig (.var 10) (.var 11) (.var 12))) (by simp [rpu14DefFoldRule])
    have hl2 := hp (rpu14ClaimPattern 18 [.var 0,.var 3] (rpu14PSig (.var 13) (.var 14) (.var 15))) (by simp [rpu14DefFoldRule])
    have hc0 := hp (rpu14ClaimPattern 4 [.var 9,rpu14PatternNum 1] (.stem .leaf)) (by simp [rpu14DefFoldRule])
    have hc1 := hp (rpu14ClaimPattern 4 [.var 12,rpu14PatternNum 1] (.stem .leaf)) (by simp [rpu14DefFoldRule])
    have hc2 := hp (rpu14ClaimPattern 4 [.var 15,rpu14PatternNum 1] (.stem .leaf)) (by simp [rpu14DefFoldRule])
    simp only [rpu14ClaimPattern_value,rpu14PSig,rpu14PatternFrame_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hl0 hl1 hl2 hc0 hc1 hc2
    simp only [rpu14DefFoldRule,rpu14DefPattern_value,Rpu14Pattern.value]
    apply (hd _ _ _).mpr
    intro ss d hss he
    obtain ⟨f0,f1,f2,m0,m1,m2,rfl,hf0,hf1,hf2,hm0,hm1,hm2⟩ := rpu14DefCode_fold_shape he
    have hlookup0 := (hl _ _ _).mp hl0
    have hlookup1 := (hl _ _ _).mp hl1
    have hlookup2 := (hl _ _ _).mp hl2
    rw [hss,hf0] at hlookup0
    rw [hss,hf1] at hlookup1
    rw [hss,hf2] at hlookup2
    obtain ⟨σ0,hσ0,hcode0⟩ := rpu14Lookup_encoded rpu14SigCode ss f0 _ hlookup0
    obtain ⟨σ1,hσ1,hcode1⟩ := rpu14Lookup_encoded rpu14SigCode ss f1 _ hlookup1
    obtain ⟨σ2,hσ2,hcode2⟩ := rpu14Lookup_encoded rpu14SigCode ss f2 _ hlookup2
    have fs0 := rpu14SigCode_fields hcode0
    have fs1 := rpu14SigCode_fields hcode1
    have fs2 := rpu14SigCode_fields hcode2
    have hle0 := (hle _ _).mp hc0
    have hle1 := (hle _ _).mp hc1
    have hle2 := (hle _ _).mp hc2
    rw [fs0.2.2] at hle0
    rw [fs1.2.2] at hle1
    rw [fs2.2.2] at hle2
    have hguard : σ0.c≤1 ∧ σ1.c≤1 ∧ σ2.c≤1 :=
      ⟨(rpu14ArithLe_num _ _).mp hle0,(rpu14ArithLe_num _ _).mp hle1,(rpu14ArithLe_num _ _).mp hle2⟩
    refine ⟨⟨.mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldT σ0 σ1 σ2),
      .mul (.add (.mul (.c 2) .x) (.c 1)) (rptFoldZ σ0 σ1 σ2),1⟩,
      by simp only [rptDefSig,hσ0,hσ1,hσ2,hguard,and_self,ite_true],?_⟩
    simp only [rpu14PFoldBound,rpu14PMul,rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [fs0.1,fs1.1,fs2.1,fs0.2.1,fs1.2.1,fs2.2.1]
    rfl

end Tree
end TreeCalculus
