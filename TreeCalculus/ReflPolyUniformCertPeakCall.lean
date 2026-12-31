/-
# Exact authenticated intermediate bounds at foreign calls

**`rpu14PeakCall_rule_sound`** proves the complete call peak rule against
the independent peak analyzer. It authenticates both original annotations,
both child peaks, the actual foreign peak entry, coefficient sum and every
scalar/addition result. Final output size alone is never used as a peak bound.

Not proved here. Peak case rules and canonical peak/table generation,
compiler/resource-root assembly and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakCore
import TreeCalculus.ReflPolyUniformCertAnalysisCall

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakCall_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hp : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hsm : ∀ a out, S (rpu14Claim 23 [a] out) ↔ rpu14VectorSum a=out)
    (hmul : ∀ a b out, S (rpu14Claim 1 [a,b] out) ↔ rpu14ArithMul a b=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    rpu14PeakCallRule.Sound S := by
  intro ρ hc
  have hanN := rpu14An_premise han hc (.var 0) (.var 2) (.var 4) (.var 6) (.var 7) (.var 8)
    (by simp [rpu14PeakCallRule])
  have hanA := rpu14An_premise han hc (.var 0) (.var 2) (.var 5) (.var 9) (.var 10) (.var 11)
    (by simp [rpu14PeakCallRule])
  have hpn := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13)
    (by simp [rpu14PeakCallRule])
  have hpa := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 5) (.var 14) (.var 15)
    (by simp [rpu14PeakCallRule])
  have hlookup := hc (rpu14ClaimPattern 18 [.var 1,.var 3] (rpu14PPeak (.var 16) (.var 17))) (by simp [rpu14PeakCallRule])
  have hzero := hc (rpu14ClaimPattern 20 [.var 8] (.stem .leaf)) (by simp [rpu14PeakCallRule])
  have hnormal := hc (rpu14ClaimPattern 26 [.var 17,.var 10] (.var 18)) (by simp [rpu14PeakCallRule])
  have hsum := hc (rpu14ClaimPattern 23 [.var 11] (.var 19)) (by simp [rpu14PeakCallRule])
  have hproduct := hc (rpu14ClaimPattern 1 [.var 17,.var 19] (.var 20)) (by simp [rpu14PeakCallRule])
  have hsumNP := hc (rpu14ClaimPattern 0 [.var 13,.var 15] (.var 21)) (by simp [rpu14PeakCallRule])
  have hsumOut := hc (rpu14ClaimPattern 0 [.var 21,.var 20] (.var 22)) (by simp [rpu14PeakCallRule])
  simp only [Rpu14Pattern.value] at hanN hanA hpn hpa
  simp only [rpu14ClaimPattern_value,rpu14PPeak,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hlookup hzero hnormal hsum hproduct hsumNP hsumOut
  simp only [rpu14PeakCallRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
  apply (hp _ _ _ _ _).mpr
  intro ss ps ks e hss hps hΓ he
  obtain ⟨f,arg,rfl,hf,harg⟩ := rpu14FoCode_call_shape he
  simp only [Rpu14Pattern.value] at hf harg
  obtain ⟨en,es,rfl,hen,hes⟩ := rpu14FoCode_fork_shape harg
  simp only [Rpu14Pattern.value] at hen hes
  obtain ⟨sn,zn,cn,haN,hoN⟩ := hanN ss ks en hss hΓ hen
  obtain ⟨sa,za,ca,haA,hoA⟩ := hanA ss ks es hss hΓ hes
  obtain ⟨pn,haPN,hoPN⟩ := hpn ss ps ks en hss hps hΓ hen
  obtain ⟨pa,haPA,hoPA⟩ := hpa ss ps ks es hss hps hΓ hes
  have fN := rpu14AnCode_fields hoN
  have fA := rpu14AnCode_fields hoA
  have fpN := rpu14PeakCode_fields hoPN
  have fpA := rpu14PeakCode_fields hoPA
  have hlook := (hl _ _ _).mp hlookup
  rw [hps,hf] at hlook
  obtain ⟨pf,hpf,hpfcode⟩ := rpu14Lookup_encoded rpu14PeakCode ps f _ hlook
  have fpf := rpu14PeakCode_fields hpfcode
  have hze := (hz _ _).mp hzero
  rw [fN.2.2,rpu14VectorZero_code] at hze
  have hcn := rpu14RptB_true hze
  have hne := (hm _ _ _).mp hnormal
  rw [fpf.2,fA.2.1,rpu14PolyMulC_code] at hne
  have hse := (hsm _ _).mp hsum
  rw [fA.2.2,rpu14VectorSum_code] at hse
  have hpe := (hmul _ _ _).mp hproduct
  rw [fpf.2,←hse,rpu14ArithMul_num] at hpe
  have hnpe := (hadd _ _ _).mp hsumNP
  rw [fpN.2,fpA.2,rpu14ArithAdd_num] at hnpe
  have hsoe := (hadd _ _ _).mp hsumOut
  rw [←hnpe,←hpe,rpu14ArithAdd_num] at hsoe
  refine ⟨⟨.add (.add (.add (.add pn.normal pa.normal) (.comp pf.normal zn))
    (rptMulC pf.safe za)) (.c 1),pn.safe+pa.safe+pf.safe*rpu14PeakSum ca⟩,
    by simp [rpu14PeakAn,haN,haA,haPN,haPA,hpf,hcn],?_⟩
  simp only [rpu14PAdd,rpu14PComp,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [fpN.1,fpA.1,fpf.1,fN.2.1,←hne,←hsoe]
  rfl

end Tree
end TreeCalculus
