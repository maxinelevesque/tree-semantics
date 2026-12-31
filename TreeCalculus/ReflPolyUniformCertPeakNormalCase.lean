/-
# Authenticated peak bounds through normal case branches

**`rpu14PeakCaseNormal_rule_sound`** proves the original normal-case
peak equation, including retained scrutinee/branch peaks, both normal-bound
substitutions, the accumulated safe-size multiplier and all safe sums.
Each field is recovered from typed child computations or exact arithmetic.

Not proved here. Safe peak case and canonical expression/table peak
generation, compiler/resource-root assembly and all-source admission remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakCall

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakCaseNormal_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hp : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hnb : ∀ p out, S (rpu14Claim 25 [p] out) ↔ rpu14PolyNb p=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    rpu14PeakCaseNormalRule.Sound S := by
  intro ρ hc
  have hanE := rpu14An_premise han hc (.var 0) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9)
    (by simp [rpu14PeakCaseNormalRule])
  have hpe := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 3) (.var 10) (.var 11)
    (by simp [rpu14PeakCaseNormalRule])
  have hp0 := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13)
    (by simp [rpu14PeakCaseNormalRule])
  have hp1 := rpu14Peak_premise hp hc (.var 0) (.var 1) (rpu14VectorConsPattern .leaf (.var 2))
    (.var 5) (.var 14) (.var 15) (by simp [rpu14PeakCaseNormalRule])
  have hp2 := rpu14Peak_premise hp hc (.var 0) (.var 1)
    (rpu14VectorConsPattern .leaf (rpu14VectorConsPattern .leaf (.var 2)))
    (.var 6) (.var 16) (.var 17) (by simp [rpu14PeakCaseNormalRule])
  have hzero := hc (rpu14ClaimPattern 20 [.var 9] (.stem .leaf)) (by simp [rpu14PeakCaseNormalRule])
  have hnormal := hc (rpu14ClaimPattern 25 [.var 8] (.var 18)) (by simp [rpu14PeakCaseNormalRule])
  have hsum12 := hc (rpu14ClaimPattern 0 [.var 15,.var 17] (.var 19)) (by simp [rpu14PeakCaseNormalRule])
  have hmul := hc (rpu14ClaimPattern 26 [.var 19,rpu14PAdd (.var 8) (rpu14PC 1)] (.var 20))
    (by simp [rpu14PeakCaseNormalRule])
  have hsum0 := hc (rpu14ClaimPattern 0 [.var 11,.var 13] (.var 21)) (by simp [rpu14PeakCaseNormalRule])
  have hsum1 := hc (rpu14ClaimPattern 0 [.var 21,.var 15] (.var 22)) (by simp [rpu14PeakCaseNormalRule])
  have hsum2 := hc (rpu14ClaimPattern 0 [.var 22,.var 17] (.var 23)) (by simp [rpu14PeakCaseNormalRule])
  simp only [rpu14VectorConsPattern,Rpu14Pattern.value] at hanE hpe hp0 hp1 hp2
  simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hzero hnormal hsum12 hmul hsum0 hsum1 hsum2
  simp only [rpu14PeakCaseNormalRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
  apply (hp _ _ _ _ _).mpr
  intro ss ps ks e hss hps hΓ he
  obtain ⟨e0,e1,e2,e3,rfl,he0,he1,he2,he3⟩ := rpu14FoCode_case_shape he
  simp only [Rpu14Pattern.value] at he0 he1 he2 he3
  have hΓ1 : fork (fork leaf leaf) (ρ 2)=rpu14ContextCode (.nrm::ks) := by rw [hΓ];rfl
  have hΓ2 : fork (fork leaf leaf) (fork (fork leaf leaf) (ρ 2))=
      rpu14ContextCode (.nrm::.nrm::ks) := by rw [hΓ];rfl
  obtain ⟨se,ze,ce,hae,hoe⟩ := hanE ss ks e0 hss hΓ he0
  obtain ⟨pe,hape,hope⟩ := hpe ss ps ks e0 hss hps hΓ he0
  obtain ⟨p0,hap0,hop0⟩ := hp0 ss ps ks e1 hss hps hΓ he1
  obtain ⟨p1,hap1,hop1⟩ := hp1 ss ps (.nrm::ks) e2 hss hps hΓ1 he2
  obtain ⟨p2,hap2,hop2⟩ := hp2 ss ps (.nrm::.nrm::ks) e3 hss hps hΓ2 he3
  have fa := rpu14AnCode_fields hoe
  have fe := rpu14PeakCode_fields hope
  have f0 := rpu14PeakCode_fields hop0
  have f1 := rpu14PeakCode_fields hop1
  have f2 := rpu14PeakCode_fields hop2
  have hze := (hz _ _).mp hzero
  rw [fa.2.2,rpu14VectorZero_code] at hze
  have hcz := rpu14RptB_true hze
  have hne := (hnb _ _).mp hnormal
  rw [fa.2.1,rpu14PolyNb_code] at hne
  have hs12 := (hadd _ _ _).mp hsum12
  rw [f1.2,f2.2,rpu14ArithAdd_num] at hs12
  have hme := (hm _ _ _).mp hmul
  simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value] at hme
  rw [←hs12,fa.2.1] at hme
  change rpu14PolyMulC (num (p1.safe+p2.safe)) (rpu14PolyCode (.add ze (.c 1)))=ρ 20 at hme
  rw [rpu14PolyMulC_code] at hme
  have hs0 := (hadd _ _ _).mp hsum0
  rw [fe.2,f0.2,rpu14ArithAdd_num] at hs0
  have hs1 := (hadd _ _ _).mp hsum1
  rw [←hs0,f1.2,rpu14ArithAdd_num] at hs1
  have hs2 := (hadd _ _ _).mp hsum2
  rw [←hs1,f2.2,rpu14ArithAdd_num] at hs2
  refine ⟨⟨.add (.add (.add (.add pe.normal p0.normal) (.comp p1.normal (rptNb ze)))
    (.comp p2.normal (rptNb ze))) (rptMulC (p1.safe+p2.safe) (.add ze (.c 1))),
    pe.safe+p0.safe+p1.safe+p2.safe⟩,by simp [rpu14PeakAn,hae,hape,hap0,hcz,hap1,hap2],?_⟩
  simp only [rpu14PAdd,rpu14PComp,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [fe.1,f0.1,f1.1,f2.1,←hne,←hme,←hs2]
  rfl

end Tree
end TreeCalculus
