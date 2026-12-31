/-
# Authenticated retained intermediate data in safe case branches

**`rpu14PeakCaseSafe_rule_sound`** proves the exact original safe-case
peak equation, including the retained scrutinee peak and multiplicative
safe-environment contribution. Every coefficient operation is a checked
child graph, independently of final output and simulated rule count.

Not proved here. Canonical expression/table peak generation, compiler and
resource-root certificates, all-source admission and hierarchy remain
separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakNormalCase
import TreeCalculus.ReflPolyUniformCertAnalysisSafeCase

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakCaseSafe_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hp : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hmul : ∀ a b out, S (rpu14Claim 1 [a,b] out) ↔ rpu14ArithMul a b=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    rpu14PeakCaseSafeRule.Sound S := by
  intro ρ hc
  have hanE := rpu14An_premise han hc (.var 0) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9)
    (by simp [rpu14PeakCaseSafeRule])
  have hpe := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 3) (.var 10) (.var 11)
    (by simp [rpu14PeakCaseSafeRule])
  have hp0 := rpu14Peak_premise hp hc (.var 0) (.var 1) (.var 2) (.var 4) (.var 12) (.var 13)
    (by simp [rpu14PeakCaseSafeRule])
  have hp1 := rpu14Peak_premise hp hc (.var 0) (.var 1) (rpu14VectorConsPattern (.stem .leaf) (.var 2))
    (.var 5) (.var 14) (.var 15) (by simp [rpu14PeakCaseSafeRule])
  have hp2 := rpu14Peak_premise hp hc (.var 0) (.var 1)
    (rpu14VectorConsPattern (.stem .leaf) (rpu14VectorConsPattern (.stem .leaf) (.var 2)))
    (.var 6) (.var 16) (.var 17) (by simp [rpu14PeakCaseSafeRule])
  have hzero := hc (rpu14ClaimPattern 20 [.var 9] .leaf) (by simp [rpu14PeakCaseSafeRule])
  have hsum12 := hc (rpu14ClaimPattern 0 [.var 15,.var 17] (.var 18)) (by simp [rpu14PeakCaseSafeRule])
  have hscalar := hc (rpu14ClaimPattern 26 [.var 18,rpu14PAdd (.var 10) (rpu14PC 2)] (.var 19))
    (by simp [rpu14PeakCaseSafeRule])
  have hsum0 := hc (rpu14ClaimPattern 0 [.var 11,.var 13] (.var 20)) (by simp [rpu14PeakCaseSafeRule])
  have hplus1 := hc (rpu14ClaimPattern 0 [.var 11,rpu14PatternNum 1] (.var 21)) (by simp [rpu14PeakCaseSafeRule])
  have hproduct := hc (rpu14ClaimPattern 1 [.var 18,.var 21] (.var 22)) (by simp [rpu14PeakCaseSafeRule])
  have hsumOut := hc (rpu14ClaimPattern 0 [.var 20,.var 22] (.var 23)) (by simp [rpu14PeakCaseSafeRule])
  simp only [rpu14VectorConsPattern,Rpu14Pattern.value] at hanE hpe hp0 hp1 hp2
  simp only [rpu14ClaimPattern_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hzero hsum12 hscalar hsum0 hplus1 hproduct hsumOut
  simp only [rpu14PeakCaseSafeRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
  apply (hp _ _ _ _ _).mpr
  intro ss ps ks e hss hps hΓ he
  obtain ⟨e0,e1,e2,e3,rfl,he0,he1,he2,he3⟩ := rpu14FoCode_case_shape he
  simp only [Rpu14Pattern.value] at he0 he1 he2 he3
  have hΓ1 : fork (fork leaf (stem leaf)) (ρ 2)=rpu14ContextCode (.sf::ks) := by rw [hΓ];rfl
  have hΓ2 : fork (fork leaf (stem leaf)) (fork (fork leaf (stem leaf)) (ρ 2))=
      rpu14ContextCode (.sf::.sf::ks) := by rw [hΓ];rfl
  obtain ⟨se,ze,ce,hae,hoe⟩ := hanE ss ks e0 hss hΓ he0
  obtain ⟨pe,hape,hope⟩ := hpe ss ps ks e0 hss hps hΓ he0
  obtain ⟨p0,hap0,hop0⟩ := hp0 ss ps ks e1 hss hps hΓ he1
  obtain ⟨p1,hap1,hop1⟩ := hp1 ss ps (.sf::ks) e2 hss hps hΓ1 he2
  obtain ⟨p2,hap2,hop2⟩ := hp2 ss ps (.sf::.sf::ks) e3 hss hps hΓ2 he3
  have fa := rpu14AnCode_fields hoe
  have fe := rpu14PeakCode_fields hope
  have f0 := rpu14PeakCode_fields hop0
  have f1 := rpu14PeakCode_fields hop1
  have f2 := rpu14PeakCode_fields hop2
  have hze := (hz _ _).mp hzero
  rw [fa.2.2,rpu14VectorZero_code] at hze
  have hcz := rpu14RptB_false hze
  have hs12 := (hadd _ _ _).mp hsum12
  rw [f1.2,f2.2,rpu14ArithAdd_num] at hs12
  have hme := (hm _ _ _).mp hscalar
  simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value] at hme
  rw [←hs12,fe.1] at hme
  change rpu14PolyMulC (num (p1.safe+p2.safe)) (rpu14PolyCode (.add pe.normal (.c 2)))=ρ 19 at hme
  rw [rpu14PolyMulC_code] at hme
  have hs0 := (hadd _ _ _).mp hsum0
  rw [fe.2,f0.2,rpu14ArithAdd_num] at hs0
  have hp1e := (hadd _ _ _).mp hplus1
  rw [fe.2,rpu14ArithAdd_num] at hp1e
  have hprode := (hmul _ _ _).mp hproduct
  rw [←hs12,←hp1e,rpu14ArithMul_num] at hprode
  have hsoe := (hadd _ _ _).mp hsumOut
  rw [←hs0,←hprode,rpu14ArithAdd_num] at hsoe
  refine ⟨⟨.add (.add (.add (.add pe.normal p0.normal) p1.normal) p2.normal)
    (rptMulC (p1.safe+p2.safe) (.add pe.normal (.c 2))),
    pe.safe+p0.safe+(p1.safe+p2.safe)*(pe.safe+1)⟩,
    by simp [rpu14PeakAn,hae,hape,hap0,hcz,hap1,hap2],?_⟩
  simp only [rpu14PAdd,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [fe.1,f0.1,f1.1,f2.1,←hme,←hsoe]
  rfl

end Tree
end TreeCalculus
