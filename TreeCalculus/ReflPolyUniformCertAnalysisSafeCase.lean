/-
# Safe case analysis with both bound-head coefficients authenticated

**`rpu14AnCaseSafe_rule_sound`** proves the complete original safe-case
analysis, including the nonzero test, three exact splits, both coefficient
maxima, the zero-aware size multiplier, vector maxima, scalar multiplication
and final vector addition. Every operand is recovered from typed child
analyses or earlier authenticated graph claims.

Not proved here. Canonical certificates for every successful analysis,
peak/compiler/resource clusters and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisNormalCase

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14RptB_false {b : Bool} (h : rptB b=leaf) : b=false := by
  cases b with
  | false => rfl
  | true => cases h

theorem rpu14FramePair_fields {a b c d : Tree} (h : rpu14FrameList [a,b]=rpu14FrameList [c,d]) :
    a=c ∧ b=d := ⟨congrArg (rpu14FrameAt 0) h,congrArg (rpu14FrameAt 1) h⟩

theorem rpu14AnCaseSafe_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hsp : ∀ a out, S (rpu14Claim 24 [a] out) ↔ rpu14VectorSplit a=out)
    (hmx : ∀ a b out, S (rpu14Claim 3 [a,b] out) ↔ rpu14ArithMax a b=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hv : ∀ a b out, S (rpu14Claim 11 [a,b] out) ↔ rpu14VectorMax a b=out)
    (hvs : ∀ k a out, S (rpu14Claim 12 [k,a] out) ↔ rpu14VectorSmul k a=out)
    (hva : ∀ a b out, S (rpu14Claim 10 [a,b] out) ↔ rpu14VectorAdd a b=out) :
    rpu14AnCaseSafeRule.Sound S := by
  intro ρ hp
  have hce := rpu14An_premise han hp (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8)
    (by simp [rpu14AnCaseSafeRule])
  have hc0 := rpu14An_premise han hp (.var 0) (.var 1) (.var 3) (.var 9) (.var 10) (.var 11)
    (by simp [rpu14AnCaseSafeRule])
  have hc1 := rpu14An_premise han hp (.var 0) (rpu14VectorConsPattern (.stem .leaf) (.var 1))
    (.var 4) (.var 12) (.var 13) (.var 14) (by simp [rpu14AnCaseSafeRule])
  have hc2 := rpu14An_premise han hp (.var 0)
    (rpu14VectorConsPattern (.stem .leaf) (rpu14VectorConsPattern (.stem .leaf) (.var 1)))
    (.var 5) (.var 15) (.var 16) (.var 17) (by simp [rpu14AnCaseSafeRule])
  have hzero := hp (rpu14ClaimPattern 20 [.var 8] .leaf) (by simp [rpu14AnCaseSafeRule])
  have hsplit1 := hp (rpu14ClaimPattern 24 [.var 14] (rpu14PatternFrame [.var 18,.var 19]))
    (by simp [rpu14AnCaseSafeRule])
  have hsplit2 := hp (rpu14ClaimPattern 24 [.var 17] (rpu14PatternFrame [.var 20,.var 21]))
    (by simp [rpu14AnCaseSafeRule])
  have hsplit22 := hp (rpu14ClaimPattern 24 [.var 21] (rpu14PatternFrame [.var 22,.var 23]))
    (by simp [rpu14AnCaseSafeRule])
  have hmax2 := hp (rpu14ClaimPattern 3 [.var 20,.var 22] (.var 24)) (by simp [rpu14AnCaseSafeRule])
  have hmax1 := hp (rpu14ClaimPattern 3 [.var 18,.var 24] (.var 25)) (by simp [rpu14AnCaseSafeRule])
  have hmul := hp (rpu14ClaimPattern 26 [.var 25,.var 7] (.var 26)) (by simp [rpu14AnCaseSafeRule])
  have hv12 := hp (rpu14ClaimPattern 11 [.var 19,.var 23] (.var 27)) (by simp [rpu14AnCaseSafeRule])
  have hv0 := hp (rpu14ClaimPattern 11 [.var 11,.var 27] (.var 28)) (by simp [rpu14AnCaseSafeRule])
  have hsmul := hp (rpu14ClaimPattern 12 [.var 25,.var 8] (.var 29)) (by simp [rpu14AnCaseSafeRule])
  have hadd := hp (rpu14ClaimPattern 10 [.var 28,.var 29] (.var 30)) (by simp [rpu14AnCaseSafeRule])
  simp only [rpu14ClaimPattern_value,rpu14PatternFrame_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hzero hsplit1 hsplit2 hsplit22 hmax2 hmax1 hmul hv12 hv0 hsmul hadd
  simp only [rpu14VectorConsPattern,Rpu14Pattern.value] at hce hc0 hc1 hc2
  simp only [rpu14AnCaseSafeRule,rpu14AnPattern_value,Rpu14Pattern.value]
  apply (han _ _ _ _).mpr
  intro ss ks e hss hΓ he
  obtain ⟨e0,e1,e2,e3,rfl,he0,he1,he2,he3⟩ := rpu14FoCode_case_shape he
  simp only [Rpu14Pattern.value] at he0 he1 he2 he3
  have hΓ1 : fork (fork leaf (stem leaf)) (ρ 1)=rpu14ContextCode (.sf::ks) := by rw [hΓ];rfl
  have hΓ2 : fork (fork leaf (stem leaf)) (fork (fork leaf (stem leaf)) (ρ 1))=
      rpu14ContextCode (.sf::.sf::ks) := by rw [hΓ];rfl
  obtain ⟨se,ze,ce,hae,hoe⟩ := hce ss ks e0 hss hΓ he0
  obtain ⟨s0,z0,c0,ha0,ho0⟩ := hc0 ss ks e1 hss hΓ he1
  obtain ⟨s1,z1,c1,ha1,ho1⟩ := hc1 ss (.sf::ks) e2 hss hΓ1 he2
  obtain ⟨s2,z2,c2,ha2,ho2⟩ := hc2 ss (.sf::.sf::ks) e3 hss hΓ2 he3
  have fe := rpu14AnCode_fields hoe
  have f0 := rpu14AnCode_fields ho0
  have f1 := rpu14AnCode_fields ho1
  have f2 := rpu14AnCode_fields ho2
  have hze := (hz _ _).mp hzero
  rw [fe.2.2,rpu14VectorZero_code] at hze
  have hcz := rpu14RptB_false hze
  have hsp1 := (hsp _ _).mp hsplit1
  rw [f1.2.2,rpu14VectorSplit_code] at hsp1
  have fs1 := rpu14FramePair_fields hsp1.symm
  have hsp2 := (hsp _ _).mp hsplit2
  rw [f2.2.2,rpu14VectorSplit_code] at hsp2
  have fs2 := rpu14FramePair_fields hsp2.symm
  have hsp22 := (hsp _ _).mp hsplit22
  rw [fs2.2,rpu14VectorSplit_code] at hsp22
  have fs22 := rpu14FramePair_fields hsp22.symm
  have hmx2 := (hmx _ _ _).mp hmax2
  rw [fs2.1,fs22.1,rpu14ArithMax_num] at hmx2
  have hmx1 := (hmx _ _ _).mp hmax1
  rw [fs1.1,←hmx2,rpu14ArithMax_num] at hmx1
  change num (rptM c1 c2)=ρ 25 at hmx1
  have hme := (hm _ _ _).mp hmul
  rw [←hmx1,fe.2.1,rpu14PolyMulC_code] at hme
  have hve12 := (hv _ _ _).mp hv12
  rw [fs1.2,fs22.2,rpu14VectorMax_code] at hve12
  have hve0 := (hv _ _ _).mp hv0
  rw [f0.2.2,←hve12,rpu14VectorMax_code] at hve0
  have hvse := (hvs _ _ _).mp hsmul
  rw [←hmx1,fe.2.2,rpu14VectorSmul_code] at hvse
  have hvae := (hva _ _ _).mp hadd
  rw [←hve0,←hvse,rpu14VectorAdd_code] at hvae
  refine ⟨.add (.add (.add (.add se (.c 1)) s0) s1) s2,
    .add (.add (.add z0 z1) z2) (rptMulC (rptM c1 c2) ze),
    rptVAdd (rptVMax c0 (rptVMax (rptSplit c1).2 (rptSplit (rptSplit c2).2).2)) (rptVSmul (rptM c1 c2) ce),
    by simp only [rptAn,hae,hcz,Bool.false_eq_true,ite_false,ha0,ha1,ha2],?_⟩
  simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [fe.1,f0.1,f1.1,f2.1,f0.2.1,f1.2.1,f2.2.1,←hme,←hvae]
  rfl

end Tree
end TreeCalculus
