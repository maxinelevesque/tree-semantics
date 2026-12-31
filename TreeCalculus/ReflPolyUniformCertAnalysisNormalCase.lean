/-
# Normal case analysis with exact zero-tail authentication

**`rpu14AnCaseNormal_rule_sound`** verifies the complete original normal
case branch, including every branch analysis, both zero-tail eliminations,
the exact normal-size substitution and both coefficient maxima.
**`rpu14VectorTail_typed`** recovers the actual original tail result from
its structural certificate rather than assuming the returned vector is typed.

Not proved here. Safe case soundness and canonical all-expression analysis,
peak/compiler/resource certificates and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisCall

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14VectorTailValue_code (cs : List Nat) : rpu14VectorTailValue (rpu14VectorCode cs)=
    (rptTl cs).map rpu14VectorCode := by
  cases cs with
  | nil => rfl
  | cons c cs => cases c <;> rfl

theorem rpu14VectorTail_typed (cs : List Nat) (out : Tree)
    (h : Rpu14VectorTail (rpu14VectorCode cs) out) :
    ∃ cs', rptTl cs=some cs' ∧ out=rpu14VectorCode cs' := by
  change rpu14VectorTailValue (rpu14VectorCode cs)=some out at h
  rw [rpu14VectorTailValue_code] at h
  cases ht : rptTl cs with
  | none => simp only [ht,Option.map_none] at h;cases h
  | some cs' =>
    simp only [ht,Option.map_some,Option.some.injEq] at h
    exact ⟨cs',rfl,h.symm⟩

theorem rpu14AnCaseNormal_rule_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (ht : ∀ a out, S (rpu14Claim 21 [a] out) ↔ Rpu14VectorTail a out)
    (hnb : ∀ p out, S (rpu14Claim 25 [p] out) ↔ rpu14PolyNb p=out)
    (hv : ∀ a b out, S (rpu14Claim 11 [a,b] out) ↔ rpu14VectorMax a b=out) :
    rpu14AnCaseNormalRule.Sound S := by
  intro ρ hp
  have hce := rpu14An_premise han hp (.var 0) (.var 1) (.var 2) (.var 6) (.var 7) (.var 8)
    (by simp [rpu14AnCaseNormalRule])
  have hc0 := rpu14An_premise han hp (.var 0) (.var 1) (.var 3) (.var 9) (.var 10) (.var 11)
    (by simp [rpu14AnCaseNormalRule])
  have hc1 := rpu14An_premise han hp (.var 0) (rpu14VectorConsPattern .leaf (.var 1))
    (.var 4) (.var 12) (.var 13) (.var 14) (by simp [rpu14AnCaseNormalRule])
  have hc2 := rpu14An_premise han hp (.var 0)
    (rpu14VectorConsPattern .leaf (rpu14VectorConsPattern .leaf (.var 1)))
    (.var 5) (.var 15) (.var 16) (.var 17) (by simp [rpu14AnCaseNormalRule])
  have hzero := hp (rpu14ClaimPattern 20 [.var 8] (.stem .leaf)) (by simp [rpu14AnCaseNormalRule])
  have ht1 := hp (rpu14ClaimPattern 21 [.var 14] (.var 18)) (by simp [rpu14AnCaseNormalRule])
  have ht2a := hp (rpu14ClaimPattern 21 [.var 17] (.var 23)) (by simp [rpu14AnCaseNormalRule])
  have ht2b := hp (rpu14ClaimPattern 21 [.var 23] (.var 19)) (by simp [rpu14AnCaseNormalRule])
  have hnormal := hp (rpu14ClaimPattern 25 [.var 7] (.var 20)) (by simp [rpu14AnCaseNormalRule])
  have hv12 := hp (rpu14ClaimPattern 11 [.var 18,.var 19] (.var 21)) (by simp [rpu14AnCaseNormalRule])
  have hv0 := hp (rpu14ClaimPattern 11 [.var 11,.var 21] (.var 22)) (by simp [rpu14AnCaseNormalRule])
  simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hzero ht1 ht2a ht2b hnormal hv12 hv0
  simp only [rpu14VectorConsPattern,Rpu14Pattern.value] at hce hc0 hc1 hc2
  simp only [rpu14AnCaseNormalRule,rpu14AnPattern_value,Rpu14Pattern.value]
  apply (han _ _ _ _).mpr
  intro ss ks e hss hΓ he
  obtain ⟨e0,e1,e2,e3,rfl,he0,he1,he2,he3⟩ := rpu14FoCode_case_shape he
  simp only [Rpu14Pattern.value] at he0 he1 he2 he3
  have hΓ1 : fork (fork leaf leaf) (ρ 1)=rpu14ContextCode (.nrm::ks) := by rw [hΓ];rfl
  have hΓ2 : fork (fork leaf leaf) (fork (fork leaf leaf) (ρ 1))=
      rpu14ContextCode (.nrm::.nrm::ks) := by rw [hΓ];rfl
  obtain ⟨se,ze,ce,hae,hoe⟩ := hce ss ks e0 hss hΓ he0
  obtain ⟨s0,z0,c0,ha0,ho0⟩ := hc0 ss ks e1 hss hΓ he1
  obtain ⟨s1,z1,c1,ha1,ho1⟩ := hc1 ss (.nrm::ks) e2 hss hΓ1 he2
  obtain ⟨s2,z2,c2,ha2,ho2⟩ := hc2 ss (.nrm::.nrm::ks) e3 hss hΓ2 he3
  have fe := rpu14AnCode_fields hoe
  have f0 := rpu14AnCode_fields ho0
  have f1 := rpu14AnCode_fields ho1
  have f2 := rpu14AnCode_fields ho2
  have hze := (hz _ _).mp hzero
  rw [fe.2.2,rpu14VectorZero_code] at hze
  have hcz := rpu14RptB_true hze
  have ht1' := (ht _ _).mp ht1
  rw [f1.2.2] at ht1'
  obtain ⟨c1',hc1',hvc1⟩ := rpu14VectorTail_typed c1 _ ht1'
  have ht2a' := (ht _ _).mp ht2a
  rw [f2.2.2] at ht2a'
  obtain ⟨c2a,hc2a,hvc2a⟩ := rpu14VectorTail_typed c2 _ ht2a'
  have ht2b' := (ht _ _).mp ht2b
  rw [hvc2a] at ht2b'
  obtain ⟨c2',hc2',hvc2⟩ := rpu14VectorTail_typed c2a _ ht2b'
  have hTl2 : rptTl2 c2=some c2' := by simp only [rptTl2,hc2a,hc2']
  have hne := (hnb _ _).mp hnormal
  rw [fe.2.1,rpu14PolyNb_code] at hne
  have hv12' := (hv _ _ _).mp hv12
  rw [hvc1,hvc2,rpu14VectorMax_code] at hv12'
  have hv0' := (hv _ _ _).mp hv0
  rw [f0.2.2,←hv12',rpu14VectorMax_code] at hv0'
  refine ⟨.add (.add (.add (.add se (.c 1)) s0) (.comp s1 (rptNb ze))) (.comp s2 (rptNb ze)),
    .add (.add z0 (.comp z1 (rptNb ze))) (.comp z2 (rptNb ze)),rptVMax c0 (rptVMax c1' c2'),
    by simp only [rptAn,hae,hcz,ite_true,ha0,ha1,ha2,hc1',hTl2],?_⟩
  simp only [rpu14PAdd,rpu14PComp,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
  rw [fe.1,f0.1,f1.1,f2.1,f0.2.1,f1.2.1,f2.2.1,←hne,←hv0']
  rfl

end Tree
end TreeCalculus
