/-
# Sound variable and constructor peak certificates

**`rpu14PeakCore_rules_sound`** proves the normal/safe variable, leaf,
stem and fork peak rules against the actual independent peak computation.
Both the polynomial and safe multiplier come from authenticated typed child
annotations, with a real arithmetic certificate at each fork.

Not proved here. Peak case/call, canonical peak generation, whole-table and
compiler/resource-root assembly and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakModel
import TreeCalculus.ReflPolyUniformCertAnalysisCore

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14PeakVar_rule_sound (S : Tree → Prop)
    (hpeak : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (k : RptK) (hk : k=.nrm ∨ k=.sf) (kind : Rpu14Pattern)
    (hkind : ∀ ρ, kind.value ρ=rpu14KindCode k) : (rpu14PeakVarRule kind).Sound S := by
  intro ρ hp
  have hlookup := hp (rpu14ClaimPattern 18 [.var 2,.var 3] kind) (by simp [rpu14PeakVarRule])
  simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hlookup
  rw [hkind ρ] at hlookup
  simp only [rpu14PeakVarRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
  apply (hpeak _ _ _ _ _).mpr
  intro ss ps ks e hss hps hΓ he
  obtain ⟨i,rfl,hi⟩ := rpu14FoCode_var_shape he
  have hget := (hl _ _ _).mp hlookup
  rw [hΓ,hi] at hget
  have hki : ks[i]?=some k :=
    (rpu14Lookup_typed rpu14KindCode rpu14KindDecode rpu14KindDecode_code ks i k).mp hget
  refine ⟨⟨.c 0,1⟩,?_,rfl⟩
  rcases hk with rfl|rfl <;> simp only [rpu14PeakAn,hki]

def rpu14PeakCoreRules : List Rpu14Schema :=
  [rpu14PeakVarRule .leaf,rpu14PeakVarRule (.stem .leaf),rpu14PeakLeafRule,rpu14PeakStemRule,rpu14PeakForkRule]

theorem rpu14PeakCore_rules_sound (S : Tree → Prop)
    (hpeak : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    ∀ rule, rule∈rpu14PeakCoreRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14PeakCoreRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact rpu14PeakVar_rule_sound S hpeak hl .nrm (Or.inl rfl) .leaf (fun _ => rfl)
  · exact rpu14PeakVar_rule_sound S hpeak hl .sf (Or.inr rfl) (.stem .leaf) (fun _ => rfl)
  · intro ρ hp
    simp only [rpu14PeakLeafRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
    apply (hpeak _ _ _ _ _).mpr
    intro ss ps ks e hss hps hΓ he
    have he' := rpu14FoCode_leaf_shape he
    subst e
    exact ⟨⟨.c 0,1⟩,rfl,rfl⟩
  · intro ρ hp
    have hc := rpu14Peak_premise hpeak hp (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (by simp [rpu14PeakStemRule])
    simp only [Rpu14Pattern.value] at hc
    simp only [rpu14PeakStemRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
    apply (hpeak _ _ _ _ _).mpr
    intro ss ps ks e hss hps hΓ he
    obtain ⟨b,rfl,hb⟩ := rpu14FoCode_stem_shape he
    obtain ⟨p,ha,ho⟩ := hc ss ps ks b hss hps hΓ hb
    have hf := rpu14PeakCode_fields ho
    refine ⟨⟨.add p.normal (.c 1),p.safe⟩,by simp [rpu14PeakAn,ha],?_⟩
    simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [hf.1,hf.2]
    rfl
  · intro ρ hp
    have hlc := rpu14Peak_premise hpeak hp (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6)
      (by simp [rpu14PeakForkRule])
    have hrc := rpu14Peak_premise hpeak hp (.var 0) (.var 1) (.var 2) (.var 4) (.var 7) (.var 8)
      (by simp [rpu14PeakForkRule])
    have hs := hp (rpu14ClaimPattern 0 [.var 6,.var 8] (.var 9)) (by simp [rpu14PeakForkRule])
    simp only [Rpu14Pattern.value] at hlc hrc
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hs
    simp only [rpu14PeakForkRule,rpu14PeakAnPattern_value,Rpu14Pattern.value]
    apply (hpeak _ _ _ _ _).mpr
    intro ss ps ks e hss hps hΓ he
    obtain ⟨l,r,rfl,hl',hr'⟩ := rpu14FoCode_fork_shape he
    obtain ⟨p,ha,ho⟩ := hlc ss ps ks l hss hps hΓ hl'
    obtain ⟨q,hb,hob⟩ := hrc ss ps ks r hss hps hΓ hr'
    have fp := rpu14PeakCode_fields ho
    have fq := rpu14PeakCode_fields hob
    have hse := (hadd _ _ _).mp hs
    rw [fp.2,fq.2,rpu14ArithAdd_num] at hse
    refine ⟨⟨.add (.add p.normal q.normal) (.c 1),p.safe+q.safe⟩,by simp [rpu14PeakAn,ha,hb],?_⟩
    simp only [rpu14PAdd,rpu14PC,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [fp.1,fq.1,←hse]
    rfl

end Tree
end TreeCalculus
