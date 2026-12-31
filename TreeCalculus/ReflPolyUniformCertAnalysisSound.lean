/-
# Soundness of the complete original expression-analysis certificate cluster

**`rpu14Analysis_rules_sound`** proves all eight literal analysis rules
simultaneously against the original rptAn graph, including normal and safe
case and actual foreign lookup. Every side computation has an explicit
graph interface backed by the finite arithmetic/vector/polynomial rules.

Not proved here. Canonical analysis generation, whole-table and peak
checking, compiler/resource-root certificates and full all-source admission
remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisSafeCase

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Analysis_rules_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hl : ∀ xs i y, S (rpu14Claim 18 [xs,i] y) ↔ Rpu14Lookup xs i y)
    (hu : ∀ i out, S (rpu14Claim 22 [i] out) ↔ rpu14VectorUnit i=out)
    (hva : ∀ a b out, S (rpu14Claim 10 [a,b] out) ↔ rpu14VectorAdd a b=out)
    (hvs : ∀ k a out, S (rpu14Claim 12 [k,a] out) ↔ rpu14VectorSmul k a=out)
    (hv : ∀ a b out, S (rpu14Claim 11 [a,b] out) ↔ rpu14VectorMax a b=out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (ht : ∀ a out, S (rpu14Claim 21 [a] out) ↔ Rpu14VectorTail a out)
    (hsp : ∀ a out, S (rpu14Claim 24 [a] out) ↔ rpu14VectorSplit a=out)
    (hnb : ∀ p out, S (rpu14Claim 25 [p] out) ↔ rpu14PolyNb p=out)
    (hmx : ∀ a b out, S (rpu14Claim 3 [a,b] out) ↔ rpu14ArithMax a b=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out) :
    ∀ rule, rule∈rpu14AnalysisRules → rule.Sound S := by
  have hcore := rpu14AnalysisCore_rules_sound S han hl hu hva
  intro rule hr
  simp only [rpu14AnalysisRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hcore _ (by simp [rpu14AnalysisCoreRules])
  · exact hcore _ (by simp [rpu14AnalysisCoreRules])
  · exact hcore _ (by simp [rpu14AnalysisCoreRules])
  · exact hcore _ (by simp [rpu14AnalysisCoreRules])
  · exact hcore _ (by simp [rpu14AnalysisCoreRules])
  · exact rpu14AnCaseNormal_rule_sound S han hz ht hnb hv
  · exact rpu14AnCaseSafe_rule_sound S han hz hsp hmx hm hv hvs hva
  · exact rpu14AnCall_rule_sound S han hl hz hm hvs

end Tree
end TreeCalculus
