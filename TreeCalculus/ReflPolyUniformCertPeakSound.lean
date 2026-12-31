/-
# Soundness of the complete independent expression-peak theory

**`rpu14PeakAnalysis_rules_sound`** proves all eight finite peak-analysis
rules against the actual independent peak algorithm. It includes normal
and safe case, retained environments, actual foreign peaks and every
coefficient operation, separately from the original time/output signature.

Not proved here. Canonical peak/table/compiler/resource-root generation,
full all-source runtime admission and the fresh hierarchy remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertPeakSafeCase

namespace TreeCalculus
namespace Tree

theorem rpu14PeakAnalysis_rules_sound (S : Tree → Prop)
    (han : ∀ s Γ e out, S (rpu14Claim 50 [s,Γ,e] out) ↔ rpu14AnGraph s Γ e out)
    (hp : ∀ s p Γ e out, S (rpu14Claim 60 [s,p,Γ,e] out) ↔ rpu14PeakAnGraph s p Γ e out)
    (hl : ∀ xs i out, S (rpu14Claim 18 [xs,i] out) ↔ Rpu14Lookup xs i out)
    (hz : ∀ a out, S (rpu14Claim 20 [a] out) ↔ rpu14VectorZero a=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out)
    (hnb : ∀ p out, S (rpu14Claim 25 [p] out) ↔ rpu14PolyNb p=out)
    (hsm : ∀ a out, S (rpu14Claim 23 [a] out) ↔ rpu14VectorSum a=out)
    (hmul : ∀ a b out, S (rpu14Claim 1 [a,b] out) ↔ rpu14ArithMul a b=out)
    (hadd : ∀ a b out, S (rpu14Claim 0 [a,b] out) ↔ rpu14ArithAdd a b=out) :
    ∀ rule, rule∈rpu14PeakAnalysisRules → rule.Sound S := by
  have hcore := rpu14PeakCore_rules_sound S hp hl hadd
  intro rule hr
  simp only [rpu14PeakAnalysisRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hcore _ (by simp [rpu14PeakCoreRules])
  · exact hcore _ (by simp [rpu14PeakCoreRules])
  · exact hcore _ (by simp [rpu14PeakCoreRules])
  · exact hcore _ (by simp [rpu14PeakCoreRules])
  · exact hcore _ (by simp [rpu14PeakCoreRules])
  · exact rpu14PeakCaseNormal_rule_sound S han hp hz hnb hm hadd
  · exact rpu14PeakCaseSafe_rule_sound S han hp hz hm hmul hadd
  · exact rpu14PeakCall_rule_sound S han hp hl hz hm hsm hmul hadd

end Tree
end TreeCalculus
