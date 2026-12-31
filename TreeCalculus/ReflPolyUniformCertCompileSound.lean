/-
# Sound literal compilation certificates for all FO expressions

**`rpu14Compile_rules_sound`** proves every environment-index and compiler
rule against actual nthT and comp. It recovers typed children from the
literal source constructors and uses exact closure-template equalities for
all rules, including case abstraction and literal foreign-call indices.

Not proved here. Canonical compiler generation and complete table/self-code,
numeric resource-root assembly and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileValues

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Compile_rules_sound (S : Tree → Prop)
    (hn : ∀ i out, S (rpu14Claim 70 [i] out) ↔ rpu14NthGraph i out)
    (hc : ∀ e out, S (rpu14Claim 71 [e] out) ↔ rpu14CompGraph e out) :
    ∀ rule, rule∈rpu14CompileRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14CompileRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    simp only [rpu14NthZeroRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value,rpu14PatternLiteral_value]
    exact (hn _ _).mpr ⟨0,rfl,rfl⟩
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 70 [.var 0] (.var 1)) (by simp [rpu14NthSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    obtain ⟨n,hi,ho⟩ := (hn _ _).mp hh
    simp only [rpu14NthSuccRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hn _ _).mpr
    refine ⟨n+1,?_,?_⟩
    · rw [hi];rfl
    · rw [rpu14PVar_value]
      simp only [Rpu14Pattern.value]
      rw [ho]
      rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 70 [.var 0] (.var 1)) (by simp [rpu14CompVarRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    obtain ⟨n,hni,ho⟩ := (hn _ _).mp hh
    simp only [rpu14CompVarRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _).mpr
    intro e he
    obtain ⟨i,rfl,hi⟩ := rpu14FoCode_var_shape he
    have hsame : n=i := num_injective _ _ (hni.symm.trans hi)
    subst n
    rw [rpu14PVar_value]
    simp only [Rpu14Pattern.value]
    rw [ho]
    rfl
  · intro ρ hp
    simp only [rpu14CompLeafRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hc _ _).mpr
    intro e he
    have he' := rpu14FoCode_leaf_shape he
    subst e
    rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 71 [.var 0] (.var 1)) (by simp [rpu14CompStemRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    have hchild := (hc _ _).mp hh
    simp only [rpu14CompStemRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil]
    apply (hc _ _).mpr
    intro e he
    obtain ⟨b,rfl,hb⟩ := rpu14FoCode_stem_shape he
    have hout := hchild b hb
    rw [rpu14PStem_value]
    simp only [Rpu14Pattern.value]
    rw [hout]
    rfl
  · intro ρ hp
    have h1 := hp (rpu14ClaimPattern 71 [.var 0] (.var 2)) (by simp [rpu14CompForkRule])
    have h2 := hp (rpu14ClaimPattern 71 [.var 1] (.var 3)) (by simp [rpu14CompForkRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at h1 h2
    simp only [rpu14CompForkRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil]
    apply (hc _ _).mpr
    intro e he
    obtain ⟨a,b,rfl,ha,hb⟩ := rpu14FoCode_fork_shape he
    have ha' := (hc _ _).mp h1 a ha
    have hb' := (hc _ _).mp h2 b hb
    rw [rpu14PFork_value]
    simp only [Rpu14Pattern.value]
    rw [ha',hb']
    rfl
  · intro ρ hp
    have h0 := hp (rpu14ClaimPattern 71 [.var 0] (.var 4)) (by simp [rpu14CompCaseRule])
    have h1 := hp (rpu14ClaimPattern 71 [.var 1] (.var 5)) (by simp [rpu14CompCaseRule])
    have h2 := hp (rpu14ClaimPattern 71 [.var 2] (.var 6)) (by simp [rpu14CompCaseRule])
    have h3 := hp (rpu14ClaimPattern 71 [.var 3] (.var 7)) (by simp [rpu14CompCaseRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at h0 h1 h2 h3
    simp only [rpu14CompCaseRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil]
    apply (hc _ _).mpr
    intro e he
    obtain ⟨e0,e1,e2,e3,rfl,he0,he1,he2,he3⟩ := rpu14FoCode_case_shape he
    simp only [Rpu14Pattern.value] at he0 he1 he2 he3
    have ho0 := (hc _ _).mp h0 e0 he0
    have ho1 := (hc _ _).mp h1 e1 he1
    have ho2 := (hc _ _).mp h2 e2 he2
    have ho3 := (hc _ _).mp h3 e3 he3
    rw [rpu14PCase_value]
    simp only [Rpu14Pattern.value]
    rw [ho0,ho1,ho2,ho3]
    rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 71 [.var 1] (.var 2)) (by simp [rpu14CompCallRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    simp only [rpu14CompCallRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil]
    apply (hc _ _).mpr
    intro e he
    obtain ⟨f,b,rfl,hf,hb⟩ := rpu14FoCode_call_shape he
    simp only [Rpu14Pattern.value] at hf hb
    have hout := (hc _ _).mp hh b hb
    rw [rpu14PCall_value]
    simp only [Rpu14Pattern.value]
    rw [hf,hout]
    rfl

end Tree
end TreeCalculus
