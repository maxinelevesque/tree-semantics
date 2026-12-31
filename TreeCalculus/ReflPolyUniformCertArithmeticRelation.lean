/-
# Arithmetic rules inside a combined resource-certificate theory

**`rpu14Arithmetic_relation_sound`** embeds the exact four addition and
multiplication schemas in any relation with their concrete graph meanings.
This permits the same runtime rule list to include genuine source-resource
claims while preserving arithmetic soundness.

Not proved here. The combined resource-root rules and full descriptor
frontend still must authenticate the actual source and literal compiled code.
-/
import TreeCalculus.ReflPolyUniformCertPowGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Arithmetic_relation_sound (S : Tree → Prop)
    (hadd : ∀ a b r, S (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r)
    (hmul : ∀ a b r, S (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r) :
    ∀ rule, rule∈rpu14ArithmeticRules → rule.Sound S := by
  intro rule hrule
  simp only [rpu14ArithmeticRules,List.mem_cons,List.not_mem_nil,or_false] at hrule
  rcases hrule with rfl|rfl|rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 0 [leaf,ρ 0] (ρ 0))
    exact (hadd _ _ _).mpr rfl
  · intro ρ hp
    have hs := hp (rpu14ClaimPattern 0 [.var 0,.var 1] (.var 2)) (by simp [rpu14AddSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hs
    have he := (hadd _ _ _).mp hs
    change S (rpu14Claim 0 [stem (ρ 0),ρ 1] (stem (ρ 2)))
    apply (hadd _ _ _).mpr
    exact congrArg Tree.stem he
  · intro ρ hp
    change S (rpu14Claim 1 [leaf,ρ 0] leaf)
    exact (hmul _ _ _).mpr rfl
  · intro ρ hp
    have hm := hp (rpu14ClaimPattern 1 [.var 0,.var 1] (.var 2)) (by simp [rpu14MulSuccRule])
    have ha := hp (rpu14ClaimPattern 0 [.var 1,.var 2] (.var 3)) (by simp [rpu14MulSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hm ha
    have hme := (hmul _ _ _).mp hm
    have hae := (hadd _ _ _).mp ha
    change S (rpu14Claim 1 [stem (ρ 0),ρ 1] (ρ 3))
    apply (hmul _ _ _).mpr
    simpa only [rpu14ArithMul,hme] using hae

end Tree
end TreeCalculus
