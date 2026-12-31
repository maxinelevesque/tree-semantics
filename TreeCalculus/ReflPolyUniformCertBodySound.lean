/-
# Sound literal body quotation for plain and every fold mode

**`rpu14BodyCode_rules_sound`** authenticates the exact original body of
every definition at its actual table position. Fold clauses use the proved
four-index template and all twenty-seven literal mode combinations; no
callee body expansion or semantic code replacement occurs.

Not proved here. Complete program/self/entry rule soundness/canonical
generation, numeric resource roots and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertProgramModel
import TreeCalculus.ReflPolyUniformCertDefModel

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14BodyFold_rule_sound (S : Tree → Prop)
    (hb : ∀ d i out, S (rpu14Claim 74 [d,i] out) ↔ rpu14BodyCodeGraph d i out)
    (ms ml mr : RptMode) : (rpu14BodyFoldRule ms ml mr).Sound S := by
  intro ρ hp
  simp only [rpu14BodyFoldRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value,rpu14PatternLiteral_value]
  apply (hb _ _ _).mpr
  intro d f hd hf
  obtain ⟨g0,g1,g2,m0,m1,m2,rfl,hg0,hg1,hg2,hm0,hm1,hm2⟩ := rpu14DefCode_fold_shape hd
  have hms := rpu14Codec_injective _ _ rpu14ModeDecode_code hm0
  have hml := rpu14Codec_injective _ _ rpu14ModeDecode_code hm1
  have hmr := rpu14Codec_injective _ _ rpu14ModeDecode_code hm2
  subst m0 m1 m2
  have hmap : ∀ i, (rpu14FourPatterns i).value ρ=num (rpu14FourIndices f g0 g1 g2 i) := by
    intro i
    cases i with
    | zero => exact hf
    | succ i =>
      cases i with
      | zero => exact hg0
      | succ i =>
        cases i with
        | zero => exact hg1
        | succ i =>
          cases i with
          | zero => exact hg2
          | succ i => exact hf
  rw [rpu14PFoCode_value _ ρ _ hmap,rpu14Fold_template]
  rfl

theorem rpu14BodyCode_rules_sound (S : Tree → Prop)
    (hb : ∀ d i out, S (rpu14Claim 74 [d,i] out) ↔ rpu14BodyCodeGraph d i out) :
    ∀ rule, rule∈rpu14BodyCodeRules → rule.Sound S := by
  intro rule hr
  rcases List.mem_cons.mp hr with rfl|hfold
  · intro ρ hp
    simp only [rpu14BodyPlainRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    apply (hb _ _ _).mpr
    intro d f hd hf
    obtain ⟨e,rfl,he⟩ := rpu14DefCode_plain_shape hd
    simp only [rpu14PFOCase,Rpu14Pattern.value,rpu14PatternNum_value]
    rw [he]
    rfl
  · obtain ⟨ms,hms,hfold⟩ := List.mem_flatMap.mp hfold
    obtain ⟨ml,hml,hfold⟩ := List.mem_flatMap.mp hfold
    obtain ⟨mr,hmr,rfl⟩ := List.mem_map.mp hfold
    exact rpu14BodyFold_rule_sound S hb ms ml mr

end Tree
end TreeCalculus
