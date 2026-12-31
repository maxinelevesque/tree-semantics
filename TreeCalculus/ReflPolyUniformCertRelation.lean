/-
# Relational meanings for finite certificate graph claims

**`rpu14ClaimRelation_code`** identifies every literal operation/argument/
result claim with its mathematical relation. This permits source-analysis
judgments conditional on typed input contexts while separate concrete syntax
rules establish existence of the source at a final descriptor root.

Not proved here. No relation is executed by this interface; every runtime
admission test must still be one of the finite compiled constructor schemas.
-/
import TreeCalculus.ReflPolyUniformCertClaims

namespace TreeCalculus
namespace Tree

def rpu14ClaimRelation (relations : Nat → List Tree → Tree → Prop) (t : Tree) : Prop :=
  ∃ op args r, rpu14ClaimDecode t=some (op,args,r) ∧ relations op args r

theorem rpu14ClaimRelation_code (relations : Nat → List Tree → Tree → Prop)
    (op : Nat) (args : List Tree) (r : Tree) :
    rpu14ClaimRelation relations (rpu14Claim op args r) ↔ relations op args r := by
  simp only [rpu14ClaimRelation,rpu14ClaimDecode_code,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨op',args',r',⟨ho,ha,hr⟩,hv⟩
    subst op';subst args';subst r';exact hv
  · intro h;exact ⟨op,args,r,⟨rfl,rfl,rfl⟩,h⟩

end Tree
end TreeCalculus
