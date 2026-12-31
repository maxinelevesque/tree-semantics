/-
# Finite polynomial side-operation certificates for case and call

**`rpu14PolyNb_code`** and **`rpu14PolyMulC_code`** identify the exact
original normal-bound and zero-aware scalar constructors. The seven
**`rpu14PolyOps_rules_sound`** clauses cover every typed polynomial and
every unary coefficient without invoking an unchecked polynomial evaluator.

Not proved here. Full source-analysis and peak graph soundness/generation,
compiler/resource certificates and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertAnalysisRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PolyNb : Tree → Tree
  | stem leaf => stem leaf
  | t => fork (num 1) (fork (stem leaf) t)

def rpu14PolyMulC : Tree → Tree → Tree
  | leaf,_ => fork leaf leaf
  | stem k,p => fork (num 2) (fork (fork leaf (stem k)) p)
  | _,_ => leaf

theorem rpu14PolyNb_code (p : RptPoly) : rpu14PolyNb (rpu14PolyCode p)=rpu14PolyCode (rptNb p) := by
  cases p <;> rfl

theorem rpu14PolyMulC_code (k : Nat) (p : RptPoly) :
    rpu14PolyMulC (num k) (rpu14PolyCode p)=rpu14PolyCode (rptMulC k p) := by
  cases k <;> rfl

def rpu14PolyNbXRule : Rpu14Schema := ⟨0,rpu14ClaimPattern 25 [rpu14PX] rpu14PX,[]⟩
def rpu14PolyNbConstRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 25 [.fork .leaf (.var 0)] (rpu14PAdd rpu14PX (.fork .leaf (.var 0))),[]⟩
def rpu14PolyNbBinaryRule (tag : Nat) : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 25 [.fork (rpu14PatternNum tag) (.fork (.var 0) (.var 1))]
    (rpu14PAdd rpu14PX (.fork (rpu14PatternNum tag) (.fork (.var 0) (.var 1)))),[]⟩
def rpu14PolyMulZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 26 [.leaf,.var 0] (rpu14PC 0),[]⟩
def rpu14PolyMulSuccRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 26 [.stem (.var 0),.var 1]
    (rpu14PMul (.fork .leaf (.stem (.var 0))) (.var 1)),[]⟩

def rpu14PolyOpsRules : List Rpu14Schema :=
  [rpu14PolyNbXRule,rpu14PolyNbConstRule,rpu14PolyNbBinaryRule 1,rpu14PolyNbBinaryRule 2,
   rpu14PolyNbBinaryRule 3,rpu14PolyMulZeroRule,rpu14PolyMulSuccRule]

theorem rpu14PolyOps_rules_sound (S : Tree → Prop)
    (hnb : ∀ p out, S (rpu14Claim 25 [p] out) ↔ rpu14PolyNb p=out)
    (hm : ∀ k p out, S (rpu14Claim 26 [k,p] out) ↔ rpu14PolyMulC k p=out) :
    ∀ rule, rule∈rpu14PolyOpsRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14PolyOpsRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hp;exact (hnb _ _).mpr rfl
  · intro ρ hp;exact (hnb _ _).mpr rfl
  · intro ρ hp;exact (hnb _ _).mpr rfl
  · intro ρ hp;exact (hnb _ _).mpr rfl
  · intro ρ hp;exact (hnb _ _).mpr rfl
  · intro ρ hp;exact (hm _ _ _).mpr rfl
  · intro ρ hp;exact (hm _ _ _).mpr rfl

end Tree
end TreeCalculus
