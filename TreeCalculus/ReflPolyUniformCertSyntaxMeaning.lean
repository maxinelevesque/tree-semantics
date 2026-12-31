/-
# Existence of actual original syntax from checked literal certificates

**`rpu14Syntax_certificate_defs`** proves that a successful finite local
verdict with a source-table root names a literal original `RptDef` table.
Every FO constructor and all three fold modes use the same finite
constructor-schema checker. Mathematical relation meanings are
used only in this proof, never called by the executable checking program.

Not proved here. Final runtime root binding, accepted analysis/peak/compiler
claims and canonical descriptor generation remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertSyntaxSound
import TreeCalculus.ReflPolyUniformCertRelation

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14SyntaxRelation : Nat → List Tree → Tree → Prop
  | 40,[t],r => r=stem leaf ∧ ∃ n, t=num n
  | 41,[t],r => r=stem leaf ∧ ∃ m, t=rpu14ModeCode m
  | 42,[t],r => r=stem leaf ∧ ∃ e, t=rpu14FoCode e
  | 43,[t],r => r=stem leaf ∧ ∃ d, t=rpu14DefCode d
  | 44,[t],r => r=stem leaf ∧ ∃ ds, t=rpu14DefsCode ds
  | _,_,_ => False

def rpu14SyntaxMeaning : Tree → Prop := rpu14ClaimRelation rpu14SyntaxRelation

theorem rpu14SyntaxMeaning_num (t : Tree) :
    rpu14SyntaxMeaning (rpu14Claim 40 [t] (stem leaf)) ↔ ∃ n, t=num n := by
  simp [rpu14SyntaxMeaning,rpu14ClaimRelation_code,rpu14SyntaxRelation]

theorem rpu14SyntaxMeaning_mode (t : Tree) :
    rpu14SyntaxMeaning (rpu14Claim 41 [t] (stem leaf)) ↔ ∃ m, t=rpu14ModeCode m := by
  simp [rpu14SyntaxMeaning,rpu14ClaimRelation_code,rpu14SyntaxRelation]

theorem rpu14SyntaxMeaning_fo (t : Tree) :
    rpu14SyntaxMeaning (rpu14Claim 42 [t] (stem leaf)) ↔ ∃ e, t=rpu14FoCode e := by
  simp [rpu14SyntaxMeaning,rpu14ClaimRelation_code,rpu14SyntaxRelation]

theorem rpu14SyntaxMeaning_def (t : Tree) :
    rpu14SyntaxMeaning (rpu14Claim 43 [t] (stem leaf)) ↔ ∃ d, t=rpu14DefCode d := by
  simp [rpu14SyntaxMeaning,rpu14ClaimRelation_code,rpu14SyntaxRelation]

theorem rpu14SyntaxMeaning_defs (t : Tree) :
    rpu14SyntaxMeaning (rpu14Claim 44 [t] (stem leaf)) ↔ ∃ ds, t=rpu14DefsCode ds := by
  simp [rpu14SyntaxMeaning,rpu14ClaimRelation_code,rpu14SyntaxRelation]

theorem rpu14Syntax_certificate_defs (certificate source : Tree)
    (hcheck : rpu14CertAllValue (rpu14Schemas_pred rpu14SyntaxRules) certificate certificate=true)
    (hnode : ∃ payload, certificate=fork rpu14ProofMarker payload)
    (hroot : rpu14CertLabel certificate=rpu14Claim 44 [source] (stem leaf)) :
    ∃ defs, source=rpu14DefsCode defs := by
  have hs := rpu14Schemas_sound
    (rpu14Syntax_rules_sound rpu14SyntaxMeaning rpu14SyntaxMeaning_num rpu14SyntaxMeaning_mode
      rpu14SyntaxMeaning_fo rpu14SyntaxMeaning_def rpu14SyntaxMeaning_defs)
    certificate certificate hcheck hnode
  rw [hroot] at hs
  exact (rpu14SyntaxMeaning_defs source).mp hs

end Tree
end TreeCalculus
