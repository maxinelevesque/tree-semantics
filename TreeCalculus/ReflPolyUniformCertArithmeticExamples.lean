/-
# Actual acceptance and rejection by the finite-schema tree checker

**`rpu14ArithmeticExample_eval`** runs the actual compiled finite verifier
on a two-node addition derivation and returns true. Its child concludes
zero-plus-one equals one; its parent concludes one-plus-one equals two.
**`rpu14ArithmeticForged_eval`** runs the same checker on an altered parent
whose required child result disagrees with the literal child and returns
false. **`rpu14ArithmeticExample_meaning`** applies the finite-rule soundness
theorem to the accepted serialized derivation.

Not proved here. These arithmetic examples are a validator component; the
full source/peak/compilation certificate and own-tier interpreter remain.
-/
import TreeCalculus.ReflPolyUniformCertArithmetic

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14ArithmeticOps : Nat → List Tree → Option Tree
  | 0,[a,b] => some (rpu14ArithAdd a b)
  | 1,[a,b] => some (rpu14ArithMul a b)
  | _,_ => none

def rpu14ArithmeticExampleChild : Tree :=
  rpu14Schema_node rpu14AddZeroRule 0 [num 1] []

def rpu14ArithmeticExample : Tree :=
  rpu14Schema_node rpu14AddSuccRule 1 [leaf,num 1,num 1] [rpu14ArithmeticExampleChild]

def rpu14ArithmeticForged : Tree :=
  rpu14Schema_node rpu14AddSuccRule 1 [leaf,num 1,num 2] [rpu14ArithmeticExampleChild]

def rpu14ArithmeticPred : Rpu14CertPred := rpu14Schemas_pred rpu14ArithmeticRules

theorem rpu14ArithmeticExample_verdict :
    rpu14CertAllValue rpu14ArithmeticPred rpu14ArithmeticExample rpu14ArithmeticExample=true := by
  decide +kernel

theorem rpu14ArithmeticForged_verdict :
    rpu14CertAllValue rpu14ArithmeticPred rpu14ArithmeticForged rpu14ArithmeticForged=false := by
  decide +kernel

theorem rpu14ArithmeticExample_eval (s : Tree) :
    Eval (rpu14CertTree rpu14ArithmeticPred) (fork rpu14ArithmeticExample s) (stem leaf) := by
  simpa only [rpu14ArithmeticExample_verdict,rptB,ite_true] using
    rpu14CertAll_eval rpu14ArithmeticPred rpu14ArithmeticExample s

theorem rpu14ArithmeticForged_eval (s : Tree) :
    Eval (rpu14CertTree rpu14ArithmeticPred) (fork rpu14ArithmeticForged s) leaf := by
  simpa only [rpu14ArithmeticForged_verdict,rptB,Bool.false_eq_true,ite_false] using
    rpu14CertAll_eval rpu14ArithmeticPred rpu14ArithmeticForged s

theorem rpu14ArithmeticExample_meaning :
    rpu14ClaimMeaning rpu14ArithmeticOps (rpu14Claim 0 [num 1,num 1] (num 2)) := by
  have hs := rpu14Schemas_sound
    (rpu14Arithmetic_rules_sound rpu14ArithmeticOps (fun _ _ => rfl) (fun _ _ => rfl))
    rpu14ArithmeticExample rpu14ArithmeticExample rpu14ArithmeticExample_verdict
    (show ∃ payload, rpu14ArithmeticExample=fork rpu14ProofMarker payload from ⟨_,rfl⟩)
  have he : rpu14CertLabel rpu14ArithmeticExample=rpu14Claim 0 [num 1,num 1] (num 2) := by
    decide +kernel
  rwa [he] at hs

end Tree
end TreeCalculus
