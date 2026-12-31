/-
# Canonical charged certificates for both copying examples

**`rpu14VerticalCopyCertificate`** and **`rpu14VerticalFoldCertificate`**
construct accepted source-only resource certificates from the actual power
certificate. Their root labels name the full source table, entry, degree,
unary allowance and literal compiled entry. **`rpu14Vertical_input_charge`**
charges the allowance in the complete descriptor/input framing.

Not proved here. The same fixed U_1 must still perform root binding, clock
construction and backend execution, with leaf default on invalid input.
-/
import TreeCalculus.ReflPolyUniformCertVerticalRules

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14VerticalPowerCertificate : Rpu14CertProof rpu14VerticalRules
    (rpu14Claim 2 [num 2,num 20] (num (2^20))) :=
  rpu14PowCertificate rfl rfl rfl rfl rfl rfl 2 20

def rpu14VerticalCertificate {defs : List RptDef} {f tag : Nat}
    (hrule : rpu14VerticalRules[tag]?=some (rpu14VerticalRootRule defs f)) :
    Rpu14CertProof rpu14VerticalRules
      (rpu14Claim 35 [rpu14DefsCode defs,num f,num 1,num (2^20),fxEntry (rptProg defs) f] (stem leaf)) := by
  have p := rpu14CertSeal hrule [num (2^20)] rfl [rpu14CertPack rpu14VerticalPowerCertificate] rfl
  simpa only [rpu14VerticalRootRule,rpu14ClaimPattern_value,rpu14PatternLiteral_value,
    rpu14PatternNum_value,Rpu14Pattern.value,List.map_cons,List.map_nil,List.getElem?_cons_zero,
    Option.getD_some] using p

def rpu14VerticalCopyCertificate : Rpu14CertProof rpu14VerticalRules
    (rpu14Claim 35 [rpu14DefsCode rpu14VerticalCopyDefs,num 0,num 1,num (2^20),
      fxEntry (rptProg rpu14VerticalCopyDefs) 0] (stem leaf)) :=
  rpu14VerticalCertificate (tag:=6) rfl

def rpu14VerticalFoldCertificate : Rpu14CertProof rpu14VerticalRules
    (rpu14Claim 35 [rpu14DefsCode rpu14VerticalFoldDefs,num 2,num 1,num (2^20),
      fxEntry (rptProg rpu14VerticalFoldDefs) 2] (stem leaf)) :=
  rpu14VerticalCertificate (tag:=7) rfl

def rpu14VerticalInput (certificate source entry allowance compiled x : Tree) : Tree :=
  rpu14FrameList [certificate,source,entry,allowance,compiled,x]

def rpu14VerticalCopyInput (x : Tree) : Tree :=
  rpu14VerticalInput rpu14VerticalCopyCertificate.code (rpu14DefsCode rpu14VerticalCopyDefs)
    (num 0) (num (2^20)) (fxEntry (rptProg rpu14VerticalCopyDefs) 0) x

def rpu14VerticalFoldInput (x : Tree) : Tree :=
  rpu14VerticalInput rpu14VerticalFoldCertificate.code (rpu14DefsCode rpu14VerticalFoldDefs)
    (num 2) (num (2^20)) (fxEntry (rptProg rpu14VerticalFoldDefs) 2) x

theorem rpu14CertNum_size : ∀ n, (num n).size=n+1
  | 0 => rfl
  | n+1 => by simp only [num,size,rpu14CertNum_size n]

theorem rpu14Vertical_input_charge (certificate source entry compiled x : Tree) (C : Nat) :
    C+1≤(rpu14VerticalInput certificate source entry (num C) compiled x).size := by
  have h := rpu14Subtree_size
    (rpu14FrameAt_subtree 3 (rpu14VerticalInput certificate source entry (num C) compiled x))
  change (num C).size≤(rpu14VerticalInput certificate source entry (num C) compiled x).size at h
  rwa [rpu14CertNum_size] at h

end Tree
end TreeCalculus
