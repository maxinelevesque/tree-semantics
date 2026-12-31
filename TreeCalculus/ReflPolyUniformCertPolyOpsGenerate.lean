/-
# Canonical polynomial side-operation evidence

**`rpu14PolyNbCertificate`** and **`rpu14PolyMulCCertificate`** emit accepted
literal certificates for every original polynomial and unary coefficient,
including the degree-relevant zero multiplier and exact x special case.
Their rule choices are structural source computations, independent of the
normal input later interpreted by U_d.

Not proved here. Whole expression/table/peak/compiler/resource certificate
generation and all-source interpreter admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertPolyOps

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14PolyOpsSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14PolyOpsRules[i]?=some schema → rules[base+i]?=some schema

def rpu14PolyNbCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14PolyOpsSlots rules base) (p : RptPoly) :
    Rpu14CertProof rules (rpu14Claim 25 [rpu14PolyCode p] (rpu14PolyCode (rptNb p))) := by
  cases p with
  | c k => exact rpu14CertSeal (h 1 _ rfl) [num k] rfl [] rfl
  | x => exact rpu14CertSeal (h 0 _ rfl) [] rfl [] rfl
  | add a b => exact rpu14CertSeal (h 2 _ rfl) [rpu14PolyCode a,rpu14PolyCode b] rfl [] rfl
  | mul a b => exact rpu14CertSeal (h 3 _ rfl) [rpu14PolyCode a,rpu14PolyCode b] rfl [] rfl
  | comp a b => exact rpu14CertSeal (h 4 _ rfl) [rpu14PolyCode a,rpu14PolyCode b] rfl [] rfl

def rpu14PolyMulCCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14PolyOpsSlots rules base) (k : Nat) (p : RptPoly) :
    Rpu14CertProof rules (rpu14Claim 26 [num k,rpu14PolyCode p] (rpu14PolyCode (rptMulC k p))) := by
  cases k with
  | zero => exact rpu14CertSeal (h 5 _ rfl) [rpu14PolyCode p] rfl [] rfl
  | succ k => exact rpu14CertSeal (h 6 _ rfl) [num k,rpu14PolyCode p] rfl [] rfl

end Tree
end TreeCalculus
