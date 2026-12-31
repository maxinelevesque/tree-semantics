/-
# Canonical original coefficient-vector computation certificates

**`rpu14VectorAddCertificate`**, **`rpu14VectorMaxCertificate`** and
**`rpu14VectorSmulCertificate`** construct accepted source-only proof trees
for every original coefficient operation. Each cons authenticates its real
arithmetic child and recursively smaller vector child. No runtime argument
or per-input execution trace is part of these source computations.

Not proved here. Complete expression/table/peak/compiler/resource-root
generation and all-source interpreter admission remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertVector
import TreeCalculus.ReflPolyUniformCertOrderGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AddCertificate {rules : List Rpu14Schema}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (a b : Nat) : Rpu14CertProof rules (rpu14Claim 0 [num a,num b] (num (a+b))) where
  code := rpu14AddProof a b
  node := rpu14AddProof_node a b
  good := rpu14AddProof_good h0 h1 a b
  label := rpu14AddProof_label a b

def rpu14VectorSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14VectorRules[i]?=some schema → rules[base+i]?=some schema

def rpu14VectorAddCertificate {rules : List Rpu14Schema} {base : Nat}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (hv : rpu14VectorSlots rules base) : ∀ a b : List Nat,
    Rpu14CertProof rules (rpu14Claim 10 [rpu14VectorCode a,rpu14VectorCode b]
      (rpu14VectorCode (rptVAdd a b)))
  | [],b => rpu14CertSeal (hv 0 _ rfl) [rpu14VectorCode b] rfl [] rfl
  | a::as,[] => rpu14CertSeal (hv 1 _ rfl) [rpu14VectorCode (a::as)] rfl [] rfl
  | a::as,b::bs => by
    have pa := rpu14AddCertificate h0 h1 a b
    have pv := rpu14VectorAddCertificate h0 h1 hv as bs
    exact rpu14CertSeal (hv 2 _ rfl)
      [num a,rpu14VectorCode as,num b,rpu14VectorCode bs,num (a+b),rpu14VectorCode (rptVAdd as bs)] rfl
      [rpu14CertPack pa,rpu14CertPack pv] rfl

def rpu14VectorMaxCertificate {rules : List Rpu14Schema} {base orderBase : Nat}
    (ho : rpu14OrderSlots rules orderBase) (hv : rpu14VectorSlots rules base) : ∀ a b : List Nat,
    Rpu14CertProof rules (rpu14Claim 11 [rpu14VectorCode a,rpu14VectorCode b]
      (rpu14VectorCode (rptVMax a b)))
  | [],b => rpu14CertSeal (hv 3 _ rfl) [rpu14VectorCode b] rfl [] rfl
  | a::as,[] => rpu14CertSeal (hv 4 _ rfl) [rpu14VectorCode (a::as)] rfl [] rfl
  | a::as,b::bs => by
    have pa := rpu14MaxCertificate ho a b
    have pv := rpu14VectorMaxCertificate ho hv as bs
    exact rpu14CertSeal (hv 5 _ rfl)
      [num a,rpu14VectorCode as,num b,rpu14VectorCode bs,num (max a b),rpu14VectorCode (rptVMax as bs)] rfl
      [rpu14CertPack pa,rpu14CertPack pv] rfl

def rpu14VectorSmulCertificate {rules : List Rpu14Schema} {base : Nat}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (h2 : rules[2]?=some rpu14MulZeroRule) (h3 : rules[3]?=some rpu14MulSuccRule)
    (hv : rpu14VectorSlots rules base) (k : Nat) : ∀ a : List Nat,
    Rpu14CertProof rules (rpu14Claim 12 [num k,rpu14VectorCode a]
      (rpu14VectorCode (rptVSmul k a)))
  | [] => rpu14CertSeal (hv 6 _ rfl) [num k] rfl [] rfl
  | a::as => by
    have pa := rpu14MulCertificate h0 h1 h2 h3 k a
    have pv := rpu14VectorSmulCertificate h0 h1 h2 h3 hv k as
    exact rpu14CertSeal (hv 7 _ rfl)
      [num k,num a,rpu14VectorCode as,num (k*a),rpu14VectorCode (rptVSmul k as)] rfl
      [rpu14CertPack pa,rpu14CertPack pv] rfl

end Tree
end TreeCalculus
