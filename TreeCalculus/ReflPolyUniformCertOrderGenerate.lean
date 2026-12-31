/-
# Canonical maximum and allowance-comparison certificates

**`rpu14MaxCertificate`** and **`rpu14LeCertificate`** emit accepted
source-only proof trees for every natural-number maximum and true comparison.
Their erased runtime data uses only the five finite constructor rules; a host
proof of comparison selects the generator branch and is absent from the code.

Not proved here. These arithmetic certificates do not by themselves establish
the complete original source analysis or all-source resource admission.
-/
import TreeCalculus.ReflPolyUniformCertOrder

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14OrderSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14OrderRules[i]?=some schema → rules[base+i]?=some schema

def rpu14MaxCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14OrderSlots rules base) : ∀ a b,
    Rpu14CertProof rules (rpu14Claim 3 [num a,num b] (num (max a b)))
  | 0,b => by
    simpa only [rpu14MaxZeroRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,
      Rpu14Pattern.value,List.getElem?_cons_zero,Option.getD_some,Nat.zero_max,num]
      using rpu14CertSeal (h 0 _ rfl) [num b] rfl [] rfl
  | a+1,0 => by
    simpa only [rpu14MaxRightZeroRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,
      Rpu14Pattern.value,List.getElem?_cons_zero,Option.getD_some,Nat.max_zero,num]
      using rpu14CertSeal (h 1 _ rfl) [num a] rfl [] rfl
  | a+1,b+1 => by
    have p := rpu14MaxCertificate h a b
    have hm : max (a+1) (b+1)=max a b+1 := by omega
    rw [hm]
    exact rpu14CertSeal (h 2 _ rfl) [num a,num b,num (max a b)] rfl [rpu14CertPack p] rfl

def rpu14LeCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14OrderSlots rules base) : ∀ a b, a≤b →
    Rpu14CertProof rules (rpu14Claim 4 [num a,num b] (stem leaf))
  | 0,b,hb => rpu14CertSeal (h 3 _ rfl) [num b] rfl [] rfl
  | a+1,0,hb => False.elim (by omega)
  | a+1,b+1,hb => by
    have p := rpu14LeCertificate h a b (by omega)
    exact rpu14CertSeal (h 4 _ rfl) [num a,num b] rfl [rpu14CertPack p] rfl

end Tree
end TreeCalculus
