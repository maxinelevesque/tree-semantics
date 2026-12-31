/-
# Canonical literal compiler certificates for arbitrary original expressions

**`rpu14NthCertificate`** constructs exact environment-index code evidence.
**`rpu14CompCertificate`** constructs accepted source-only compiler evidence
for every original FO expression, including both case closures and literal
foreign indices. The emitted result is the actual comp tree, with no host
evaluator installed in the runtime certificate checker.

Not proved here. Complete program/self-code and entry generation, numeric
resource-root certificates and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertCompileRules
import TreeCalculus.ReflPolyUniformCertSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14CompileSlots (rules : List Rpu14Schema) (base : Nat) : Prop :=
  ∀ i schema, rpu14CompileRules[i]?=some schema → rules[base+i]?=some schema

def rpu14NthCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14CompileSlots rules base) : ∀ i, Rpu14CertProof rules (rpu14Claim 70 [num i] (nthT i))
  | 0 => rpu14CertSeal (h 0 _ rfl) [] rfl [] rfl
  | i+1 => by
    have p := rpu14NthCertificate h i
    exact rpu14CertSeal (h 1 _ rfl) [num i,nthT i] rfl [rpu14CertPack p] rfl

def rpu14CompCertificate {rules : List Rpu14Schema} {base : Nat}
    (h : rpu14CompileSlots rules base) : ∀ e : FO,
    Rpu14CertProof rules (rpu14Claim 71 [rpu14FoCode e] (comp e))
  | .var i => by
    have p := rpu14NthCertificate h i
    exact rpu14CertSeal (h 2 _ rfl) [num i,nthT i] rfl [rpu14CertPack p] rfl
  | .leaf => rpu14CertSeal (h 3 _ rfl) [] rfl [] rfl
  | .stem e => by
    have p := rpu14CompCertificate h e
    exact rpu14CertSeal (h 4 _ rfl) [rpu14FoCode e,comp e] rfl [rpu14CertPack p] rfl
  | .fork a b => by
    have pa := rpu14CompCertificate h a
    have pb := rpu14CompCertificate h b
    exact rpu14CertSeal (h 5 _ rfl) [rpu14FoCode a,rpu14FoCode b,comp a,comp b] rfl
      [rpu14CertPack pa,rpu14CertPack pb] rfl
  | .case e a b c => by
    have pe := rpu14CompCertificate h e
    have pa := rpu14CompCertificate h a
    have pb := rpu14CompCertificate h b
    have pc := rpu14CompCertificate h c
    exact rpu14CertSeal (h 6 _ rfl)
      [rpu14FoCode e,rpu14FoCode a,rpu14FoCode b,rpu14FoCode c,comp e,comp a,comp b,comp c] rfl
      [rpu14CertPack pe,rpu14CertPack pa,rpu14CertPack pb,rpu14CertPack pc] rfl
  | .call f e => by
    have p := rpu14CompCertificate h e
    exact rpu14CertSeal (h 7 _ rfl) [num f,rpu14FoCode e,comp e] rfl [rpu14CertPack p] rfl

end Tree
end TreeCalculus
