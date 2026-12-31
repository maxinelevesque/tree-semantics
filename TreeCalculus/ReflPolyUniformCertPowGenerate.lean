/-
# Computable accepted power certificates with symbolic unary allowance

**`rpu14PowCertificate`** constructs a complete source-only exponentiation
certificate under fixed earlier arithmetic/power rule tags. Its literal tree
contains the power and multiplication children and is proved accepted for
every base and exponent. The fixed checker contains only the small exponent;
large unary outputs remain charged certificate data.

Not proved here. The concrete resource-root rules and the fixed interpreter
frontend still must bind this allowance to the supplied source and code.
-/
import TreeCalculus.ReflPolyUniformCertPow
import TreeCalculus.ReflPolyUniformCertSeal

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14MulCertificate {rules : List Rpu14Schema}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (h2 : rules[2]?=some rpu14MulZeroRule) (h3 : rules[3]?=some rpu14MulSuccRule)
    (a b : Nat) : Rpu14CertProof rules (rpu14Claim 1 [num a,num b] (num (a*b))) where
  code := rpu14MulProof a b
  node := rpu14MulProof_node a b
  good := rpu14MulProof_good h0 h1 h2 h3 a b
  label := rpu14MulProof_label a b

def rpu14PowCertificate {rules : List Rpu14Schema}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (h2 : rules[2]?=some rpu14MulZeroRule) (h3 : rules[3]?=some rpu14MulSuccRule)
    (h4 : rules[4]?=some rpu14PowZeroRule) (h5 : rules[5]?=some rpu14PowSuccRule) :
    ∀ a n, Rpu14CertProof rules (rpu14Claim 2 [num a,num n] (num (a^n)))
  | a,0 => by
    exact rpu14CertSeal h4 [num a] rfl [] rfl
  | a,n+1 => by
    have hp := rpu14PowCertificate h0 h1 h2 h3 h4 h5 a n
    have hm := rpu14MulCertificate h0 h1 h2 h3 a (a^n)
    have he : a*a^n=a^(n+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    rw [he] at hm
    exact rpu14CertSeal h5 [num a,num n,num (a^n),num (a^(n+1))] rfl
      [rpu14CertPack hp,rpu14CertPack hm] rfl

end Tree
end TreeCalculus
