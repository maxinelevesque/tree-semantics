/-
# Computable canonical certificates for unary arithmetic

**`rpu14AddProof_good`** and **`rpu14MulProof_good`** prove acceptance of the
explicit recursive certificate generators for every pair of unary inputs.
The multiplication certificate contains both its actual recursive child and
the foreign addition derivation. The claims and all values are serialized
in full; no per-input source execution trace occurs in these certificates.

Not proved here. Canonical checking/peak/compiler derivations and descriptor
root construction remain to extend these arithmetic generators.
-/
import TreeCalculus.ReflPolyUniformCertArithmetic
import TreeCalculus.ReflPolyUniformCertGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AddProof : Nat → Nat → Tree
  | 0,b => rpu14Schema_node rpu14AddZeroRule 0 [num b] []
  | a+1,b => rpu14Schema_node rpu14AddSuccRule 1
      [num a,num b,num (a+b)] [rpu14AddProof a b]

def rpu14MulProof : Nat → Nat → Tree
  | 0,b => rpu14Schema_node rpu14MulZeroRule 2 [num b] []
  | a+1,b => rpu14Schema_node rpu14MulSuccRule 3
      [num a,num b,num (a*b),num ((a+1)*b)] [rpu14MulProof a b,rpu14AddProof b (a*b)]

theorem rpu14AddProof_label (a b : Nat) :
    rpu14CertLabel (rpu14AddProof a b)=rpu14Claim 0 [num a,num b] (num (a+b)) := by
  cases a with
  | zero =>
    rw [rpu14AddProof,rpu14SchemaNode_label]
    change rpu14Claim 0 [leaf,num b] (num b)=rpu14Claim 0 [num 0,num b] (num (0+b))
    rw [Nat.zero_add]
    rfl
  | succ a =>
    rw [rpu14AddProof,rpu14SchemaNode_label]
    change rpu14Claim 0 [stem (num a),num b] (stem (num (a+b)))=
      rpu14Claim 0 [num (a+1),num b] (num ((a+1)+b))
    rw [Nat.succ_add]
    rfl

theorem rpu14MulProof_label (a b : Nat) :
    rpu14CertLabel (rpu14MulProof a b)=rpu14Claim 1 [num a,num b] (num (a*b)) := by
  cases a with
  | zero =>
    rw [rpu14MulProof,rpu14SchemaNode_label]
    change rpu14Claim 1 [leaf,num b] leaf=rpu14Claim 1 [num 0,num b] (num (0*b))
    rw [Nat.zero_mul]
    rfl
  | succ a =>
    rw [rpu14MulProof,rpu14SchemaNode_label]
    rfl

theorem rpu14AddProof_node (a b : Nat) : ∃ payload, rpu14AddProof a b=fork rpu14ProofMarker payload := by
  cases a <;> exact ⟨_,rfl⟩

theorem rpu14MulProof_node (a b : Nat) : ∃ payload, rpu14MulProof a b=fork rpu14ProofMarker payload := by
  cases a <;> exact ⟨_,rfl⟩

theorem rpu14AddProof_good {rules : List Rpu14Schema}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule) :
    ∀ a b, rpu14CertificateGood rules (rpu14AddProof a b)
  | 0,b => by
    apply rpu14SchemaNode_good h0 [num b] [] rfl rfl
    · intro child hc;simp at hc
    · intro child hc;simp at hc
    · intro j p hp;simp [rpu14AddZeroRule] at hp
  | a+1,b => by
    have ih := rpu14AddProof_good h0 h1 a b
    apply rpu14SchemaNode_good h1 [num a,num b,num (a+b)] [rpu14AddProof a b] rfl rfl
    · intro child hc
      simp only [List.mem_singleton] at hc
      subst child
      exact ih
    · intro child hc
      simp only [List.mem_singleton] at hc
      subst child
      exact rpu14AddProof_node a b
    · intro j p hp
      cases j with
      | zero =>
        simp only [rpu14AddSuccRule,List.getElem?_cons_zero,Option.some.injEq] at hp
        subst p
        simpa [rpu14ClaimPattern_value,Rpu14Pattern.value] using rpu14AddProof_label a b
      | succ j => simp [rpu14AddSuccRule] at hp

theorem rpu14MulProof_good {rules : List Rpu14Schema}
    (h0 : rules[0]?=some rpu14AddZeroRule) (h1 : rules[1]?=some rpu14AddSuccRule)
    (h2 : rules[2]?=some rpu14MulZeroRule) (h3 : rules[3]?=some rpu14MulSuccRule) :
    ∀ a b, rpu14CertificateGood rules (rpu14MulProof a b)
  | 0,b => by
    apply rpu14SchemaNode_good h2 [num b] [] rfl rfl
    · intro child hc;simp at hc
    · intro child hc;simp at hc
    · intro j p hp;simp [rpu14MulZeroRule] at hp
  | a+1,b => by
    have ih := rpu14MulProof_good h0 h1 h2 h3 a b
    have ha := rpu14AddProof_good h0 h1 b (a*b)
    apply rpu14SchemaNode_good h3 [num a,num b,num (a*b),num ((a+1)*b)]
      [rpu14MulProof a b,rpu14AddProof b (a*b)] rfl rfl
    · intro child hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact ih
      · exact ha
    · intro child hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl
      · exact rpu14MulProof_node a b
      · exact rpu14AddProof_node b (a*b)
    · intro j p hp
      cases j with
      | zero =>
        simp only [rpu14MulSuccRule,List.getElem?_cons_zero,Option.some.injEq] at hp
        subst p
        simpa [rpu14ClaimPattern_value,Rpu14Pattern.value] using rpu14MulProof_label a b
      | succ j =>
        cases j with
        | zero =>
          simp only [rpu14MulSuccRule,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hp
          subst p
          simpa [rpu14ClaimPattern_value,Rpu14Pattern.value,Nat.succ_mul,Nat.add_comm] using
            rpu14AddProof_label b (a*b)
        | succ j => simp [rpu14MulSuccRule] at hp

end Tree
end TreeCalculus
