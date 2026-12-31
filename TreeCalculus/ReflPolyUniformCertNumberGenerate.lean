/-
# Canonical finite arithmetic-formula certificates

**`rpu14NumberCertificate`** constructs an actual checked certificate for
every bounded numeric expression and fully serialized numeric environment.
Its recursion emits real earlier lookup/add/multiply/maximum children; no
host arithmetic value is trusted by the running checker.

Not proved here. Resource formulas and the final source-only root still
must tie the numeric environment to checked signatures and compiler trees.
-/
import TreeCalculus.ReflPolyUniformCertNumberRules
import TreeCalculus.ReflPolyUniformCertStatsGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def Rpu14Number.Bounded (n : Nat) : Rpu14Number → Prop
  | .c _ => True
  | .v i => i<n
  | .add a b => a.Bounded n ∧ b.Bounded n
  | .mul a b => a.Bounded n ∧ b.Bounded n
  | .max a b => a.Bounded n ∧ b.Bounded n

structure Rpu14NumberKit (rules : List Rpu14Schema) extends Rpu14StatsKit rules where
  numberBase : Nat
  number : ∀ i schema, rpu14NumberRules[i]?=some schema → rules[numberBase+i]?=some schema

def rpu14NumberCertificate {rules : List Rpu14Schema} (K : Rpu14NumberKit rules)
    (ns : List Nat) : ∀ e : Rpu14Number, e.Bounded ns.length →
    Rpu14CertProof rules (rpu14Claim 84 [rpu14VectorCode ns,e.code] (num (e.ev ns)))
  | .c n,_ => rpu14CertSeal (K.number 0 _ rfl) [rpu14VectorCode ns,num n] rfl
      [rpu14CertPack (rpu14SyntaxNumCertificate K.syntaxSlots n)] rfl
  | .v i,h => by
    cases hi : ns[i]? with
    | none =>
      have hge := List.getElem?_eq_none_iff.mp hi
      change i<ns.length at h
      omega
    | some n =>
      have hm : (ns.map num)[i]?=some (num n) := by rw [List.getElem?_map,hi];rfl
      have pl := rpu14LookupCertificate K.lookup0 K.lookup1 (ns.map num) i (num n) hm
      have pn := rpu14SyntaxNumCertificate K.syntaxSlots i
      have p := rpu14CertSeal (K.number 1 _ rfl) [rpu14VectorCode ns,num i,num n] rfl
        [rpu14CertPack pn,rpu14CertPack pl] rfl
      simpa only [Rpu14Number.code,Rpu14Number.ev,hi,Option.getD_some,
        rpu14NumberVarRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,
        Rpu14Pattern.value,rpu14PatternNum_value,List.getElem?_cons_zero,
        List.getElem?_cons_succ] using p
  | .add a b,h => rpu14CertSeal (K.number 2 _ rfl)
      [rpu14VectorCode ns,a.code,b.code,num (a.ev ns),num (b.ev ns),num (a.ev ns+b.ev ns)] rfl
      [rpu14CertPack (rpu14NumberCertificate K ns a h.1),rpu14CertPack (rpu14NumberCertificate K ns b h.2),
       rpu14CertPack (rpu14AddCertificate K.add0 K.add1 (a.ev ns) (b.ev ns))] rfl
  | .mul a b,h => rpu14CertSeal (K.number 3 _ rfl)
      [rpu14VectorCode ns,a.code,b.code,num (a.ev ns),num (b.ev ns),num (a.ev ns*b.ev ns)] rfl
      [rpu14CertPack (rpu14NumberCertificate K ns a h.1),rpu14CertPack (rpu14NumberCertificate K ns b h.2),
       rpu14CertPack (rpu14MulCertificate K.add0 K.add1 K.mul0 K.mul1 (a.ev ns) (b.ev ns))] rfl
  | .max a b,h => rpu14CertSeal (K.number 4 _ rfl)
      [rpu14VectorCode ns,a.code,b.code,num (a.ev ns),num (b.ev ns),num (max (a.ev ns) (b.ev ns))] rfl
      [rpu14CertPack (rpu14NumberCertificate K ns a h.1),rpu14CertPack (rpu14NumberCertificate K ns b h.2),
       rpu14CertPack (rpu14MaxCertificate K.order (a.ev ns) (b.ev ns))] rfl

end Tree
end TreeCalculus
