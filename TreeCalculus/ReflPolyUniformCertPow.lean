/-
# Finite power certificates without unary constants in checker source

**`rpu14ArithPow_num`** gives exact unary exponentiation.
**`rpu14Pow_rules_sound`** proves the two constructor rules, including the
literal multiplication child in the successor rule. A small fixed exponent
therefore authenticates a large charged unary allowance through its source-only
certificate, without placing that unary chain in the fixed validator program.

Not proved here. Canonical power certificate generation and the concrete
resource-root/clock/backend composition remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertArithmeticGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14ArithPow (a : Tree) : Tree → Tree
  | leaf => stem leaf
  | stem n => rpu14ArithMul a (rpu14ArithPow a n)
  | fork _ _ => leaf

theorem rpu14ArithPow_num (a n : Nat) : rpu14ArithPow (num a) (num n)=num (a^n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rpu14ArithMul (num a) (rpu14ArithPow (num a) (num n))=num (a^(n+1))
    rw [ih,rpu14ArithMul_num,Nat.pow_succ,Nat.mul_comm]

def rpu14PowZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 2 [.var 0,.leaf] (.stem .leaf),[]⟩

def rpu14PowSuccRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 2 [.var 0,.stem (.var 1)] (.var 3),
    [rpu14ClaimPattern 2 [.var 0,.var 1] (.var 2),
      rpu14ClaimPattern 1 [.var 0,.var 2] (.var 3)]⟩

def rpu14PowRules : List Rpu14Schema := [rpu14PowZeroRule,rpu14PowSuccRule]

theorem rpu14Pow_rules_sound (S : Tree → Prop)
    (hmul : ∀ a b r, S (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r)
    (hpow : ∀ a n r, S (rpu14Claim 2 [a,n] r) ↔ rpu14ArithPow a n=r) :
    ∀ rule, rule∈rpu14PowRules → rule.Sound S := by
  intro rule hrule
  simp only [rpu14PowRules,List.mem_cons,List.not_mem_nil,or_false] at hrule
  rcases hrule with rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 2 [ρ 0,leaf] (stem leaf))
    exact (hpow _ _ _).mpr rfl
  · intro ρ hp
    have hn := hp (rpu14ClaimPattern 2 [.var 0,.var 1] (.var 2)) (by simp [rpu14PowSuccRule])
    have hm := hp (rpu14ClaimPattern 1 [.var 0,.var 2] (.var 3)) (by simp [rpu14PowSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hn hm
    have hne := (hpow _ _ _).mp hn
    have hme := (hmul _ _ _).mp hm
    change S (rpu14Claim 2 [ρ 0,stem (ρ 1)] (ρ 3))
    apply (hpow _ _ _).mpr
    simpa only [rpu14ArithPow,hne] using hme

end Tree
end TreeCalculus
