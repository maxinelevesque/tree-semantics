/-
# Concrete finite arithmetic rules for the resource certificate

**`rpu14Arithmetic_rules_sound`** verifies the four literal constructor
rules for unary addition and multiplication, including multiplication's
foreign addition premise. **`rpu14ArithAdd_num`** and
**`rpu14ArithMul_num`** identify their exact arithmetic on charged unary
numerals. These operations are proof labels checked by the fixed finite
schema verifier, not host arithmetic executed by the checker.

Not proved here. Canonical serialized derivations and the remaining
source-analysis/compiler rules are still required by the full validator.
-/
import TreeCalculus.ReflPolyUniformCertClaims

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14ArithAdd : Tree → Tree → Tree
  | leaf,b => b
  | stem a,b => stem (rpu14ArithAdd a b)
  | fork _ _,_ => leaf

def rpu14ArithMul : Tree → Tree → Tree
  | leaf,_ => leaf
  | stem a,b => rpu14ArithAdd b (rpu14ArithMul a b)
  | fork _ _,_ => leaf

theorem rpu14ArithAdd_num (a b : Nat) : rpu14ArithAdd (num a) (num b)=num (a+b) := by
  induction a with
  | zero => simp only [num,rpu14ArithAdd,Nat.zero_add]
  | succ a ih => simpa only [num,rpu14ArithAdd,ih,Nat.succ_add] using congrArg Tree.stem ih

theorem rpu14ArithMul_num (a b : Nat) : rpu14ArithMul (num a) (num b)=num (a*b) := by
  induction a with
  | zero => simp only [num,rpu14ArithMul,Nat.zero_mul]
  | succ a ih =>
    simp only [num,rpu14ArithMul,ih,rpu14ArithAdd_num]
    rw [Nat.succ_mul,Nat.add_comm]

def rpu14AddZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 0 [.leaf,.var 0] (.var 0),[]⟩

def rpu14AddSuccRule : Rpu14Schema :=
  ⟨3,rpu14ClaimPattern 0 [.stem (.var 0),.var 1] (.stem (.var 2)),
    [rpu14ClaimPattern 0 [.var 0,.var 1] (.var 2)]⟩

def rpu14MulZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 1 [.leaf,.var 0] .leaf,[]⟩

def rpu14MulSuccRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 1 [.stem (.var 0),.var 1] (.var 3),
    [rpu14ClaimPattern 1 [.var 0,.var 1] (.var 2),
      rpu14ClaimPattern 0 [.var 1,.var 2] (.var 3)]⟩

def rpu14ArithmeticRules : List Rpu14Schema :=
  [rpu14AddZeroRule,rpu14AddSuccRule,rpu14MulZeroRule,rpu14MulSuccRule]

theorem rpu14Arithmetic_rules_sound (operations : Nat → List Tree → Option Tree)
    (hadd : ∀ a b, operations 0 [a,b]=some (rpu14ArithAdd a b))
    (hmul : ∀ a b, operations 1 [a,b]=some (rpu14ArithMul a b)) :
    ∀ rule, rule∈rpu14ArithmeticRules → rule.Sound (rpu14ClaimMeaning operations) := by
  intro rule hrule
  simp only [rpu14ArithmeticRules,List.mem_cons,List.not_mem_nil,or_false] at hrule
  rcases hrule with rfl|rfl|rfl|rfl
  · intro ρ hp
    change rpu14ClaimMeaning operations ((rpu14ClaimPattern 0 [.leaf,.var 0] (.var 0)).value ρ)
    rw [rpu14ClaimPattern_value]
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,rpu14ClaimMeaning_code,hadd,rpu14ArithAdd]
  · intro ρ hp
    have hprev := hp (rpu14ClaimPattern 0 [.var 0,.var 1] (.var 2)) (by simp [rpu14AddSuccRule])
    rw [rpu14ClaimPattern_value,rpu14ClaimMeaning_code] at hprev
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hadd,Option.some.injEq] at hprev
    change rpu14ClaimMeaning operations
      ((rpu14ClaimPattern 0 [.stem (.var 0),.var 1] (.stem (.var 2))).value ρ)
    rw [rpu14ClaimPattern_value,rpu14ClaimMeaning_code]
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hadd,rpu14ArithAdd,hprev]
  · intro ρ hp
    change rpu14ClaimMeaning operations ((rpu14ClaimPattern 1 [.leaf,.var 0] .leaf).value ρ)
    rw [rpu14ClaimPattern_value,rpu14ClaimMeaning_code]
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hmul,rpu14ArithMul]
  · intro ρ hp
    have hm := hp (rpu14ClaimPattern 1 [.var 0,.var 1] (.var 2)) (by simp [rpu14MulSuccRule])
    have ha := hp (rpu14ClaimPattern 0 [.var 1,.var 2] (.var 3)) (by simp [rpu14MulSuccRule])
    rw [rpu14ClaimPattern_value,rpu14ClaimMeaning_code] at hm ha
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hmul,Option.some.injEq] at hm
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hadd,Option.some.injEq] at ha
    change rpu14ClaimMeaning operations
      ((rpu14ClaimPattern 1 [.stem (.var 0),.var 1] (.var 3)).value ρ)
    rw [rpu14ClaimPattern_value,rpu14ClaimMeaning_code]
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value,hmul,rpu14ArithMul,hm,ha]

end Tree
end TreeCalculus
