/-
# Finite maximum and resource-comparison certificate rules

**`rpu14Order_rules_sound`** authenticates maximum and unary comparison
through five literal constructor rules. **`rpu14ArithMax_num`** and
**`rpu14ArithLe_num`** identify their exact natural-number graphs. The
rules can be embedded into the source-only analysis/resource theory without
installing a host arithmetic test in the running validator.

Not proved here. Polynomial and vector annotation equations, complete
source-analysis certificates and all-source admission remain separate
obligations.
-/
import TreeCalculus.ReflPolyUniformCertArithmeticRelation

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14ArithMax : Tree → Tree → Tree
  | leaf,b => b
  | stem a,leaf => stem a
  | stem a,stem b => stem (rpu14ArithMax a b)
  | _,_ => leaf

def rpu14ArithLe : Tree → Tree → Tree
  | leaf,_ => stem leaf
  | stem a,stem b => rpu14ArithLe a b
  | _,_ => leaf

theorem rpu14ArithMax_num (a b : Nat) : rpu14ArithMax (num a) (num b)=num (max a b) := by
  induction a generalizing b with
  | zero => simp only [num,rpu14ArithMax,Nat.zero_max]
  | succ a ih =>
    cases b with
    | zero => simp only [num,rpu14ArithMax,Nat.max_zero]
    | succ b =>
      have hm : max (a+1) (b+1)=max a b+1 := by omega
      change stem (rpu14ArithMax (num a) (num b))=num (max (a+1) (b+1))
      rw [ih,hm]
      rfl

theorem rpu14ArithLe_num (a b : Nat) : rpu14ArithLe (num a) (num b)=stem leaf ↔ a≤b := by
  induction a generalizing b with
  | zero =>
    constructor
    · intro h;exact Nat.zero_le _
    · intro h;rfl
  | succ a ih =>
    cases b with
    | zero =>
      constructor
      · intro h;cases h
      · intro h;omega
    | succ b => simpa only [num,rpu14ArithLe,Nat.succ_le_succ_iff] using ih b

def rpu14MaxZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 3 [.leaf,.var 0] (.var 0),[]⟩
def rpu14MaxRightZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 3 [.stem (.var 0),.leaf] (.stem (.var 0)),[]⟩
def rpu14MaxSuccRule : Rpu14Schema :=
  ⟨3,rpu14ClaimPattern 3 [.stem (.var 0),.stem (.var 1)] (.stem (.var 2)),
    [rpu14ClaimPattern 3 [.var 0,.var 1] (.var 2)]⟩
def rpu14LeZeroRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 4 [.leaf,.var 0] (.stem .leaf),[]⟩
def rpu14LeSuccRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 4 [.stem (.var 0),.stem (.var 1)] (.stem .leaf),
    [rpu14ClaimPattern 4 [.var 0,.var 1] (.stem .leaf)]⟩
def rpu14OrderRules : List Rpu14Schema :=
  [rpu14MaxZeroRule,rpu14MaxRightZeroRule,rpu14MaxSuccRule,rpu14LeZeroRule,rpu14LeSuccRule]

theorem rpu14Order_rules_sound (S : Tree → Prop)
    (hmax : ∀ a b r, S (rpu14Claim 3 [a,b] r) ↔ rpu14ArithMax a b=r)
    (hle : ∀ a b, S (rpu14Claim 4 [a,b] (stem leaf)) ↔ rpu14ArithLe a b=stem leaf) :
    ∀ rule, rule∈rpu14OrderRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14OrderRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    change S (rpu14Claim 3 [leaf,ρ 0] (ρ 0))
    exact (hmax _ _ _).mpr rfl
  · intro ρ hp
    change S (rpu14Claim 3 [stem (ρ 0),leaf] (stem (ρ 0)))
    exact (hmax _ _ _).mpr rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 3 [.var 0,.var 1] (.var 2)) (by simp [rpu14MaxSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    have he := (hmax _ _ _).mp hh
    change S (rpu14Claim 3 [stem (ρ 0),stem (ρ 1)] (stem (ρ 2)))
    exact (hmax _ _ _).mpr (congrArg Tree.stem he)
  · intro ρ hp
    change S (rpu14Claim 4 [leaf,ρ 0] (stem leaf))
    exact (hle _ _).mpr rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 4 [.var 0,.var 1] (.stem .leaf)) (by simp [rpu14LeSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    have he := (hle _ _).mp hh
    change S (rpu14Claim 4 [stem (ρ 0),stem (ρ 1)] (stem leaf))
    exact (hle _ _).mpr he

end Tree
end TreeCalculus
