/-
# Literal coefficient-vector computation certificates

**`rpu14VectorAdd_code`**, **`rpu14VectorMax_code`** and
**`rpu14VectorSmul_code`** identify the finite tree algorithms with the
original safe-coefficient operations. **`rpu14Vector_rules_sound`** proves
the eight executable Horn clauses for their graph claims, including exact
padding and scalar multiplication. These are source-only computations.

Not proved here. The complete analysis/peak/compiler rule clusters and
canonical all-source descriptor generation remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertOrder
import TreeCalculus.ReflPolyUniformCertTypes

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14VectorCons (x xs : Tree) : Tree := fork (fork leaf x) xs
def rpu14VectorConsPattern (x xs : Rpu14Pattern) : Rpu14Pattern := .fork (.fork .leaf x) xs

def rpu14VectorAdd : Tree → Tree → Tree
  | leaf,b => b
  | a,leaf => a
  | fork (fork leaf x) xs,fork (fork leaf y) ys =>
      rpu14VectorCons (rpu14ArithAdd x y) (rpu14VectorAdd xs ys)
  | _,_ => leaf

def rpu14VectorMax : Tree → Tree → Tree
  | leaf,b => b
  | a,leaf => a
  | fork (fork leaf x) xs,fork (fork leaf y) ys =>
      rpu14VectorCons (rpu14ArithMax x y) (rpu14VectorMax xs ys)
  | _,_ => leaf

def rpu14VectorSmul (k : Tree) : Tree → Tree
  | leaf => leaf
  | fork (fork leaf x) xs => rpu14VectorCons (rpu14ArithMul k x) (rpu14VectorSmul k xs)
  | _ => leaf

theorem rpu14VectorAdd_nil_right (a : Tree) : rpu14VectorAdd a leaf=a := by cases a <;> rfl
theorem rpu14VectorMax_nil_right (a : Tree) : rpu14VectorMax a leaf=a := by cases a <;> rfl

theorem rpu14VectorAdd_code (a b : List Nat) :
    rpu14VectorAdd (rpu14VectorCode a) (rpu14VectorCode b)=rpu14VectorCode (rptVAdd a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => exact rpu14VectorAdd_nil_right _
    | cons y ys =>
      simp only [rpu14VectorCode,List.map_cons,rpu14FrameList,rpu14VectorAdd,rpu14VectorCons,
        rpu14ArithAdd_num,rptVAdd]
      exact congrArg (fork (fork leaf (num (x+y)))) (ih ys)

theorem rpu14VectorMax_code (a b : List Nat) :
    rpu14VectorMax (rpu14VectorCode a) (rpu14VectorCode b)=rpu14VectorCode (rptVMax a b) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => exact rpu14VectorMax_nil_right _
    | cons y ys =>
      simp only [rpu14VectorCode,List.map_cons,rpu14FrameList,rpu14VectorMax,rpu14VectorCons,
        rpu14ArithMax_num,rptVMax]
      exact congrArg (fork (fork leaf (num (max x y)))) (ih ys)

theorem rpu14VectorSmul_code (k : Nat) (a : List Nat) :
    rpu14VectorSmul (num k) (rpu14VectorCode a)=rpu14VectorCode (rptVSmul k a) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simpa only [rpu14VectorCode,List.map_cons,rpu14FrameList,rpu14VectorSmul,rpu14VectorCons,
      rpu14ArithMul_num,rptVSmul,Function.comp_def] using
      congrArg (fork (fork leaf (num (k*x)))) ih

def rpu14VectorLeftRule (op : Nat) : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern op [.leaf,.var 0] (.var 0),[]⟩
def rpu14VectorRightRule (op : Nat) : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern op [.var 0,.leaf] (.var 0),[]⟩
def rpu14VectorConsRule (op arith : Nat) : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern op
    [rpu14VectorConsPattern (.var 0) (.var 1),rpu14VectorConsPattern (.var 2) (.var 3)]
    (rpu14VectorConsPattern (.var 4) (.var 5)),
    [rpu14ClaimPattern arith [.var 0,.var 2] (.var 4),rpu14ClaimPattern op [.var 1,.var 3] (.var 5)]⟩
def rpu14VectorSmulNilRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 12 [.var 0,.leaf] .leaf,[]⟩
def rpu14VectorSmulConsRule : Rpu14Schema :=
  ⟨5,rpu14ClaimPattern 12 [.var 0,rpu14VectorConsPattern (.var 1) (.var 2)]
    (rpu14VectorConsPattern (.var 3) (.var 4)),
    [rpu14ClaimPattern 1 [.var 0,.var 1] (.var 3),rpu14ClaimPattern 12 [.var 0,.var 2] (.var 4)]⟩
def rpu14VectorRules : List Rpu14Schema :=
  [rpu14VectorLeftRule 10,rpu14VectorRightRule 10,rpu14VectorConsRule 10 0,
   rpu14VectorLeftRule 11,rpu14VectorRightRule 11,rpu14VectorConsRule 11 3,
   rpu14VectorSmulNilRule,rpu14VectorSmulConsRule]

theorem rpu14Vector_binary_rule_sound (S : Tree → Prop) (op arith : Nat)
    (F A : Tree → Tree → Tree)
    (hF : ∀ a b r, S (rpu14Claim op [a,b] r) ↔ F a b=r)
    (hA : ∀ a b r, S (rpu14Claim arith [a,b] r) ↔ A a b=r)
    (hl : ∀ b, F leaf b=b) (hr : ∀ a, F a leaf=a)
    (hc : ∀ x xs y ys, F (rpu14VectorCons x xs) (rpu14VectorCons y ys)=
      rpu14VectorCons (A x y) (F xs ys)) :
    (rpu14VectorLeftRule op).Sound S ∧ (rpu14VectorRightRule op).Sound S ∧
      (rpu14VectorConsRule op arith).Sound S := by
  refine ⟨?_,?_,?_⟩
  · intro ρ hp
    simp only [rpu14VectorLeftRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    exact (hF _ _ _).mpr (hl _)
  · intro ρ hp
    simp only [rpu14VectorRightRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value]
    exact (hF _ _ _).mpr (hr _)
  · intro ρ hp
    have ha := hp (rpu14ClaimPattern arith [.var 0,.var 2] (.var 4)) (by simp [rpu14VectorConsRule])
    have hv := hp (rpu14ClaimPattern op [.var 1,.var 3] (.var 5)) (by simp [rpu14VectorConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at ha hv
    have hae := (hA _ _ _).mp ha
    have hve := (hF _ _ _).mp hv
    simp only [rpu14VectorConsRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,
      rpu14VectorConsPattern,Rpu14Pattern.value]
    apply (hF _ _ _).mpr
    change F (rpu14VectorCons (ρ 0) (ρ 1)) (rpu14VectorCons (ρ 2) (ρ 3))=
      rpu14VectorCons (ρ 4) (ρ 5)
    rw [hc,hae,hve]

theorem rpu14Vector_rules_sound (S : Tree → Prop)
    (hadd : ∀ a b r, S (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r)
    (hmul : ∀ a b r, S (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r)
    (hmax : ∀ a b r, S (rpu14Claim 3 [a,b] r) ↔ rpu14ArithMax a b=r)
    (hva : ∀ a b r, S (rpu14Claim 10 [a,b] r) ↔ rpu14VectorAdd a b=r)
    (hvm : ∀ a b r, S (rpu14Claim 11 [a,b] r) ↔ rpu14VectorMax a b=r)
    (hvs : ∀ k a r, S (rpu14Claim 12 [k,a] r) ↔ rpu14VectorSmul k a=r) :
    ∀ rule, rule∈rpu14VectorRules → rule.Sound S := by
  have ha := rpu14Vector_binary_rule_sound S 10 0 _ _ hva hadd (fun _ => rfl) rpu14VectorAdd_nil_right
    (fun _ _ _ _ => rfl)
  have hm := rpu14Vector_binary_rule_sound S 11 3 _ _ hvm hmax (fun _ => rfl) rpu14VectorMax_nil_right
    (fun _ _ _ _ => rfl)
  intro rule hr
  simp only [rpu14VectorRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha.1
  · exact ha.2.1
  · exact ha.2.2
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2
  · intro ρ hp
    change S (rpu14Claim 12 [ρ 0,leaf] leaf)
    exact (hvs _ _ _).mpr rfl
  · intro ρ hp
    have hh := hp (rpu14ClaimPattern 1 [.var 0,.var 1] (.var 3)) (by simp [rpu14VectorSmulConsRule])
    have ht := hp (rpu14ClaimPattern 12 [.var 0,.var 2] (.var 4)) (by simp [rpu14VectorSmulConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh ht
    have he := (hmul _ _ _).mp hh
    have hte := (hvs _ _ _).mp ht
    change S (rpu14Claim 12 [ρ 0,rpu14VectorCons (ρ 1) (ρ 2)] (rpu14VectorCons (ρ 3) (ρ 4)))
    apply (hvs _ _ _).mpr
    change rpu14VectorCons (rpu14ArithMul (ρ 0) (ρ 1)) (rpu14VectorSmul (ρ 0) (ρ 2))=_
    rw [he,hte]

end Tree
end TreeCalculus
