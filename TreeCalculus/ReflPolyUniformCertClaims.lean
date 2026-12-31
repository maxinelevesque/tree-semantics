/-
# Exact literal graph claims for the finite certificate rules

**`rpu14ClaimDecode_code`** decodes every operation, full argument list and
result without dropping fields. **`rpu14ClaimMeaning_code`** connects a
literal graph claim to the named source-only computation it asserts. That
computation is used solely in the soundness proof; the executable checker
validates finite constructor-rule instances instead.

Not proved here. Each concrete operation still needs its finite sound rules
and canonical derivation before it belongs to the resource validator.
-/
import TreeCalculus.ReflPolyUniformCertSchemaSound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def rpu14FrameDecode : Tree → Option (List Tree)
  | leaf => some []
  | fork (fork leaf a) rest => (rpu14FrameDecode rest).map (a::·)
  | _ => none

theorem rpu14FrameDecode_list (xs : List Tree) : rpu14FrameDecode (rpu14FrameList xs)=some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rpu14FrameList,rpu14FrameDecode,ih,Option.map_some]

def rpu14Claim (operation : Nat) (arguments : List Tree) (result : Tree) : Tree :=
  fork (num operation) (fork (rpu14FrameList arguments) result)

def rpu14ClaimDecode : Tree → Option (Nat × List Tree × Tree)
  | fork op (fork args result) => do
      return (←rpu14NumDecode op,←rpu14FrameDecode args,result)
  | _ => none

theorem rpu14ClaimDecode_code (op : Nat) (args : List Tree) (r : Tree) :
    rpu14ClaimDecode (rpu14Claim op args r)=some (op,args,r) := by
  simp [rpu14Claim,rpu14ClaimDecode,rpu14FrameDecode_list]

def rpu14ClaimMeaning (operations : Nat → List Tree → Option Tree) (t : Tree) : Prop :=
  ∃ op args r, rpu14ClaimDecode t=some (op,args,r) ∧ operations op args=some r

theorem rpu14ClaimMeaning_code (operations : Nat → List Tree → Option Tree)
    (op : Nat) (args : List Tree) (r : Tree) :
    rpu14ClaimMeaning operations (rpu14Claim op args r) ↔ operations op args=some r := by
  simp only [rpu14ClaimMeaning,rpu14ClaimDecode_code,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨op',args',r',⟨ho,ha,hr⟩,hv⟩
    subst op';subst args';subst r';exact hv
  · intro h;exact ⟨op,args,r,⟨rfl,rfl,rfl⟩,h⟩

def rpu14PatternNum : Nat → Rpu14Pattern
  | 0 => .leaf
  | n+1 => .stem (rpu14PatternNum n)

def rpu14PatternFrame : List Rpu14Pattern → Rpu14Pattern
  | [] => .leaf
  | a::as => .fork (.fork .leaf a) (rpu14PatternFrame as)

def rpu14ClaimPattern (op : Nat) (args : List Rpu14Pattern) (result : Rpu14Pattern) : Rpu14Pattern :=
  .fork (rpu14PatternNum op) (.fork (rpu14PatternFrame args) result)

theorem rpu14PatternNum_value (op : Nat) (ρ : Nat → Tree) : (rpu14PatternNum op).value ρ=num op := by
  induction op with
  | zero => rfl
  | succ op ih => exact congrArg Tree.stem ih

theorem rpu14PatternFrame_value (args : List Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14PatternFrame args).value ρ=rpu14FrameList (args.map (Rpu14Pattern.value ρ)) := by
  induction args with
  | nil => rfl
  | cons a args ih => simp only [rpu14PatternFrame,Rpu14Pattern.value,List.map_cons,rpu14FrameList,ih]

theorem rpu14ClaimPattern_value (op : Nat) (args : List Rpu14Pattern) (r : Rpu14Pattern) (ρ : Nat → Tree) :
    (rpu14ClaimPattern op args r).value ρ=rpu14Claim op (args.map (Rpu14Pattern.value ρ)) (r.value ρ) := by
  simp only [rpu14ClaimPattern,Rpu14Pattern.value,rpu14PatternNum_value,rpu14PatternFrame_value,rpu14Claim]

end Tree
end TreeCalculus
