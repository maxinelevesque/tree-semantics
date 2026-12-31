/-
# Finite inspections used by original source analysis

**`rpu14VectorZero_code`**, **`rpu14VectorUnit_code`** and
**`rpu14VectorSum_code`** connect structural certificate computations to
the original zero test, unit vector and peak coefficient sum.
**`rpu14VectorInspect_rules_sound`** checks all eleven graph clauses.
Successful tails authenticate the exact zero-head or empty-vector case.

Not proved here. Complete An/DefSig/Check and peak/compilation certificates,
and the all-source resource-root generator, remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertVector

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14VectorZero : Tree → Tree
  | leaf => stem leaf
  | fork (fork leaf leaf) xs => rpu14VectorZero xs
  | _ => leaf

def rpu14VectorTailValue : Tree → Option Tree
  | leaf => some leaf
  | fork (fork leaf leaf) xs => some xs
  | _ => none

def Rpu14VectorTail (a r : Tree) : Prop := rpu14VectorTailValue a=some r

def rpu14VectorUnit : Tree → Tree
  | leaf => rpu14VectorCons (stem leaf) leaf
  | stem i => rpu14VectorCons leaf (rpu14VectorUnit i)
  | _ => leaf

def rpu14VectorSum : Tree → Tree
  | leaf => leaf
  | fork (fork leaf x) xs => rpu14ArithAdd x (rpu14VectorSum xs)
  | _ => leaf

def rpu14VectorSplit : Tree → Tree
  | fork (fork leaf x) xs => rpu14FrameList [x,xs]
  | _ => rpu14FrameList [leaf,leaf]

theorem rpu14VectorZero_code (cs : List Nat) :
    rpu14VectorZero (rpu14VectorCode cs)=rptB (rptZero cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | zero =>
      change rpu14VectorZero (rpu14VectorCode cs)=rptB (rptZero cs)
      exact ih
    | succ c => rfl

theorem rpu14VectorTail_code (cs out : List Nat) :
    Rpu14VectorTail (rpu14VectorCode cs) (rpu14VectorCode out) ↔ rptTl cs=some out := by
  cases cs with
  | nil =>
    constructor
    · intro h
      have hnil : rpu14VectorCode out=leaf := (Option.some.inj h).symm
      have he := rpu14VectorDecode_code out
      rw [hnil] at he
      have hout : out=[] := Option.some.inj he.symm
      subst out
      rfl
    · intro h
      simp only [rptTl,Option.some.injEq] at h
      subst out
      rfl
  | cons c cs =>
    cases c with
    | zero =>
      constructor
      · intro h
        have hcodes : rpu14VectorCode cs=rpu14VectorCode out := Option.some.inj h
        have he := congrArg rpu14VectorDecode hcodes
        simp only [rpu14VectorDecode_code,Option.some.injEq] at he
        subst out
        rfl
      · intro h
        simp only [rptTl,Option.some.injEq] at h
        subst out
        rfl
    | succ c =>
      constructor
      · intro h;cases h
      · intro h;cases h

theorem rpu14VectorUnit_code (i : Nat) : rpu14VectorUnit (num i)=rpu14VectorCode (rptUnit i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (rpu14VectorCons leaf) ih

theorem rpu14VectorSum_code (cs : List Nat) :
    rpu14VectorSum (rpu14VectorCode cs)=num (rpu14PeakSum cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change rpu14ArithAdd (num c) (rpu14VectorSum (rpu14VectorCode cs))=num (c+rpu14PeakSum cs)
    rw [ih,rpu14ArithAdd_num]

theorem rpu14VectorSplit_code (cs : List Nat) : rpu14VectorSplit (rpu14VectorCode cs)=
    rpu14FrameList [num (rptSplit cs).1,rpu14VectorCode (rptSplit cs).2] := by cases cs <;> rfl

def rpu14VectorZeroNilRule : Rpu14Schema := ⟨0,rpu14ClaimPattern 20 [.leaf] (.stem .leaf),[]⟩
def rpu14VectorZeroConsRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 20 [rpu14VectorConsPattern .leaf (.var 0)] (.var 1),
    [rpu14ClaimPattern 20 [.var 0] (.var 1)]⟩
def rpu14VectorZeroPosRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 20 [rpu14VectorConsPattern (.stem (.var 0)) (.var 1)] .leaf,[]⟩
def rpu14VectorTailNilRule : Rpu14Schema := ⟨0,rpu14ClaimPattern 21 [.leaf] .leaf,[]⟩
def rpu14VectorTailConsRule : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 21 [rpu14VectorConsPattern .leaf (.var 0)] (.var 0),[]⟩
def rpu14VectorUnitZeroRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 22 [.leaf] (rpu14VectorConsPattern (.stem .leaf) .leaf),[]⟩
def rpu14VectorUnitSuccRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 22 [.stem (.var 0)] (rpu14VectorConsPattern .leaf (.var 1)),
    [rpu14ClaimPattern 22 [.var 0] (.var 1)]⟩
def rpu14VectorSumNilRule : Rpu14Schema := ⟨0,rpu14ClaimPattern 23 [.leaf] .leaf,[]⟩
def rpu14VectorSumConsRule : Rpu14Schema :=
  ⟨4,rpu14ClaimPattern 23 [rpu14VectorConsPattern (.var 0) (.var 1)] (.var 3),
    [rpu14ClaimPattern 23 [.var 1] (.var 2),rpu14ClaimPattern 0 [.var 0,.var 2] (.var 3)]⟩
def rpu14VectorSplitNilRule : Rpu14Schema :=
  ⟨0,rpu14ClaimPattern 24 [.leaf] (rpu14PatternFrame [.leaf,.leaf]),[]⟩
def rpu14VectorSplitConsRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 24 [rpu14VectorConsPattern (.var 0) (.var 1)]
    (rpu14PatternFrame [.var 0,.var 1]),[]⟩

def rpu14VectorInspectRules : List Rpu14Schema :=
  [rpu14VectorZeroNilRule,rpu14VectorZeroConsRule,rpu14VectorZeroPosRule,
   rpu14VectorTailNilRule,rpu14VectorTailConsRule,rpu14VectorUnitZeroRule,rpu14VectorUnitSuccRule,
   rpu14VectorSumNilRule,rpu14VectorSumConsRule,rpu14VectorSplitNilRule,rpu14VectorSplitConsRule]

theorem rpu14VectorInspect_rules_sound (S : Tree → Prop)
    (hadd : ∀ a b r, S (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r)
    (hz : ∀ a r, S (rpu14Claim 20 [a] r) ↔ rpu14VectorZero a=r)
    (ht : ∀ a r, S (rpu14Claim 21 [a] r) ↔ Rpu14VectorTail a r)
    (hu : ∀ a r, S (rpu14Claim 22 [a] r) ↔ rpu14VectorUnit a=r)
    (hs : ∀ a r, S (rpu14Claim 23 [a] r) ↔ rpu14VectorSum a=r)
    (hp : ∀ a r, S (rpu14Claim 24 [a] r) ↔ rpu14VectorSplit a=r) :
    ∀ rule, rule∈rpu14VectorInspectRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14VectorInspectRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro ρ hc;exact (hz _ _).mpr rfl
  · intro ρ hc
    have hh := hc (rpu14ClaimPattern 20 [.var 0] (.var 1)) (by simp [rpu14VectorZeroConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    apply (hz (rpu14VectorCons leaf (ρ 0)) (ρ 1)).mpr
    exact (hz (ρ 0) (ρ 1)).mp hh
  · intro ρ hc;exact (hz _ _).mpr rfl
  · intro ρ hc;exact (ht _ _).mpr rfl
  · intro ρ hc;exact (ht _ _).mpr rfl
  · intro ρ hc;exact (hu _ _).mpr rfl
  · intro ρ hc
    have hh := hc (rpu14ClaimPattern 22 [.var 0] (.var 1)) (by simp [rpu14VectorUnitSuccRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
    exact (hu _ _).mpr (congrArg (rpu14VectorCons leaf) ((hu _ _).mp hh))
  · intro ρ hc;exact (hs _ _).mpr rfl
  · intro ρ hc
    have hh := hc (rpu14ClaimPattern 23 [.var 1] (.var 2)) (by simp [rpu14VectorSumConsRule])
    have ha := hc (rpu14ClaimPattern 0 [.var 0,.var 2] (.var 3)) (by simp [rpu14VectorSumConsRule])
    simp only [rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh ha
    have he := (hs _ _).mp hh
    have hae := (hadd _ _ _).mp ha
    apply (hs _ _).mpr
    change rpu14ArithAdd (ρ 0) (rpu14VectorSum (ρ 1))=ρ 3
    rw [he,hae]
  · intro ρ hc;exact (hp _ _).mpr rfl
  · intro ρ hc;exact (hp _ _).mpr rfl

end Tree
end TreeCalculus
