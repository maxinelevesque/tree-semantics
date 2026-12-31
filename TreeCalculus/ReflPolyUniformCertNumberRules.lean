/-
# Fixed finite arithmetic-expression certificates for source resource formulas

**`rpu14Number_rules_sound`** authenticates a finite syntax of constants,
indexed numeric fields, addition, multiplication and maximum. Every variable
uses the actual framed-list lookup graph; every arithmetic operation uses
its separately checked certificate. The same five rules apply to all degree
and allowance data.

Not proved here. The final root must bind these formulas to the actual
source signatures, peak signatures and compiler-size metadata.
-/
import TreeCalculus.ReflPolyUniformCertStatsSound
import TreeCalculus.ReflPolyUniformCertAnalysisCall

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

inductive Rpu14Number where
  | c : Nat → Rpu14Number
  | v : Nat → Rpu14Number
  | add : Rpu14Number → Rpu14Number → Rpu14Number
  | mul : Rpu14Number → Rpu14Number → Rpu14Number
  | max : Rpu14Number → Rpu14Number → Rpu14Number

def Rpu14Number.ev (ns : List Nat) : Rpu14Number → Nat
  | .c n => n
  | .v i => (ns[i]?).getD 0
  | .add a b => a.ev ns+b.ev ns
  | .mul a b => a.ev ns*b.ev ns
  | .max a b => Nat.max (a.ev ns) (b.ev ns)

def Rpu14Number.code : Rpu14Number → Tree
  | .c n => fork leaf (num n)
  | .v i => fork (num 1) (num i)
  | .add a b => fork (num 2) (fork a.code b.code)
  | .mul a b => fork (num 3) (fork a.code b.code)
  | .max a b => fork (num 4) (fork a.code b.code)

def Rpu14Number.decode : Tree → Option Rpu14Number
  | fork leaf n => (rpu14NumDecode n).map .c
  | fork (stem leaf) i => (rpu14NumDecode i).map .v
  | fork (stem (stem leaf)) (fork a b) => do return .add (←decode a) (←decode b)
  | fork (stem (stem (stem leaf))) (fork a b) => do return .mul (←decode a) (←decode b)
  | fork (stem (stem (stem (stem leaf)))) (fork a b) => do return .max (←decode a) (←decode b)
  | _ => none
termination_by t => t.size
decreasing_by all_goals simp_all only [size] <;> omega

theorem rpu14NumberDecode_code (e : Rpu14Number) : Rpu14Number.decode e.code=some e := by
  induction e <;> simp_all [Rpu14Number.code,Rpu14Number.decode,num]

def rpu14NumberGraph (env code out : Tree) : Prop :=
  ∃ e : Rpu14Number, code=e.code ∧ ∀ ns : List Nat, env=rpu14VectorCode ns → out=num (e.ev ns)

theorem rpu14NumberGraph_code (ns : List Nat) (e : Rpu14Number) (out : Tree) :
    rpu14NumberGraph (rpu14VectorCode ns) e.code out ↔ out=num (e.ev ns) := by
  constructor
  · rintro ⟨e',he,hout⟩
    have hh := rpu14Codec_injective _ _ rpu14NumberDecode_code he
    subst e'
    exact hout ns rfl
  · intro h
    refine ⟨e,rfl,?_⟩
    intro ns' hns
    have hh := rpu14Codec_injective _ _ rpu14VectorDecode_code hns
    subst ns'
    exact h

def rpu14NumberConstRule : Rpu14Schema :=
  ⟨2,rpu14ClaimPattern 84 [.var 0,.fork .leaf (.var 1)] (.var 1),[rpu14WellPattern 40 (.var 1)]⟩
def rpu14NumberVarRule : Rpu14Schema :=
  ⟨3,rpu14ClaimPattern 84 [.var 0,.fork (rpu14PatternNum 1) (.var 1)] (.var 2),
    [rpu14WellPattern 40 (.var 1),rpu14ClaimPattern 18 [.var 0,.var 1] (.var 2)]⟩
def rpu14NumberBinRule (tag op : Nat) : Rpu14Schema :=
  ⟨6,rpu14ClaimPattern 84 [.var 0,.fork (rpu14PatternNum tag) (.fork (.var 1) (.var 2))] (.var 5),
    [rpu14ClaimPattern 84 [.var 0,.var 1] (.var 3),rpu14ClaimPattern 84 [.var 0,.var 2] (.var 4),
     rpu14ClaimPattern op [.var 3,.var 4] (.var 5)]⟩
def rpu14NumberRules : List Rpu14Schema :=
  [rpu14NumberConstRule,rpu14NumberVarRule,rpu14NumberBinRule 2 0,rpu14NumberBinRule 3 1,rpu14NumberBinRule 4 3]

theorem rpu14NumberBin_sound (S : Tree → Prop) (tag op : Nat) (f : Nat → Nat → Nat)
    (cons : Rpu14Number → Rpu14Number → Rpu14Number)
    (hcode : ∀ a b, (cons a b).code=fork (num tag) (fork a.code b.code))
    (hev : ∀ a b ns, (cons a b).ev ns=f (a.ev ns) (b.ev ns))
    (hnumop : ∀ a b r, S (rpu14Claim op [num a,num b] r) → r=num (f a b))
    (hgraph : ∀ env e out, S (rpu14Claim 84 [env,e] out) ↔ rpu14NumberGraph env e out) :
    (rpu14NumberBinRule tag op).Sound S := by
  intro ρ hp
  have ha := rpu14Claim_premise hp 84 [.var 0,.var 1] (.var 3) (by simp [rpu14NumberBinRule])
  have hb := rpu14Claim_premise hp 84 [.var 0,.var 2] (.var 4) (by simp [rpu14NumberBinRule])
  have hf := rpu14Claim_premise hp op [.var 3,.var 4] (.var 5) (by simp [rpu14NumberBinRule])
  simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at ha hb hf
  obtain ⟨a,hac,hav⟩ := (hgraph _ _ _).mp ha
  obtain ⟨b,hbc,hbv⟩ := (hgraph _ _ _).mp hb
  simp only [rpu14NumberBinRule,rpu14ClaimPattern_value,List.map_cons,List.map_nil,Rpu14Pattern.value,rpu14PatternNum_value]
  apply (hgraph _ _ _).mpr
  refine ⟨cons a b,?_,?_⟩
  · rw [hcode,hac,hbc]
  · intro ns hns
    have ha' := hav ns hns
    have hb' := hbv ns hns
    rw [ha',hb'] at hf
    rw [hev]
    exact hnumop _ _ _ hf

theorem rpu14Number_rules_sound (S : Tree → Prop)
    (hnum : ∀ t, S (rpu14Claim 40 [t] (stem leaf)) ↔ ∃ n, t=num n)
    (hlookup : ∀ ts i r, S (rpu14Claim 18 [ts,i] r) ↔ Rpu14Lookup ts i r)
    (hadd : ∀ a b r, S (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r)
    (hmul : ∀ a b r, S (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r)
    (hmax : ∀ a b r, S (rpu14Claim 3 [a,b] r) ↔ rpu14ArithMax a b=r)
    (hgraph : ∀ env e out, S (rpu14Claim 84 [env,e] out) ↔ rpu14NumberGraph env e out) :
    ∀ rule, rule∈rpu14NumberRules → rule.Sound S := by
  intro rule hr
  simp only [rpu14NumberRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · intro ρ hp
    obtain ⟨n,hn⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 1) (by simp [rpu14NumberConstRule]))
    simp only [Rpu14Pattern.value] at hn
    change S (rpu14Claim 84 [ρ 0,fork leaf (ρ 1)] (ρ 1))
    apply (hgraph _ _ _).mpr
    refine ⟨.c n,?_,?_⟩
    · rw [hn];rfl
    · intro ns hns;exact hn
  · intro ρ hp
    obtain ⟨i,hi⟩ := (hnum _).mp (rpu14Well_premise hp 40 (.var 1) (by simp [rpu14NumberVarRule]))
    have hl := rpu14Claim_premise hp 18 [.var 0,.var 1] (.var 2) (by simp [rpu14NumberVarRule])
    simp only [Rpu14Pattern.value] at hi
    simp only [List.map_cons,List.map_nil,Rpu14Pattern.value] at hl
    have hle := (hlookup _ _ _).mp hl
    change S (rpu14Claim 84 [ρ 0,fork (num 1) (ρ 1)] (ρ 2))
    apply (hgraph _ _ _).mpr
    refine ⟨.v i,?_,?_⟩
    · rw [hi];rfl
    · intro ns hns
      rw [hns,hi] at hle
      obtain ⟨n,hn,ho⟩ := rpu14Lookup_encoded num ns i (ρ 2) hle
      simpa only [Rpu14Number.ev,hn,Option.getD_some] using ho
  · apply rpu14NumberBin_sound S 2 0 Nat.add Rpu14Number.add (by intros;rfl) (by intros;rfl) _ hgraph
    intro a b r h
    have he := (hadd _ _ _).mp h
    rw [rpu14ArithAdd_num] at he
    exact he.symm
  · apply rpu14NumberBin_sound S 3 1 Nat.mul Rpu14Number.mul (by intros;rfl) (by intros;rfl) _ hgraph
    intro a b r h
    have he := (hmul _ _ _).mp h
    rw [rpu14ArithMul_num] at he
    exact he.symm
  · apply rpu14NumberBin_sound S 4 3 Nat.max Rpu14Number.max (by intros;rfl) (by intros;rfl) _ hgraph
    intro a b r h
    have he := (hmax _ _ _).mp h
    rw [rpu14ArithMax_num] at he
    exact he.symm

end Tree
end TreeCalculus
