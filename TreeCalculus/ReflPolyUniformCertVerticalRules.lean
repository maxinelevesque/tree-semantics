/-
# A finite resource-admission slice for two copying source codes

**`rpu14Vertical_rules_sound`** proves the exact eight-rule checker theory:
addition, multiplication, exponentiation and two fully literal source-resource
facts. Each source fact requires the real power certificate for the charged
allowance, and names its exact original table, entry, degree and compiled tree.
The root meaning includes the original check, complete peak check and every
numerical `SourceResource` obligation.

Not proved here. This deliberately restricted admission slice contains two
source tables. The full all-source rule set, fixed U assembly, uniform degree
bound and hierarchy remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertArithmeticRelation
import TreeCalculus.ReflPolyUniformCertCompilerPattern
import TreeCalculus.ReflPolyUniformCertRelation
import TreeCalculus.ReflPolyUniformCertVerticalSource

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

structure Rpu14RootWitness where
  defs : List RptDef
  entry : Nat
  degree : Nat
  allowance : Nat
  sigs : List RptSig
  peaks : List Rpu14PeakSig
  signature : RptSig
  peak : Rpu14PeakSig

def rpu14RootResource (source entry degree allowance compiled : Tree) : Prop :=
  ∃ w : Rpu14RootWitness,
    source=rpu14DefsCode w.defs ∧ entry=num w.entry ∧ degree=num w.degree ∧ allowance=num w.allowance ∧
    compiled=fxEntry (rptProg w.defs) w.entry ∧ rptCheck w.defs=some w.sigs ∧
    rpu14PeakCheck w.defs=some w.peaks ∧ w.sigs[w.entry]?=some w.signature ∧
    w.peaks[w.entry]?=some w.peak ∧
    rpu14SourceResource w.degree w.allowance (rptProg w.defs) w.signature w.peak

def rpu14VerticalRelation : Nat → List Tree → Tree → Prop
  | 0,[a,b],r => rpu14ArithAdd a b=r
  | 1,[a,b],r => rpu14ArithMul a b=r
  | 2,[a,n],r => rpu14ArithPow a n=r
  | 35,[source,entry,degree,allowance,compiled],r =>
      r=stem leaf ∧ rpu14RootResource source entry degree allowance compiled
  | _,_,_ => False

def rpu14VerticalMeaning : Tree → Prop := rpu14ClaimRelation rpu14VerticalRelation

theorem rpu14VerticalMeaning_add (a b r : Tree) :
    rpu14VerticalMeaning (rpu14Claim 0 [a,b] r) ↔ rpu14ArithAdd a b=r := by
  simp only [rpu14VerticalMeaning,rpu14ClaimRelation_code,rpu14VerticalRelation]

theorem rpu14VerticalMeaning_mul (a b r : Tree) :
    rpu14VerticalMeaning (rpu14Claim 1 [a,b] r) ↔ rpu14ArithMul a b=r := by
  simp only [rpu14VerticalMeaning,rpu14ClaimRelation_code,rpu14VerticalRelation]

theorem rpu14VerticalMeaning_pow (a n r : Tree) :
    rpu14VerticalMeaning (rpu14Claim 2 [a,n] r) ↔ rpu14ArithPow a n=r := by
  simp only [rpu14VerticalMeaning,rpu14ClaimRelation_code,rpu14VerticalRelation]

theorem rpu14VerticalMeaning_root (source entry degree allowance compiled : Tree) :
    rpu14VerticalMeaning (rpu14Claim 35 [source,entry,degree,allowance,compiled] (stem leaf)) ↔
      rpu14RootResource source entry degree allowance compiled := by
  simp [rpu14VerticalMeaning,rpu14ClaimRelation_code,rpu14VerticalRelation]

def rpu14VerticalRootRule (defs : List RptDef) (f : Nat) : Rpu14Schema :=
  ⟨1,rpu14ClaimPattern 35 [rpu14PatternLiteral (rpu14DefsCode defs),rpu14PatternNum f,
    rpu14PatternNum 1,.var 0,rpu14PatternLiteral (fxEntry (rptProg defs) f)] (.stem .leaf),
    [rpu14ClaimPattern 2 [rpu14PatternNum 2,rpu14PatternNum 20] (.var 0)]⟩

def rpu14VerticalRules : List Rpu14Schema := rpu14ArithmeticRules++rpu14PowRules++
  [rpu14VerticalRootRule rpu14VerticalCopyDefs 0,rpu14VerticalRootRule rpu14VerticalFoldDefs 2]

theorem rpu14Vertical_copy_resource :
    rpu14RootResource (rpu14DefsCode rpu14VerticalCopyDefs) (num 0) (num 1) (num (2^20))
      (fxEntry (rptProg rpu14VerticalCopyDefs) 0) := by
  rcases rpu14Vertical_resources with ⟨hcc,hcf,hpc,hpf,hsc,hsf,hpkc,hpkf,hrc,hrf⟩
  exact ⟨⟨rpu14VerticalCopyDefs,0,1,2^20,rpu14VerticalCopySigs,rpu14VerticalCopyPeaks,
    rpu14VerticalCopySig,rpu14VerticalCopyPeak⟩,
    rfl,rfl,rfl,rfl,rfl,hcc,hpc,hsc,hpkc,hrc⟩

theorem rpu14Vertical_fold_resource :
    rpu14RootResource (rpu14DefsCode rpu14VerticalFoldDefs) (num 2) (num 1) (num (2^20))
      (fxEntry (rptProg rpu14VerticalFoldDefs) 2) := by
  rcases rpu14Vertical_resources with ⟨hcc,hcf,hpc,hpf,hsc,hsf,hpkc,hpkf,hrc,hrf⟩
  exact ⟨⟨rpu14VerticalFoldDefs,2,1,2^20,rpu14VerticalFoldSigs,rpu14VerticalFoldPeaks,
    rpu14VerticalFoldSig,rpu14VerticalFoldPeak⟩,
    rfl,rfl,rfl,rfl,rfl,hcf,hpf,hsf,hpkf,hrf⟩

theorem rpu14VerticalRootRule_sound (S : Tree → Prop)
    (hpow : ∀ a n r, S (rpu14Claim 2 [a,n] r) ↔ rpu14ArithPow a n=r)
    (defs : List RptDef) (f : Nat)
    (hroot : S (rpu14Claim 35 [rpu14DefsCode defs,num f,num 1,num (2^20),
      fxEntry (rptProg defs) f] (stem leaf))) :
    (rpu14VerticalRootRule defs f).Sound S := by
  intro ρ hp
  have hh := hp (rpu14ClaimPattern 2 [rpu14PatternNum 2,rpu14PatternNum 20] (.var 0))
    (by simp [rpu14VerticalRootRule])
  simp only [rpu14ClaimPattern_value,rpu14PatternNum_value,List.map_cons,List.map_nil,Rpu14Pattern.value] at hh
  have he := (hpow _ _ _).mp hh
  rw [rpu14ArithPow_num] at he
  change S ((rpu14ClaimPattern 35 [rpu14PatternLiteral (rpu14DefsCode defs),rpu14PatternNum f,
    rpu14PatternNum 1,.var 0,rpu14PatternLiteral (fxEntry (rptProg defs) f)] (.stem .leaf)).value ρ)
  simp only [rpu14ClaimPattern_value,rpu14PatternLiteral_value,rpu14PatternNum_value,
    List.map_cons,List.map_nil,Rpu14Pattern.value]
  rw [←he]
  exact hroot

theorem rpu14Vertical_rules_sound :
    ∀ rule, rule∈rpu14VerticalRules → rule.Sound rpu14VerticalMeaning := by
  intro rule hrule
  rcases List.mem_append.mp hrule with harith|hs
  · rcases List.mem_append.mp harith with ha|hp
    · exact rpu14Arithmetic_relation_sound rpu14VerticalMeaning rpu14VerticalMeaning_add rpu14VerticalMeaning_mul rule ha
    · exact rpu14Pow_rules_sound rpu14VerticalMeaning rpu14VerticalMeaning_mul rpu14VerticalMeaning_pow rule hp
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl
    · exact rpu14VerticalRootRule_sound rpu14VerticalMeaning rpu14VerticalMeaning_pow _ _
        ((rpu14VerticalMeaning_root _ _ _ _ _).mpr rpu14Vertical_copy_resource)
    · exact rpu14VerticalRootRule_sound rpu14VerticalMeaning rpu14VerticalMeaning_pow _ _
        ((rpu14VerticalMeaning_root _ _ _ _ _).mpr rpu14Vertical_fold_resource)

end Tree
end TreeCalculus
