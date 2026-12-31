/-
# One finite all-source certificate theory for the actual uniform interpreter

**`rpu14All_rules_sound`** proves every schema of the fixed finite theory
sound for its exact original syntax/checker/peak/compiler/numeric relation.
**`rpu14AllMeaning_root`** identifies its final root with the full source
resource witness. The finite rule table does not depend on the interpreted
program, degree, allowance or normal runtime input.

Not proved here. Concrete canonical root acceptance in U_d and the fresh
accepted diagonal and strict function-class inclusion are separate exports.
-/
import TreeCalculus.ReflPolyUniformCertResourceSound
import TreeCalculus.ReflPolyUniformCertAnalysisSound
import TreeCalculus.ReflPolyUniformCertPeakSound
import TreeCalculus.ReflPolyUniformCertBodySound

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def rpu14AllRelation : Nat → List Tree → Tree → Prop
  | 0,[a,b],r => rpu14ArithAdd a b=r
  | 1,[a,b],r => rpu14ArithMul a b=r
  | 2,[a,b],r => rpu14ArithPow a b=r
  | 3,[a,b],r => rpu14ArithMax a b=r
  | 4,[a,b],r => r=stem leaf ∧ rpu14ArithLe a b=stem leaf
  | 10,[a,b],r => rpu14VectorAdd a b=r
  | 11,[a,b],r => rpu14VectorMax a b=r
  | 12,[a,b],r => rpu14VectorSmul a b=r
  | 18,[a,b],r => Rpu14Lookup a b r
  | 20,[a],r => rpu14VectorZero a=r
  | 21,[a],r => Rpu14VectorTail a r
  | 22,[a],r => rpu14VectorUnit a=r
  | 23,[a],r => rpu14VectorSum a=r
  | 24,[a],r => rpu14VectorSplit a=r
  | 25,[a],r => rpu14PolyNb a=r
  | 26,[a,b],r => rpu14PolyMulC a b=r
  | 27,[a,b],r => rpu14ListAppend a b=r
  | 35,[a,b,c,d,e],r => r=stem leaf ∧ rpu14RootResource a b c d e
  | 40,[a],r => r=stem leaf ∧ ∃ n, a=num n
  | 41,[a],r => r=stem leaf ∧ ∃ m, a=rpu14ModeCode m
  | 42,[a],r => r=stem leaf ∧ ∃ e, a=rpu14FoCode e
  | 43,[a],r => r=stem leaf ∧ ∃ d, a=rpu14DefCode d
  | 44,[a],r => r=stem leaf ∧ ∃ ds, a=rpu14DefsCode ds
  | 50,[a,b,c],r => rpu14AnGraph a b c r
  | 51,[a,b],r => rpu14DefGraph a b r
  | 52,[a,b],r => rpu14CheckAuxGraph a b r
  | 53,[a],r => rpu14CheckGraph a r
  | 60,[a,b,c,e],r => rpu14PeakAnGraph a b c e r
  | 61,[a,b,c],r => rpu14PeakDefGraph a b c r
  | 62,[a,b,c],r => rpu14PeakCheckAuxGraph a b c r
  | 63,[a],r => rpu14PeakCheckGraph a r
  | 70,[a],r => rpu14NthGraph a r
  | 71,[a],r => rpu14CompGraph a r
  | 72,[a],r => rpu14BodyClosureGraph a r
  | 73,[a],r => rpu14SelectorGraph a r
  | 74,[a,b],r => rpu14BodyCodeGraph a b r
  | 75,[a,b],r => rpu14ProgramAuxGraph a b r
  | 76,[a],r => rpu14ProgramGraph a r
  | 77,[a],r => rpu14SelfGraph a r
  | 78,[a,b],r => rpu14EntryGraph a b r
  | 79,[a],r => rpu14OmegaGraph a r
  | 80,[a],r => r=num a.size
  | 81,[a],r => rpu14PolyStatsGraph a r
  | 82,[a],r => rpu14FoStatsGraph a r
  | 83,[a],r => rpu14ProgramStatsGraph a r
  | 84,[a,b],r => rpu14NumberGraph a b r
  | _,_,_ => False

def rpu14AllMeaning : Tree → Prop := rpu14ClaimRelation rpu14AllRelation

theorem rpu14AllMeaning_root (ds f d C F : Tree) :
    rpu14AllMeaning (rpu14Claim 35 [ds,f,d,C,F] (stem leaf)) ↔ rpu14RootResource ds f d C F := by
  simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]

def rpu14AllGroups : List (List Rpu14Schema) :=
  [rpu14ArithmeticRules,rpu14PowRules,rpu14OrderRules,rpu14VectorRules,rpu14VectorInspectRules,rpu14LookupRules,rpu14PolyOpsRules,rpu14AppendRules,rpu14SyntaxRules,rpu14AnalysisRules,rpu14DefinitionRules,rpu14CheckRules,rpu14PeakAnalysisRules,rpu14PeakDefinitionRules,rpu14PeakTableRules,rpu14CompileRules,rpu14BodyCodeRules,rpu14ProgramRules,rpu14StatsRules,rpu14NumberRules,[rpu14ResourceRootRule]]

def rpu14AllRules : List Rpu14Schema := rpu14AllGroups.flatten

theorem rpu14All_rules_sound : ∀ rule, rule∈rpu14AllRules → rule.Sound rpu14AllMeaning := by
  intro rule hr
  obtain ⟨group,hgroup,hr⟩ := List.mem_flatten.mp hr
  simp only [rpu14AllGroups,List.mem_cons,List.not_mem_nil,or_false] at hgroup
  rcases hgroup with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply rpu14Arithmetic_relation_sound rpu14AllMeaning _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Pow_rules_sound rpu14AllMeaning _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Order_rules_sound rpu14AllMeaning _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]
  · apply rpu14Vector_rules_sound rpu14AllMeaning _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14VectorInspect_rules_sound rpu14AllMeaning _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Lookup_rules_sound rpu14AllMeaning _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14PolyOps_rules_sound rpu14AllMeaning _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Append_rules_sound rpu14AllMeaning _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Syntax_rules_sound rpu14AllMeaning _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]
  · apply rpu14Analysis_rules_sound rpu14AllMeaning _ _ _ _ _ _ _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Definition_rules_sound rpu14AllMeaning _ _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]
  · apply rpu14Check_rules_sound rpu14AllMeaning _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14PeakAnalysis_rules_sound rpu14AllMeaning _ _ _ _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14PeakDefinition_rules_sound rpu14AllMeaning _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14PeakTable_rules_sound rpu14AllMeaning _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Compile_rules_sound rpu14AllMeaning _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14BodyCode_rules_sound rpu14AllMeaning _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Program_rules_sound rpu14AllMeaning _ _ _ _ _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation]
  · apply rpu14Stats_rules_sound rpu14AllMeaning _ _ _ _ _ _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]
  · apply rpu14Number_rules_sound rpu14AllMeaning _ _ _ _ _ _ rule hr
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]
  · simp only [List.mem_singleton] at hr
    subst rule
    apply rpu14ResourceRoot_sound rpu14AllMeaning
    all_goals intros; simp only [rpu14AllMeaning,rpu14ClaimRelation_code,rpu14AllRelation,true_and]

end Tree
end TreeCalculus
