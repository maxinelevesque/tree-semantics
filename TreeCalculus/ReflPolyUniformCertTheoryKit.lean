/-
# Literal positions of every all-source certificate rule

**`rpu14AllKit`** supplies the actual fixed table positions required by all
canonical syntax/checker/peak/compiler/numeric/root generators.
**`rpu14Flatten_slot`** proves the generic position equation for a rule in
one literal group, including its complete earlier prefix.

Not proved here. The complete descriptor acceptance theorem and fresh
padded-code diagonal are separate exports.
-/
import TreeCalculus.ReflPolyUniformCertTheory
import TreeCalculus.ReflPolyUniformCertResourceGenerate

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

theorem rpu14Flatten_slot : ∀ (groups : List (List Rpu14Schema)) (j : Nat)
    (segment : List Rpu14Schema), groups[j]?=some segment → ∀ i schema,
    segment[i]?=some schema → groups.flatten[(groups.take j).flatten.length+i]?=some schema
  | [],j,segment,hg,i,schema,hs => by cases j <;> simp at hg
  | g::gs,0,segment,hg,i,schema,hs => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at hg
    subst segment
    have hi := (List.getElem?_eq_some_iff.mp hs).1
    simp only [List.take_zero,List.flatten_nil,List.length_nil,Nat.zero_add,List.flatten_cons]
    rw [List.getElem?_append_left hi]
    exact hs
  | g::gs,j+1,segment,hg,i,schema,hs => by
    simp only [List.getElem?_cons_succ] at hg
    have ih := rpu14Flatten_slot gs j segment hg i schema hs
    simp only [List.take_succ_cons,List.flatten_cons,List.length_append,Nat.add_assoc]
    rw [List.getElem?_append_right (Nat.le_add_right g.length _)]
    simpa only [Nat.add_sub_cancel_left] using ih

def rpu14AllBase (j : Nat) : Nat := (rpu14AllGroups.take j).flatten.length

theorem rpu14All_slot (j : Nat) (segment : List Rpu14Schema)
    (hg : rpu14AllGroups[j]?=some segment) (i : Nat) (schema : Rpu14Schema)
    (hs : segment[i]?=some schema) : rpu14AllRules[rpu14AllBase j+i]?=some schema :=
  rpu14Flatten_slot rpu14AllGroups j segment hg i schema hs

def rpu14AllKit : Rpu14ResourceKit rpu14AllRules where
  orderBase := rpu14AllBase 2
  vectorBase := rpu14AllBase 3
  inspectBase := rpu14AllBase 4
  polyBase := rpu14AllBase 6
  lookupBase := rpu14AllBase 5
  analysisBase := rpu14AllBase 9
  add0 := rfl
  add1 := rfl
  mul0 := rfl
  mul1 := rfl
  order := rpu14All_slot 2 _ rfl
  vector := rpu14All_slot 3 _ rfl
  inspect := rpu14All_slot 4 _ rfl
  poly := rpu14All_slot 6 _ rfl
  lookup0 := rpu14All_slot 5 _ rfl 0 _ rfl
  lookup1 := rpu14All_slot 5 _ rfl 1 _ rfl
  analysis := rpu14All_slot 9 _ rfl
  definitionBase := rpu14AllBase 10
  appendBase := rpu14AllBase 7
  checkBase := rpu14AllBase 11
  definition := rpu14All_slot 10 _ rfl
  append0 := rpu14All_slot 7 _ rfl 0 _ rfl
  append1 := rpu14All_slot 7 _ rfl 1 _ rfl
  check := rpu14All_slot 11 _ rfl
  peakAnalysisBase := rpu14AllBase 12
  peakAnalysis := rpu14All_slot 12 _ rfl
  peakDefinitionBase := rpu14AllBase 13
  peakTableBase := rpu14AllBase 14
  peakDefinition := rpu14All_slot 13 _ rfl
  peakTable := rpu14All_slot 14 _ rfl
  compileBase := rpu14AllBase 15
  bodyCodeBase := rpu14AllBase 16
  programBase := rpu14AllBase 17
  compile := rpu14All_slot 15 _ rfl
  bodyCode := rpu14All_slot 16 _ rfl
  program := rpu14All_slot 17 _ rfl
  syntaxBase := rpu14AllBase 8
  statsBase := rpu14AllBase 18
  syntaxSlots := rpu14All_slot 8 _ rfl
  pow0 := rfl
  pow1 := rfl
  stats := rpu14All_slot 18 _ rfl
  numberBase := rpu14AllBase 19
  number := rpu14All_slot 19 _ rfl
  rootTag := rpu14AllBase 20
  root := rpu14All_slot 20 _ rfl 0 _ rfl

end Tree
end TreeCalculus
