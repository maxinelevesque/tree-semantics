/-
# Concrete rule-slot contracts for canonical source-analysis generation

**`Rpu14AnalysisKit`** records the literal positions of all arithmetic,
lookup, vector, polynomial and analysis rules in one finite runtime theory.
It contains no evaluator or per-input behavior. Canonical generators use
these lookup equalities only to prove the actual emitted trees accepted.

Not proved here. The complete combined source/peak/compiler/resource theory
and its canonical descriptor generator remain separate obligations.
-/
import TreeCalculus.ReflPolyUniformCertVectorInspectGenerate
import TreeCalculus.ReflPolyUniformCertPolyOpsGenerate

namespace TreeCalculus
namespace Tree

structure Rpu14AnalysisKit (rules : List Rpu14Schema) where
  orderBase : Nat
  vectorBase : Nat
  inspectBase : Nat
  polyBase : Nat
  lookupBase : Nat
  analysisBase : Nat
  add0 : rules[0]?=some rpu14AddZeroRule
  add1 : rules[1]?=some rpu14AddSuccRule
  mul0 : rules[2]?=some rpu14MulZeroRule
  mul1 : rules[3]?=some rpu14MulSuccRule
  order : rpu14OrderSlots rules orderBase
  vector : rpu14VectorSlots rules vectorBase
  inspect : rpu14VectorInspectSlots rules inspectBase
  poly : rpu14PolyOpsSlots rules polyBase
  lookup0 : rules[lookupBase]?=some rpu14LookupZeroRule
  lookup1 : rules[lookupBase+1]?=some rpu14LookupSuccRule
  analysis : ∀ i schema, rpu14AnalysisRules[i]?=some schema → rules[analysisBase+i]?=some schema

end Tree
end TreeCalculus
