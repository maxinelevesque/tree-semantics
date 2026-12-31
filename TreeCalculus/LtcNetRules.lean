/-
# Nine local simulations of LTC V5 on the W1 substrate

This module collects nine concrete open-pattern simulations. Each
`Local*.run` is an actual exact-length `Ix.Steps` derivation with literal
named-net endpoints; each `Local*.normal` proves the final resource-aware
RHS is normal. Counts are I=5, K=6, C=7, W=6, B=7, B'=8, TL=7, TS=8,
TF=9. K's eraser and W's duplicator remain attached to free variable ports.
**`local_simulation`** presents the nine results through one uniform API.

The source rules are LTC V5 [disp], `disp-ic.md` §3.1, disp commit `26e2509`
(Python prototypes only). This is an independent interaction table.

Not proved here. The local free-port results are not a theorem about
substituting arbitrary pending computations. General strict evaluation
soundness needs a frame/region theorem; unrestricted `Ltc.Red` simulation
is not claimed.
-/
import TreeCalculus.LtcNetLocalI
import TreeCalculus.LtcNetLocalK
import TreeCalculus.LtcNetLocalC
import TreeCalculus.LtcNetLocalW
import TreeCalculus.LtcNetLocalB
import TreeCalculus.LtcNetLocalBp
import TreeCalculus.LtcNetLocalTl
import TreeCalculus.LtcNetLocalTs
import TreeCalculus.LtcNetLocalTf

namespace TreeCalculus.Ltc.Interaction

/-- Total interactions, including construction of pattern producers. -/
def localCost : Rule → Nat
  | .i => 5 | .k => 6 | .c => 7 | .w => 6 | .b => 7
  | .bp => 8 | .tl => 7 | .ts => 8 | .tf => 9

/-- Event-generated names used by the independent RHS compiler. -/
def localNames : Rule → List Ix.Name
  | .i => LocalI.names | .k => LocalK.names | .c => LocalC.names
  | .w => LocalW.names | .b => LocalB.names | .bp => LocalBp.names
  | .tl => LocalTl.names | .ts => LocalTs.names | .tf => LocalTf.names

/-- The exact rule schedule used by the nine local proofs. -/
def localRules : Rule → List (Ix.Rule signature)
  | .i => [appLeaf, appStem, appFork, dispatchLeaf, ruleI]
  | .k => [appLeaf, appStem, appFork, appLeaf, dispatchLeaf, ruleK]
  | .c => [appLeaf, appStem, appFork, appLeaf, appStem, dispatchLeaf, ruleC]
  | .w => [appLeaf, appStem, appFork, appLeaf, dispatchStem, ruleW]
  | .b => [appLeaf, appStem, appFork, appLeaf, appLeaf, dispatchStem, ruleB]
  | .bp => [appLeaf, appStem, appFork, appLeaf, appLeaf, appStem, dispatchStem, ruleBp]
  | .tl => [appLeaf, appStem, appFork, appLeaf, appStem, dispatchFork, ruleTl]
  | .ts => [appLeaf, appStem, appFork, appLeaf, appStem, appLeaf, dispatchFork, ruleTs]
  | .tf => [appLeaf, appStem, appFork, appLeaf, appStem, appLeaf, appStem, dispatchFork, ruleTf]

/-- All nine compiled local redexes are well formed. -/
theorem local_source_wf (r : Rule) : Ix.WF (compilePattern r.lhs r.arity).net := by
  cases r
  · exact LocalI.source_wf
  · exact LocalK.source_wf
  · exact LocalC.source_wf
  · exact LocalW.source_wf
  · exact LocalB.source_wf
  · exact LocalBp.source_wf
  · exact LocalTl.source_wf
  · exact LocalTs.source_wf
  · exact LocalTf.source_wf

/-- Exact simulation of every LTC V5 [disp] rule with free pattern ports. -/
theorem local_simulation (r : Rule) :
    Ix.Steps table (compilePattern r.lhs r.arity).net (localCost r)
      (namedRhs r (localNames r)).net := by
  cases r
  · exact LocalI.run
  · exact LocalK.run
  · exact LocalC.run
  · exact LocalW.run
  · exact LocalB.run
  · exact LocalBp.run
  · exact LocalTl.run
  · exact LocalTs.run
  · exact LocalTf.run

/-- The local simulations retain their actual rule sequences and ledgers. -/
theorem local_accounted (r : Rule) :
    AccountedRun (compilePattern r.lhs r.arity) (localRules r)
      (namedRhs r (localNames r)) := by
  cases r
  · exact LocalI.accounted
  · exact LocalK.accounted
  · exact LocalC.accounted
  · exact LocalW.accounted
  · exact LocalB.accounted
  · exact LocalBp.accounted
  · exact LocalTl.accounted
  · exact LocalTs.accounted
  · exact LocalTf.accounted

/-- The local resource-aware RHSs are normal, even for K and W. -/
theorem local_normal (r : Rule) : Ix.Normal table (namedRhs r (localNames r)).net := by
  cases r
  · exact LocalI.normal
  · exact LocalK.normal
  · exact LocalC.normal
  · exact LocalW.normal
  · exact LocalB.normal
  · exact LocalBp.normal
  · exact LocalTl.normal
  · exact LocalTs.normal
  · exact LocalTf.normal

/-- Every finishing schedule of an open local source has the tabulated cost
and the same literal named result. -/
theorem local_every_order (r : Rule) {N : Ix.Net signature} {n : Nat}
    (h : Ix.Steps table (compilePattern r.lhs r.arity).net n N)
    (hn : Ix.Normal table N) : n = localCost r ∧ N = (namedRhs r (localNames r)).net :=
  finishing_unique (local_source_wf r) (local_simulation r) (local_normal r) h hn

end TreeCalculus.Ltc.Interaction
