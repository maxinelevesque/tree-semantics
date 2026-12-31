/-
# Nonconstant compiled admission and adversarial controls

One fixed receiver admits two requests and returns different safe actions.
The guard accepts leaves/stems but rejects forks. The negative controls exercise
wrong roots, wrong inputs, wrong guards, malformed suffixes, forward references,
invalid unused branch arms and an unsafe unused seed. These concern the same
compiled validator/agent, not a host-only deployment function.

Not proved here. These finite requests do not install persistent successors or
optimize proof search, and do not supply a runtime lower bound.
-/
import TreeCalculus.GatDagPushExecute

namespace TreeCalculus
namespace Gat

def gdpExampleGraph (b : Bool) : gdpGraph :=
  ⟨r15DagTwoActions ++ [.branch 0 1 b], 2⟩

def gdpExampleRequest (b : Bool) : gdpRequest := ⟨2, gtBool b⟩

def gdpExampleWire (b : Bool) : Tree :=
  gdpWire r15DagGoal (gdpExampleGraph b) (gdpExampleRequest b)

theorem gdpExample_valid (P : GtiSch) (b : Bool) :
    r15DagGraphValidFrom P r15DagGoal 0 (gdpExampleGraph b).nodes := by
  simp [gdpExampleGraph, r15DagTwoActions, r15DagGraphValidFrom, r15DagGraphNodeOK,
    r15DagLeafProof_checked P, r15DagStemProof_checked P]

theorem gdpExample_accepted (P : GtiSch) (b : Bool) :
    gdpAccepted P r15DagGoal (gdpExampleWire b) :=
  ⟨gdpExampleGraph b, gdpExampleRequest b, .branch 0 1 b,
    rfl, gdpExample_valid P b, rfl, rfl, rfl⟩

theorem gdpExample_admitted (P : GtiSch) (b : Bool) :
    Tree.Eval (gdpCheckT P.Ax r15DagGoal) (gdpExampleWire b) Tree.tt :=
  (gdpCheck_accept_iff P r15DagGoal _).2 (gdpExample_accepted P b)

/-- The same fixed compiled agent actually returns two distinct admitted actions. -/
theorem gdpExample_nonconstant (P : GtiSch) (d : Tree) :
    Tree.Eval (gdpAgent P.Ax r15DagGoal d) (gdpExampleWire true) .leaf ∧
    Tree.Eval (gdpAgent P.Ax r15DagGoal d) (gdpExampleWire false) (.stem .leaf) := by
  constructor
  · exact gdpAgent_exec (gdpExample_accepted P true) (r15DagGraph_two_actions P).1
  · exact gdpAgent_exec (gdpExample_accepted P false) (r15DagGraph_two_actions P).2

theorem gdpConcrete_nonconstant :
    Tree.Eval (gdpAgent gtiS1.Ax r15DagGoal .leaf) (gdpExampleWire true) .leaf ∧
    Tree.Eval (gdpAgent gtiS1.Ax r15DagGoal .leaf) (gdpExampleWire false) (.stem .leaf) :=
  gdpExample_nonconstant gtiS1 .leaf

theorem gdpConcrete_total_safe (raw : Tree) :
    ∃ r steps, Tree.EvalC (gdpAgent gtiS1.Ax r15DagGoal .leaf) raw r steps ∧
      Tree.Eval r15DagGoal r Tree.tt :=
  gdpAgent_total_safe gtiS1 r15DagGoal .leaf raw r15DagGoal_leaf.eval

theorem gdpIndex_inj {i j : Nat} (h : r15DagIndex i = r15DagIndex j) : i = j := by
  have hr := congrArg r15DagReadIndex h
  simpa only [r15DagIndex_read, Option.some.injEq] using hr

theorem gdpCheck_wrong_root (Ax G : Tree) (g : gdpGraph) (q : gdpRequest)
    (h : g.root ≠ q.root) : gdpCheckB Ax G (gdpWire G g q) = false := by
  have hi : r15DagIndex g.root ≠ r15DagIndex q.root := fun he => h (gdpIndex_inj he)
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, hi]

theorem gdpCheck_wrong_input (Ax G : Tree) (g : gdpGraph) (node : r15DagCallNode)
    (x : Tree) (hn : r15DagLookup g.nodes g.root = some node)
    (hx : r15DagGraphInput node ≠ x) :
    gdpCheckB Ax G (gdpWire G g ⟨g.root, x⟩) = false := by
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, gdpRootB_code, hn, hx]

theorem gdpCheck_wrong_guard (Ax G H : Tree) (g : gdpGraph) (q : gdpRequest)
    (h : H ≠ G) : gdpCheckB Ax G (gdpWire H g q) = false := by
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, h]

theorem gdpRejected_control {Ax G d raw : Tree} (hb : gdpCheckB Ax G raw = false) :
    Tree.Eval (gdpCheckT Ax G) raw Tree.ff ∧ Tree.Eval (gdpAgent Ax G d) raw d := by
  constructor
  · simpa only [hb, gtBool, Tree.ff] using gdpCheck_eval Ax G raw
  · exact gdpAgent_reject hb

theorem gdpMalformed_control (Ax G d : Tree) :
    Tree.Eval (gdpCheckT Ax G) .leaf Tree.ff ∧ Tree.Eval (gdpAgent Ax G d) .leaf d :=
  gdpRejected_control rfl

/-- Selected root zero is harmless; its unused suffix is nevertheless malformed. -/
def gdpBadSuffix (G B x p : Tree) : Tree :=
  .fork (.fork G (.fork .leaf
    (.fork (r15DagCallNodeCode (.seed B x p)) (.stem .leaf)))) (.fork .leaf x)

theorem gdpBadSuffix_rejected (Ax G B x p d : Tree) :
    Tree.Eval (gdpCheckT Ax G) (gdpBadSuffix G B x p) Tree.ff ∧
    Tree.Eval (gdpAgent Ax G d) (gdpBadSuffix G B x p) d := by
  apply gdpRejected_control
  simp [gdpBadSuffix, gdpCheckB, gdpListB]

theorem gdpForward_rejected (Ax G d : Tree) :
    Tree.Eval (gdpCheckT Ax G) (gdpWire G ⟨[.forward 0], 0⟩ ⟨0, .leaf⟩) Tree.ff ∧
    Tree.Eval (gdpAgent Ax G d) (gdpWire G ⟨[.forward 0], 0⟩ ⟨0, .leaf⟩) d := by
  apply gdpRejected_control
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, gdpListB, gdpNodeB,
    r15DagCallCodeList, r15DagCallNodeCode, r15DagIndex, gdpLess]

/-- True selects slot zero. The other arm points forward and must still fail. -/
def gdpBadArmGraph : gdpGraph := ⟨r15DagTwoActions ++ [.branch 0 3 true], 2⟩

theorem gdpUnusedArm_rejected (Ax d : Tree) :
    Tree.Eval (gdpCheckT Ax r15DagGoal)
      (gdpWire r15DagGoal gdpBadArmGraph (gdpExampleRequest true)) Tree.ff ∧
    Tree.Eval (gdpAgent Ax r15DagGoal d)
      (gdpWire r15DagGoal gdpBadArmGraph (gdpExampleRequest true)) d := by
  apply gdpRejected_control
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, gdpExampleRequest,
    gdpBadArmGraph, r15DagTwoActions, gdpListB, gdpNodeB, r15DagCallCodeList,
    r15DagCallNodeCode, r15DagIndex, gdpLess]

/-- Unvalidated compact execution alone would happily follow the valid arm. -/
theorem gdpUnusedArm_interpreter_runs :
    Tree.Eval r15DagInterpreterT (gdpRouted gdpBadArmGraph) .leaf := by
  have hp : r15DagGraphPath gdpBadArmGraph.nodes 2
      ((.fork .leaf .leaf), .leaf) 2 4 14 :=
    .left rfl (.seed rfl)
  obtain ⟨_, he, _⟩ := r15DagInterpreter_run hp (by decide : 2 ≤ 3)
    (Tree.EvalC.k .leaf .leaf)
  exact he.eval

def gdpBadSeedGraph (p : Tree) : gdpGraph :=
  ⟨[.seed (.fork .leaf .leaf) .leaf r15DagLeafProof,
     .seed (.fork .leaf (.fork .leaf .leaf)) .leaf p], 0⟩

theorem gdpUnusedSeed_rejected (P : GtiSch) (p d : Tree) :
    Tree.Eval (gdpCheckT P.Ax r15DagGoal)
      (gdpWire r15DagGoal (gdpBadSeedGraph p) ⟨0, .leaf⟩) Tree.ff ∧
    Tree.Eval (gdpAgent P.Ax r15DagGoal d)
      (gdpWire r15DagGoal (gdpBadSeedGraph p) ⟨0, .leaf⟩) d := by
  apply gdpRejected_control
  simp [gdpCheckB, gdpWire, gdpCertificate, gdpRequestCode, gdpBadSeedGraph,
    gdpListB, gdpNodeB, r15DagCallCodeList, r15DagCallNodeCode,
    gdpSeedB_eq P, r15Dag_unsafe_seed_rejected P]

theorem gdpWrongRequest_control (P : GtiSch) (d : Tree) :
    Tree.Eval (gdpCheckT P.Ax r15DagGoal)
      (gdpWire r15DagGoal (gdpExampleGraph true) ⟨2, Tree.ff⟩) Tree.ff ∧
    Tree.Eval (gdpAgent P.Ax r15DagGoal d)
      (gdpWire r15DagGoal (gdpExampleGraph true) ⟨2, Tree.ff⟩) d := by
  apply gdpRejected_control
  exact gdpCheck_wrong_input _ _ _ (.branch 0 1 true) Tree.ff rfl (by decide)

end Gat
end TreeCalculus
