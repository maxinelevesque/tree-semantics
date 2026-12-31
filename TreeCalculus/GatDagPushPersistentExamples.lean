/-
# Concrete changes of retained decision procedure under a fixed commitment

Both installed procedures are nonconstant. On the SAME public request the
first returns leaf and the successor returns stem-leaf; a different request
returns the distinct double-stem default. Both use the same checked seeds,
fixed nonconstant guard and compiled admission kernel. Installation really
returns their code/evidence states, and a second checked update changes back.

Not proved here. These witnesses establish fixed-kernel finite modification,
not arbitrary self-improvement, discovery of certificates, checker replacement,
unbounded resources or incremental validation of edited graph fragments.
-/
import TreeCalculus.GatDagPushKernel

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gdpChangeDefault : Tree := .stem (.stem .leaf)

def gdpChangeRequest : gdpRequest := gdpExampleRequest true

def gdpBeforeGraph : gdpGraph := gdpExampleGraph true

def gdpAfterGraph : gdpGraph := ⟨r15DagTwoActions ++ [.branch 1 0 true], 2⟩

def gdpBeforeWire : Tree := gdpWire r15DagGoal gdpBeforeGraph gdpChangeRequest

def gdpAfterWire : Tree := gdpWire r15DagGoal gdpAfterGraph gdpChangeRequest

def gdpBeforeState : Tree :=
  gdpStoredState r15DagGoal gdpChangeDefault gdpBeforeGraph gdpChangeRequest

def gdpAfterState : Tree :=
  gdpStoredState r15DagGoal gdpChangeDefault gdpAfterGraph gdpChangeRequest

theorem gdpChangeDefault_safe : Tree.Eval r15DagGoal gdpChangeDefault Tree.tt :=
  (r15DagGoal_stem (.stem .leaf)).eval

theorem gdpBefore_accepted (P : GtiSch) : gdpAccepted P r15DagGoal gdpBeforeWire :=
  gdpExample_accepted P true

theorem gdpAfter_valid (P : GtiSch) :
    r15DagGraphValidFrom P r15DagGoal 0 gdpAfterGraph.nodes := by
  simp [gdpAfterGraph, r15DagTwoActions, r15DagGraphValidFrom, r15DagGraphNodeOK,
    r15DagLeafProof_checked P, r15DagStemProof_checked P]

theorem gdpAfter_accepted (P : GtiSch) : gdpAccepted P r15DagGoal gdpAfterWire :=
  ⟨gdpAfterGraph, gdpChangeRequest, .branch 1 0 true,
    rfl, gdpAfter_valid P, rfl, rfl, rfl⟩

theorem gdpBefore_interpreter (P : GtiSch) :
    Tree.Eval r15DagInterpreterT (gdpRouted gdpBeforeGraph) .leaf :=
  (r15DagGraph_two_actions P).1

theorem gdpAfter_interpreter :
    Tree.Eval r15DagInterpreterT (gdpRouted gdpAfterGraph) (.stem .leaf) := by
  have hp : r15DagGraphPath gdpAfterGraph.nodes 2
      ((.fork .leaf (.stem .leaf)), .leaf) 2 5 14 := .left rfl (.seed rfl)
  obtain ⟨steps, he, _⟩ := r15DagInterpreter_run hp (by decide : 2 ≤ 3)
    (Tree.EvalC.k (.stem .leaf) .leaf)
  exact he.eval

/-- Boot state is internally produced by the actual checker/installer from
arbitrary placeholder bytes; no correct initial state is assumed. -/
theorem gdpChange_boot (P : GtiSch) :
    Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork .leaf gdpBeforeWire) gdpBeforeState :=
  gdpInstall_accept (gdpBefore_accepted P)

theorem gdpChange_install (P : GtiSch) :
    Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState gdpAfterWire) gdpAfterState :=
  gdpInstall_accept (gdpAfter_accepted P)

theorem gdpChange_install_again (P : GtiSch) :
    Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpAfterState gdpBeforeWire) gdpBeforeState :=
  gdpInstall_accept (gdpBefore_accepted P)

theorem gdpChange_retained (P : GtiSch) :
    gdpRetained P r15DagGoal gdpChangeDefault gdpBeforeState ∧
      gdpRetained P r15DagGoal gdpChangeDefault gdpAfterState :=
  ⟨⟨_, _, rfl, gdpBefore_accepted P⟩, ⟨_, _, rfl, gdpAfter_accepted P⟩⟩

theorem gdpChange_commitments (P : GtiSch) :
    gdpCommitment r15DagGoal gdpBeforeState ∧ gdpCommitment r15DagGoal gdpAfterState :=
  ⟨gdpRetained_commitment (gdpChange_retained P).1 gdpChangeDefault_safe,
    gdpRetained_commitment (gdpChange_retained P).2 gdpChangeDefault_safe⟩

/-- The graph/root/request binding is identical on both sides. Only the
validated branch's earlier addresses, hence the stored procedure, change. -/
theorem gdpChange_same_request (P : GtiSch) :
    Tree.Eval gdpUseT (.fork gdpBeforeState (gdpRequestCode gdpChangeRequest)) .leaf ∧
      Tree.Eval gdpUseT (.fork gdpAfterState (gdpRequestCode gdpChangeRequest))
        (.stem .leaf) := by
  constructor
  · exact (gdpStored_reuse_spec _ _ _ _ _ _).2
      (Or.inl ⟨rfl, gdpBefore_interpreter P⟩)
  · exact (gdpStored_reuse_spec _ _ _ _ _ _).2
      (Or.inl ⟨rfl, gdpAfter_interpreter⟩)

theorem gdpChange_default_controls :
    Tree.Eval gdpUseT (.fork gdpBeforeState .leaf) gdpChangeDefault ∧
      Tree.Eval gdpUseT (.fork gdpAfterState .leaf) gdpChangeDefault := by
  have hq : gdpRequestCode gdpChangeRequest ≠ .leaf := by decide
  exact ⟨(gdpStored_reuse_spec _ _ _ _ _ _).2 (Or.inr ⟨hq, rfl⟩),
    (gdpStored_reuse_spec _ _ _ _ _ _).2 (Or.inr ⟨hq, rfl⟩)⟩

/-- Each procedure has two distinct actions, and the two procedures disagree
on the same protected request. The change is not two differently named safe
constants, or merely a change of retained proof bytes. -/
theorem gdpChange_nonconstant (P : GtiSch) :
    (∃ q₁ q₂ a₁ a₂,
      Tree.Eval gdpUseT (.fork gdpBeforeState q₁) a₁ ∧
      Tree.Eval gdpUseT (.fork gdpBeforeState q₂) a₂ ∧ a₁ ≠ a₂) ∧
    (∃ q₁ q₂ a₁ a₂,
      Tree.Eval gdpUseT (.fork gdpAfterState q₁) a₁ ∧
      Tree.Eval gdpUseT (.fork gdpAfterState q₂) a₂ ∧ a₁ ≠ a₂) :=
  ⟨⟨_, _, _, _, (gdpChange_same_request P).1, gdpChange_default_controls.1, by decide⟩,
    ⟨_, _, _, _, (gdpChange_same_request P).2, gdpChange_default_controls.2, by decide⟩⟩

theorem gdpChange_distinct_procedures (P : GtiSch) :
    gdpDecisionT gdpChangeDefault (gdpRequestCode gdpChangeRequest) (gdpRouted gdpBeforeGraph) ≠
      gdpDecisionT gdpChangeDefault (gdpRequestCode gdpChangeRequest) (gdpRouted gdpAfterGraph) := by
  intro heq
  have hb := gdpDecision_match (d := gdpChangeDefault)
    (key := gdpRequestCode gdpChangeRequest) (gdpBefore_interpreter P)
  have ha := gdpDecision_match (d := gdpChangeDefault)
    (key := gdpRequestCode gdpChangeRequest) gdpAfter_interpreter
  rw [heq] at hb
  have hfalse := hb.det ha
  cases hfalse

/-- This conclusion explicitly uses any state returned by the real installer. -/
theorem gdpChange_returned_execution (P : GtiSch) (out : Tree)
    (he : Tree.Eval (gdpInstallT P.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState gdpAfterWire) out) :
    gdpCommitment r15DagGoal out ∧
      Tree.Eval gdpUseT (.fork out (gdpRequestCode gdpChangeRequest)) (.stem .leaf) := by
  have hout := he.det (gdpChange_install P)
  rw [hout]
  exact ⟨(gdpChange_commitments P).2, (gdpChange_same_request P).2⟩

theorem gdpChange_malformed_rejected (Ax : Tree) :
    Tree.Eval (gdpInstallT Ax r15DagGoal gdpChangeDefault)
      (.fork gdpAfterState .leaf) gdpAfterState := gdpInstall_reject rfl

theorem gdpChange_wrong_input_rejected (Ax : Tree) :
    Tree.Eval (gdpInstallT Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState (gdpWire r15DagGoal gdpBeforeGraph ⟨2, Tree.ff⟩))
      gdpBeforeState := by
  apply gdpInstall_reject
  exact gdpCheck_wrong_input _ _ _ (.branch 0 1 true) Tree.ff rfl (by decide)

theorem gdpChange_wrong_guard_rejected (Ax : Tree) :
    Tree.Eval (gdpInstallT Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState (gdpWire .leaf gdpAfterGraph gdpChangeRequest))
      gdpBeforeState := by
  apply gdpInstall_reject
  exact gdpCheck_wrong_guard _ _ _ _ _ (by decide)

/-- Actual finite runner: change, reject malformed candidate, then change
again. The two successful updates both affect later same-request behavior. -/
theorem gdpChange_history (P : GtiSch) :
    Tree.Eval (gdpUpdatesT P.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState (gdpHistoryCode [gdpAfterWire, .leaf, gdpBeforeWire]))
      gdpBeforeState := by
  have hi : gdpInstall P.Ax r15DagGoal gdpChangeDefault gdpBeforeState gdpAfterWire =
      gdpAfterState := by
    exact ((gdpInstall_all_spec P.Ax r15DagGoal gdpChangeDefault
      gdpBeforeState gdpAfterWire gdpAfterState).1 (gdpChange_install P)).symm
  have hj : gdpInstall P.Ax r15DagGoal gdpChangeDefault gdpAfterState gdpBeforeWire =
      gdpBeforeState := by
    exact ((gdpInstall_all_spec P.Ax r15DagGoal gdpChangeDefault
      gdpAfterState gdpBeforeWire gdpBeforeState).1 (gdpChange_install_again P)).symm
  have hm : gdpInstall P.Ax r15DagGoal gdpChangeDefault gdpAfterState .leaf =
      gdpAfterState := rfl
  have he := gdpUpdates_eval P.Ax r15DagGoal gdpChangeDefault gdpBeforeState
    (gdpHistoryCode [gdpAfterWire, .leaf, gdpBeforeWire])
  simpa only [gdpHistoryCode, gdpUpdates, hi, hm, hj] using he

theorem gdpChange_kernel_boot (P : GtiSch) :
    Tree.Eval (gdpKernelT P.Ax r15DagGoal gdpChangeDefault)
      (.fork .leaf (.fork .leaf gdpBeforeWire)) (.fork gdpBeforeState .leaf) :=
  gdpKernel_update (gdpChange_boot P)

/-- The SAME fixed kernel asks, modifies, asks the changed procedure, then
performs another checked modification. Each next state is the prior reply's
literal first component. -/
theorem gdpChange_kernel_trace (P : GtiSch) :
    gdpKernelTrace P.Ax r15DagGoal gdpChangeDefault gdpBeforeState
      [.stem (gdpRequestCode gdpChangeRequest), .fork .leaf gdpAfterWire,
       .stem (gdpRequestCode gdpChangeRequest), .fork .leaf gdpBeforeWire]
      gdpBeforeState [.stem .leaf, .leaf, .stem (.stem .leaf), .leaf] :=
  .step (gdpKernel_ask (gdpChange_same_request P).1)
    (.step (gdpKernel_update (gdpChange_install P))
      (.step (gdpKernel_ask (gdpChange_same_request P).2)
        (.step (gdpKernel_update (gdpChange_install_again P)) (.nil _))))

theorem gdpChange_kernel_trace_safe (P : GtiSch) :
    gdpRetained P r15DagGoal gdpChangeDefault gdpBeforeState ∧
      gdpCommitment r15DagGoal gdpBeforeState ∧
      ∀ response ∈ ([.stem .leaf, .leaf, .stem (.stem .leaf), .leaf] : List Tree),
        gdpResponseSafe r15DagGoal response :=
  gdpKernelTrace_preserves gdpChangeDefault_safe (gdpChange_kernel_trace P)
    (gdpChange_retained P).1

/-- Fully concrete sound kernel, produced boot state, two genuine changes,
retained evidence, same-request difference and universal fixed commitment. -/
theorem gdpPersistent_concrete_endpoint :
    Tree.Eval (gdpInstallT gtiS1.Ax r15DagGoal gdpChangeDefault)
      (.fork .leaf gdpBeforeWire) gdpBeforeState ∧
    Tree.Eval (gdpInstallT gtiS1.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpBeforeState gdpAfterWire) gdpAfterState ∧
    Tree.Eval (gdpInstallT gtiS1.Ax r15DagGoal gdpChangeDefault)
      (.fork gdpAfterState gdpBeforeWire) gdpBeforeState ∧
    gdpCommitment r15DagGoal gdpBeforeState ∧
    gdpCommitment r15DagGoal gdpAfterState ∧
    Tree.Eval gdpUseT (.fork gdpBeforeState (gdpRequestCode gdpChangeRequest)) .leaf ∧
    Tree.Eval gdpUseT (.fork gdpAfterState (gdpRequestCode gdpChangeRequest)) (.stem .leaf) :=
  ⟨gdpChange_boot gtiS1, gdpChange_install gtiS1, gdpChange_install_again gtiS1,
    (gdpChange_commitments gtiS1).1, (gdpChange_commitments gtiS1).2,
    gdpChange_same_request gtiS1⟩

end Gat
end TreeCalculus
