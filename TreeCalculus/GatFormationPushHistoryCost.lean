/-
# The original history program on the formerly open branch

The current-certificate route and the history route read different inputs.
Here the sender is not queried. The old round is executed and its evidence
is retained. Selection reads the third entry of the returned B record.
-/
import TreeCalculus.GatFormationPushPaidSignal

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem gfp5_history_run (m n : Nat) (ea eb : gfpxData) (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (e₁ e₂ e : gnpRepeatEvidence) (tail : List gnpRepeatEvidence)
    (hh : eb.history = e₁ :: e₂ :: e :: tail) (J : Judgement) (d : Deriv) :
    let pair := Tree.fork (gfpxCode (m+3) ea) (gfpxCode (n+1) eb)
    let B := gfpxCode n eb
    let E := gfpyEv ea eb
    let R := Tree.fork (.fork (gfpxCode (m+2) ea) B) E
    let D := gfpiCode (m+1) (gfpsOf ea e.2.1)
    let Q := r15NetProofPair J d
    let answer := check (gfpsExt2 ea.choice ea.fresh e.2.1) J d
    let U := Tree.fork (gtBool answer) (gfpiCode m (gfpsOf ea e.2.1))
    ∃ r i u, Tree.EvalC gfpyRound pair R r ∧
      Tree.EvalC gfphInstall R (.fork (.fork D B) E) i ∧ Tree.EvalC gfpiUse (.fork D Q) U u ∧
      Tree.EvalC gfphAll (.fork pair Q) (.fork U (.fork B E)) (r + i + u + 145) := by
  intro pair B E R D Q answer U
  have ok := gfp5_history ea eb hb e (by rw [hh]; simp)
  obtain ⟨⟨_, hr⟩, ⟨_, hi⟩, ⟨_, hu⟩⟩ := gfph_all_stages m n ea eb ha hb e₁ e₂ e tail hh ok J d
  have s₁ := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst pair Q) hr) (Tree.gcSnd pair Q)
  have s₂ := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst R Q) hi) (Tree.gcSnd R Q)
  have s₃ := gfpc_if_pass (gfpq_shape_fork (.fork D B) E Q) (gfp5_use_frame hu)
  have rest := gfpc_if_pass (gfpq_shape_fork (.fork (gfpxCode (m+2) ea) B) E Q)
    (r15NetCompose_cost s₂ s₃)
  exact ⟨_, _, _, hr, hi, hu, (r15NetCompose_cost s₁ rest).cast (by omega)⟩

def gfp5Entry (r : Bool) : gnpRepeatEvidence := (true, r, gnpRepeatReceivedD true r)
def gfp5Host (c : Bool) (H : List gnpRepeatEvidence) : gfpxData :=
  ⟨c, false, false, gnpRepeatReceivedD false false, H⟩

/-- Explicit admitted inputs, not a reachability claim about the session
driver. The third label and A's choice are both true. Either bit can occur. -/
theorem gfp5_residual (r : Bool) (ka kb : Nat) (Q : Tree) :
    let ea := gfp5Host true []
    let eb := gfp5Host false [gfp5Entry false, gfp5Entry true, gfp5Entry r]
    gfpxInvariant ea ∧ gfpxInvariant eb ∧
    ∃ k, Tree.EvalC gfphInstall (.fork (.fork (gfpxCode (ka+1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode ka (gfpsOf ea r)) (gfpxCode kb eb)) Q) k := by
  intro ea eb
  have ha : gfpxInvariant ea := ⟨gfph_seed_accept _ _ _, by simp [ea, gfp5Host]⟩
  have hb : gfpxInvariant eb := by
    refine ⟨gfph_seed_accept _ _ _, ?_⟩
    intro ev h
    simp only [eb, gfp5Host, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact gnpRepeat_received_checked true _
  exact ⟨ha, hb, gfph_install_served ka kb ea eb ha hb (gfp5Entry false) (gfp5Entry true)
    (gfp5Entry r) [] rfl (gfp5_history ea eb hb (gfp5Entry r) (by simp [eb, gfp5Host])) Q⟩

end TreeCalculus.Gat
