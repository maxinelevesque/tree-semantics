/-
# LTC ledgers derived from actual interaction-net firings

**`firing_nodes`** derives the producer-node balance from W1's weighted
firing theorem and the checked LTC table. **`trace_nodes`** telescopes
these derived balances along any actual labelled W1 run;
**`steps_accounted`** supplies such a trace for every finite run from a
well-formed net. No graph certificate or assumed balance is required.
Agent counts and actual socket-created scalar loops are retained separately.

The source calculus is Zya's LTC V5 [disp],
`docs/interaction-nets/disp-ic.md` §3.1. The interaction table and these
weighted firing proofs are independent of disp's implementation.

Not proved here. These net resource pulses are not identified with the
copy/drop fields of an arbitrary LTC term-rewriting derivation. Strict
compilation soundness and an evaluator interaction-count formula are separate.
-/
import TreeCalculus.LtcNetEval
import TreeCalculus.IxLedgerRun

namespace TreeCalculus.Ltc.Interaction

/-- Integer producer weight used uniformly by the firing and endpoint counts. -/
def netNodeWeight (k : signature.Kind) : Int := (nodeWeight k : Int)

/-- Every live constructor contributes one literal LTC node [disp]. -/
noncomputable def netNodes (N : Ix.Net signature) : Int :=
  Ix.Ledger.count netNodeWeight N

/-- The checked signed node increment of each actual LTC table entry. -/
theorem node_increment : ∀ r ∈ table,
    Ix.Ledger.increment netNodeWeight r =
      (copyPulse r : Int) - (burn r : Int) - (erasePulse r : Int) := by decide

private theorem ones_sum {A : Type} (xs : List A) :
    (xs.map (fun _ => (1 : Int))).sum = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, ih]
    omega

/-- A genuine firing derives its node balance from the checked rule weights. -/
theorem firing_nodes {N : Ix.Net signature} (hw : Ix.WF N)
    {r : Ix.Rule signature} (hr : r ∈ table) {a b : Ix.Name}
    (hen : Ix.Enabled N r a b) :
    netNodes N + (copyPulse r : Int) =
      netNodes (Ix.fire N r a b) + (burn r : Int) + (erasePulse r : Int) := by
  have hf := Ix.Ledger.fire_count netNodeWeight hw
    hen.left hen.right (hen.active.ne hw.wiring)
  have ht := node_increment r hr
  unfold netNodes Ix.Ledger.increment at *
  omega

/-- Actual agent creation/removal has the table's checked signed increment. -/
theorem firing_agents {N : Ix.Net signature} (hw : Ix.WF N)
    {r : Ix.Rule signature} (hr : r ∈ table) {a b : Ix.Name}
    (hen : Ix.Enabled N r a b) :
    Ix.Ledger.agentCount (Ix.fire N r a b) =
      Ix.Ledger.agentCount N + agentChange r.left r.right := by
  have hf := Ix.Ledger.fire_count (fun _ => (1 : Int)) hw
    hen.left hen.right (hen.active.ne hw.wiring)
  rw [ones_sum] at hf
  have ht := rule_agent_change r hr
  change Ix.Ledger.agentCount (Ix.fire N r a b) =
    Ix.Ledger.agentCount N - 1 - 1 + (r.rhs.kinds.length : Int) at hf
  omega

/-- Every single W1 step exposes one actual rule with both derived balances. -/
theorem step_accounted {N M : Ix.Net signature} (hw : Ix.WF N)
    (h : Ix.Step table N M) :
    ∃ r ∈ table,
      netNodes N + (copyPulse r : Int) = netNodes M + (burn r : Int) + (erasePulse r : Int) ∧
      Ix.Ledger.agentCount M = Ix.Ledger.agentCount N + agentChange r.left r.right := by
  cases h with
  | fire hr ha hb hj ho =>
    exact ⟨_, hr, firing_nodes hw hr ⟨ha, hb, hj, ho⟩,
      firing_agents hw hr ⟨ha, hb, hj, ho⟩⟩

/-- An arbitrary actual trace obeys the node ledger, without balance certificates. -/
theorem trace_nodes {N M : Ix.Net signature} {rs : List (Ix.Rule signature)} {l : Nat}
    (hw : Ix.WF N) (h : Ix.Ledger.Run table N rs l M) :
    netNodes N + ((rs.map copyPulse).sum : Int) =
      netNodes M + ((rs.map burn).sum : Int) + ((rs.map erasePulse).sum : Int) := by
  induction h with
  | refl => simp
  | step hr ha hb hj ho ht ih =>
    have hs := Ix.Step.fire hr ha hb hj ho
    have hf := firing_nodes hw hr ⟨ha, hb, hj, ho⟩
    have hi := ih (hs.wf table_wellFormed hw)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

/-- The same actual trace derives all signed agent changes. -/
theorem trace_agents {N M : Ix.Net signature} {rs : List (Ix.Rule signature)} {l : Nat}
    (hw : Ix.WF N) (h : Ix.Ledger.Run table N rs l M) :
    Ix.Ledger.agentCount M = Ix.Ledger.agentCount N +
      (rs.map (fun r => agentChange r.left r.right)).sum := by
  induction h with
  | refl => simp
  | step hr ha hb hj ho ht ih =>
    have hs := Ix.Step.fire hr ha hb hj ho
    have hf := firing_agents hw hr ⟨ha, hb, hj, ho⟩
    have hi := ih (hs.wf table_wellFormed hw)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- LTC bodies contain no scalar loops; context-created loops still count. -/
theorem trace_loops {N M : Ix.Net signature} {rs : List (Ix.Rule signature)} {l : Nat}
    (h : Ix.Ledger.Run table N rs l M) : M.loops = N.loops + l := by
  have hz : ∀ r ∈ table, r.rhs.loops = 0 := by decide
  induction h with
  | refl => simp
  | step hr ha hb hj ho ht ih =>
    rw [Ix.Ledger.fire_loops, hz _ hr] at ih
    omega

/-- Every finite W1 run admits one actual trace witnessing all three ledgers. -/
theorem steps_accounted {N M : Ix.Net signature} {n : Nat} (hw : Ix.WF N)
    (h : Ix.Steps table N n M) :
    ∃ rs l, Ix.Ledger.Run table N rs l M ∧ rs.length = n ∧
      netNodes N + ((rs.map copyPulse).sum : Int) =
        netNodes M + ((rs.map burn).sum : Int) + ((rs.map erasePulse).sum : Int) ∧
      Ix.Ledger.agentCount M = Ix.Ledger.agentCount N +
        (rs.map (fun r => agentChange r.left r.right)).sum ∧
      M.loops = N.loops + l := by
  obtain ⟨rs, l, ht, hn⟩ := Ix.Ledger.Steps.traced h
  exact ⟨rs, l, ht, hn, trace_nodes hw ht, trace_agents hw ht, trace_loops ht⟩

/-- Copy-minus-erase volume is the burn plus the actual endpoint node change. -/
theorem trace_size_law {N M : Ix.Net signature} {rs : List (Ix.Rule signature)} {l : Nat}
    (hw : Ix.WF N) (h : Ix.Ledger.Run table N rs l M) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) =
      ((rs.map burn).sum : Int) + netNodes M - netNodes N := by
  have hh := trace_nodes hw h
  omega

end TreeCalculus.Ltc.Interaction
