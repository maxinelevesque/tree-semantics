/-
# Constructing the existing LTC accounting certificates from firing

**`AccountedStep.of_fireChecked`** constructs all fields of F5's existing
accounting interface from a checked firing and distinct endpoint stores.
The agent and producer-node equations are derived from W1 weighted counts,
rather than supplied as additional certificates. **`graph_nodes`** and
**`graph_agents`** identify finite graph counts with actual store counts.

The calculus is Zya's LTC V5 [disp], `disp-ic.md` §3.1. These are proofs
about the independently designed interaction table and finite compiler.

Not proved here. Arbitrary W1 nets are not converted to `Graph.Checked`
presentations. `LtcNetSoundLedger.steps_accounted` accounts for every
well-formed W1 run directly, without requiring such presentations.
-/
import TreeCalculus.LtcNetSoundLedger

namespace TreeCalculus.Ltc.Interaction

/-- In a distinct finite store, every listed cell has its listed kind. -/
theorem lookup_eq_of_mem {cs : List (Ix.Name × Kind)}
    (hd : (cs.map Prod.fst).Nodup) {n : Ix.Name} {k : Kind} (hm : (n, k) ∈ cs) :
    lookup cs n = some k := by
  induction cs with
  | nil => cases hm
  | cons c cs ih =>
    rcases c with ⟨a, j⟩
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      simp [lookup]
    · have hna : n ≠ a := by
        intro he
        subst n
        exact ha (List.mem_map.mpr ⟨(a, k), hm, rfl⟩)
      simp only [lookup, ite_eq_right hna]
      exact ih ht hm

/-- Distinct cell names enumerate exactly the interpreted finite store. -/
theorem Graph.support (g : Graph) (hd : (g.cells.map Prod.fst).Nodup) :
    Ix.Ledger.Support g.net (g.cells.map Prod.fst) :=
  ⟨hd, fun n => ⟨g.supported n, lookup_present g.cells n⟩⟩

/-- Weighted store count agrees with the finite cell list when names are distinct. -/
theorem graph_count (w : Kind → Int) (g : Graph) (hd : (g.cells.map Prod.fst).Nodup) :
    Ix.Ledger.count w g.net = (g.cells.map (fun c => w c.2)).sum := by
  rw [Ix.Ledger.count_eq w (g.support hd)]
  unfold Ix.Ledger.total
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  change Ix.Ledger.cellWeight w (lookup g.cells c.1) = w c.2
  rw [lookup_eq_of_mem hd (show (c.1, c.2) ∈ g.cells from hc)]
  rfl

/-- Actual finite agent count is the cell-list length, with no duplicate names. -/
theorem graph_agents (g : Graph) (hd : (g.cells.map Prod.fst).Nodup) :
    Ix.Ledger.agentCount g.net = (g.cells.length : Int) := by
  have h := Ix.Ledger.agentCount_eq (g.support hd)
  simpa only [List.length_map] using h

private theorem cast_nodes (cs : List (Ix.Name × Kind)) :
    (cs.map (fun c => (nodeWeight c.2 : Int))).sum =
      ((cs.map (fun c => nodeWeight c.2)).sum : Int) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih]

/-- Producer-node count of the actual graph is its finite node sum [disp]. -/
theorem graph_nodes (g : Graph) (hd : (g.cells.map Prod.fst).Nodup) :
    netNodes g.net = (g.nodes : Int) := by
  exact (graph_count netNodeWeight g hd).trans (cast_nodes g.cells)

/-- A finite firing certificate proves equality with its actual named reduct. -/
theorem FireChecked.fire_eq {g h : Graph} {r : Ix.Rule signature} {a b : Ix.Name}
    (hf : FireChecked g h r a b) : Ix.fire g.net r a b = h.net := by
  rcases hf with ⟨gc, hc, hr, ha, hb, hj, ho, hs, he, hi, hl, hp⟩
  have step : Ix.Step table g.net (Ix.fire g.net r a b) :=
    .fire hr ha hb hj (.inl ho)
  exact equal_of_checks h (afterNames g r a b)
    (step.wf table_wellFormed (g.wf gc)) (supported_fire g.supported r a b)
    (fun n hn => hs n (h.supported n hn)) he hi hl hp hc

/-- Derive both balance fields of F5's accounting interface from the firing. -/
theorem AccountedStep.of_fireChecked {g h : Graph} {r : Ix.Rule signature}
    {a b : Ix.Name} (hf : FireChecked g h r a b)
    (hg : (g.cells.map Prod.fst).Nodup) (hh : (h.cells.map Prod.fst).Nodup) :
    AccountedStep g h r := by
  have heq := hf.fire_eq
  rcases hf with ⟨gc, hc, hr, ha, hb, hj, ho, hs, he, hi, hl, hp⟩
  have hen : Ix.Enabled g.net r a b := ⟨ha, hb, hj, .inl ho⟩
  have hn := firing_nodes (g.wf gc) hr hen
  have hn' := firing_agents (g.wf gc) hr hen
  rw [heq, graph_nodes g hg, graph_nodes h hh] at hn
  rw [heq, graph_agents g hg, graph_agents h hh] at hn'
  have hr' := rule_agent_change r hr
  refine ⟨⟨a, b, ?_⟩, ⟨hg, hh⟩, ?_, ?_⟩
  · exact ⟨gc, hc, hr, ha, hb, hj, ho, hs, he, hi, hl, hp⟩
  · omega
  · omega

end TreeCalculus.Ltc.Interaction
