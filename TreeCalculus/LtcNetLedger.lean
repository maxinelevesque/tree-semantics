/-
# Agent and node ledgers for the LTC interaction table

**`rule_agent_change`** checks the fixed agent-count change of every table
entry. **`rule_node_ledger`** checks the producer-node balance: each dispatch
consumes one node, copying creates one, and erasure drops one. The nine
**`local_agent_ledger`** equations account for every creation and removal in
the exact open runs; **`local_burn`** checks their uniform three-node burn.
**`compile_agent_size`** counts raw syntax compilation, and
**`compilation_size_law`** transfers the existing LTC run size law to those
raw compiled sizes. It does not identify contextual term runs with net runs.

The LTC V5 rules and size-law precedent are [disp], `disp-ic.md` §3.1,
disp commit `26e2509` (Python prototypes only). The net table is independent.

Not proved here. Copy/erase volumes for arbitrary attached value regions,
a general weighted ledger for all W1 nets, and the strict evaluator cost
formula are not proved. Raw syntax agent count and the producer-node count
of an assembled value are different measures and are kept distinct.
-/
import TreeCalculus.LtcNetRules
import TreeCalculus.LtcSize

namespace TreeCalculus.Ltc.Interaction

/-- Total agents created by the local schedule, before resource propagation. -/
def localCreations (r : Rule) : Nat := ((localRules r).map (fun e => e.rhs.kinds.length)).sum

/-- All listed local events are table entries, and their number is the run length. -/
theorem local_schedule (r : Rule) :
    (∀ e ∈ localRules r, e ∈ table) ∧ (localRules r).length = localCost r := by
  cases r <;> decide

/-- All nine local runs consume exactly three literal nodes in dispatch. -/
theorem local_burn (r : Rule) : ((localRules r).map burn).sum = 3 := by
  cases r <;> decide

/-- No resource propagation has occurred at the free variable ports. -/
theorem local_no_propagation (r : Rule) :
    ((localRules r).map copyPulse).sum = 0 ∧ ((localRules r).map erasePulse).sum = 0 := by
  cases r <;> decide

/-- Endpoint cell lengths count distinct agents, not repeated list entries. -/
theorem local_agents_nodup (r : Rule) :
    ((compilePattern r.lhs r.arity).cells.map Prod.fst).Nodup ∧
    ((namedRhs r (localNames r)).cells.map Prod.fst).Nodup := by
  cases r <;> decide

/-- Exact endpoint agent ledger for every proved local run. -/
theorem local_agent_ledger (r : Rule) :
    (compilePattern r.lhs r.arity).cells.length + localCreations r =
      (namedRhs r (localNames r)).cells.length + 2 * localCost r := by
  have hh := (local_accounted r).agent_ledger
  rw [(local_schedule r).2] at hh
  exact hh

/-- The open skeleton starts with three producer nodes and ends with none. -/
theorem local_node_ledger (r : Rule) :
    ((compilePattern r.lhs r.arity).cells.map (fun c => nodeWeight c.2)).sum = 3 ∧
    ((namedRhs r (localNames r)).cells.map (fun c => nodeWeight c.2)).sum = 0 := by
  cases r <;> decide

/-- The uniform three-node law summed along the actual nine local traces. -/
theorem local_trace_nodes (r : Rule) :
    (compilePattern r.lhs r.arity).nodes = (namedRhs r (localNames r)).nodes + 3 := by
  have hh := (local_accounted r).node_ledger
  rw [(local_no_propagation r).1, (local_no_propagation r).2, local_burn r] at hh
  omega

/-- K and W leave precisely the one resource agent needed at the free hole. -/
theorem local_resources (r : Rule) :
    ((namedRhs r (localNames r)).cells.filter (fun c => c.2 == Kind.dup)).length =
      (if r = .w then 1 else 0) ∧
    ((namedRhs r (localNames r)).cells.filter (fun c => c.2 == Kind.erase)).length =
      (if r = .k then 1 else 0) := by
  cases r <;> decide

/-- Agent count of a raw open syntax tree, excluding free holes. -/
def patternAgents : Pattern → Nat
  | .node => 1
  | .var _ => 0
  | .app f x => 1 + patternAgents f + patternAgents x

/-- The accumulator compiler creates exactly its syntactic agents. -/
theorem buildPattern_cells (p : Pattern) (out : Ix.Port) (next : Nat) :
    (buildPattern p out next).1.length = patternAgents p := by
  induction p generalizing out next with
  | node => rfl
  | var i => rfl
  | app f x ihf ihx =>
    simp only [buildPattern, List.length_cons, List.length_append, ihf, ihx, patternAgents]
    omega

/-- Closed binary syntax has twice as many agents as nodes, less one. -/
theorem termPattern_agents (t : Tm) : patternAgents (termPattern t) + 1 = 2 * size t := by
  induction t with
  | L => rfl
  | A f x ihf ihx => simp only [termPattern, patternAgents, size]; omega

/-- Raw compilation size counts application agents as well as producers. -/
theorem compile_agent_size (t : Tm) :
    (compilePattern (termPattern t) 0).cells.length + 1 = 2 * size t := by
  change (buildPattern (termPattern t) (.free 0) 0).1.length + 1 = _
  rw [buildPattern_cells]
  exact termPattern_agents t

/-- The [disp] LTC size law on raw syntax-compilation agent counts.
This is a numerical transfer, not an operational simulation theorem. -/
theorem compilation_size_law {s t : Tm} {n c d : Nat} (h : Run s t n c d) :
    2 * (c : Int) - 2 * (d : Int) = 6 * (n : Int) +
      ((compilePattern (termPattern t) 0).cells.length : Int) -
      ((compilePattern (termPattern s) 0).cells.length : Int) := by
  have hh := h.size_law
  have hs := compile_agent_size s
  have ht := compile_agent_size t
  omega

end TreeCalculus.Ltc.Interaction
