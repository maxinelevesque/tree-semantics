/-
# Certified finite graph traces and resource accounting

**`AccountedStep`** certifies a specific named W1 firing together with finite
agent and producer-node balances. **`AccountedRun.steps`** forgets the ledger
and yields an actual exact-length W1 run. **`AccountedRun.agent_ledger`** and
**`AccountedRun.node_ledger`** sum the local balances; **`size_law`** gives
the integer copy-minus-erase equation. These telescope the balance equations
that each `AccountedStep` carries as certificates: they are not derived from an
arbitrary W1 run, and the nine concrete local runs discharge every certificate
by `decide`. Distinct endpoint names make list
lengths actual agent counts. Copy/erase pulses count one node per resource
interaction; computational dispatch has the separately checked node burn.

The LTC V5 source precedent is [disp], `disp-ic.md` §3.1, disp commit
`26e2509` (Python prototypes only). The table and certificates are independent.

Not proved here. Deriving the balance fields of `AccountedStep` from the
firing itself (from `FireChecked`, distinct stores and the table's per-rule
counts), so that every W1 run is automatically accounted. Finite graph
certificates for every arbitrary W1 run, or
a resource trace on an arbitrary attached value region, are not constructed.
The concrete nine local traces inhabit this interface.
-/
import TreeCalculus.LtcNetCompile

namespace TreeCalculus.Ltc.Interaction

/-- Literal LTC nodes represented by one producer; consumers have weight zero. -/
def nodeWeight : Kind → Nat
  | .leaf | .stem | .fork => 1
  | _ => 0

/-- Non-resource node consumption: app/fork and both dispatch levels. -/
def burn (r : Ix.Rule signature) : Nat :=
  match r.left, r.right with
  | .dispatch, _ | .onLeaf, _ | .onStem, _ | .onFork, _ | .app, .fork => 1
  | _, _ => 0

/-- Each duplicator/producer interaction copies one literal node. -/
def copyPulse (r : Ix.Rule signature) : Nat :=
  match r.left with | .dup => 1 | _ => 0
/-- Each eraser/producer interaction drops one literal node. -/
def erasePulse (r : Ix.Rule signature) : Nat :=
  match r.left with | .erase => 1 | _ => 0

/-- Explicit per-pair agent change, in the integers. -/
def agentChange : Kind → Kind → Int
  | .app, _ | .dispatch, _ => -1
  | .onLeaf, .leaf | .erase, .leaf => -2
  | .onLeaf, .stem | .erase, .stem => -1
  | .onStem, .leaf | .onStem, .fork | .onFork, .stem | .dup, .stem => 1
  | .onFork, .fork | .dup, .fork => 2
  | _, _ => 0

/-- Each interaction removes two agents and inserts its specified RHS cells. -/
theorem rule_agent_change : ∀ r ∈ table,
    (r.rhs.kinds.length : Int) - 2 = agentChange r.left r.right := by decide

/-- The weighted table check: dispatch burns, copy creates, erase drops. -/
theorem rule_node_ledger : ∀ r ∈ table,
    nodeWeight r.left + nodeWeight r.right + copyPulse r =
      (r.rhs.kinds.map nodeWeight).sum + burn r + erasePulse r := by decide

/-- Exclude copying and erasure propagation from computational dispatch. -/
def computational (r : Ix.Rule signature) : Bool :=
  match r.left with | .dup | .erase => false | _ => true

/-- Detect a duplicator in a rule body without implicit kind equality. -/
def introducesDup (r : Ix.Rule signature) : Bool :=
  r.rhs.kinds.any fun k => match k with | .dup => true | _ => false

/-- Detect an eraser in a rule body without implicit kind equality. -/
def introducesErase (r : Ix.Rule signature) : Bool :=
  r.rhs.kinds.any fun k => match k with | .erase => true | _ => false

/-- Outside resource propagation, exactly W introduces a duplicator. -/
theorem only_w_introduces_dup :
    table.filter (fun r => computational r && introducesDup r) = [ruleW] := rfl

/-- Outside resource propagation, exactly K introduces an eraser. -/
theorem only_k_introduces_erase :
    table.filter (fun r => computational r && introducesErase r) = [ruleK] := rfl

/-- Number of literal nodes carried by the listed producer cells. -/
def Graph.nodes (g : Graph) : Nat := (g.cells.map (fun c => nodeWeight c.2)).sum

/-- A particular genuine firing, with checked counts on distinct finite stores. -/
structure AccountedStep (g h : Graph) (r : Ix.Rule signature) : Prop where
  event : ∃ a b, FireChecked g h r a b
  distinct : (g.cells.map Prod.fst).Nodup ∧ (h.cells.map Prod.fst).Nodup
  agents : g.cells.length + r.rhs.kinds.length = h.cells.length + 2
  nodes : g.nodes + copyPulse r = h.nodes + burn r + erasePulse r

/-- Forget finite balances to recover the genuine named graph step. -/
theorem AccountedStep.step {g h : Graph} {r : Ix.Rule signature}
    (hs : AccountedStep g h r) : Ix.Step table g.net h.net := by
  obtain ⟨a, b, hc⟩ := hs.event
  exact checked_step hc

/-- A trace retains its actual fired rule sequence and all finite certificates. -/
inductive AccountedRun : Graph → List (Ix.Rule signature) → Graph → Prop where
  | refl (g) : AccountedRun g [] g
  | step {g h k r rs} : AccountedStep g h r → AccountedRun h rs k →
      AccountedRun g (r :: rs) k

/-- A certified trace is an actual W1 run of exactly the listed length. -/
theorem AccountedRun.steps {g h : Graph} {rs : List (Ix.Rule signature)}
    (hr : AccountedRun g rs h) : Ix.Steps table g.net rs.length h.net := by
  induction hr with
  | refl g => exact .refl _
  | step hs ht ih => exact .step hs.step ih

/-- Created agents minus two removals per interaction is the endpoint change. -/
theorem AccountedRun.agent_ledger {g h : Graph} {rs : List (Ix.Rule signature)}
    (hr : AccountedRun g rs h) :
    g.cells.length + (rs.map (fun r => r.rhs.kinds.length)).sum =
      h.cells.length + 2 * rs.length := by
  induction hr with
  | refl g => simp
  | step hs ht ih =>
    have hh := hs.agents
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- Resource interactions account for copied/erased nodes; dispatch burns add. -/
theorem AccountedRun.node_ledger {g h : Graph} {rs : List (Ix.Rule signature)}
    (hr : AccountedRun g rs h) :
    g.nodes + (rs.map copyPulse).sum =
      h.nodes + (rs.map burn).sum + (rs.map erasePulse).sum := by
  induction hr with
  | refl g => simp
  | step hs ht ih =>
    have hh := hs.nodes
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Integer producer-node ledger for the same genuine interaction trace,
telescoping the per-step certificates (not a law about arbitrary W1 runs). -/
theorem AccountedRun.size_law {g h : Graph} {rs : List (Ix.Rule signature)}
    (hr : AccountedRun g rs h) :
    ((rs.map copyPulse).sum : Int) - ((rs.map erasePulse).sum : Int) =
      ((rs.map burn).sum : Int) + (h.nodes : Int) - (g.nodes : Int) := by
  have hh := hr.node_ledger
  omega

end TreeCalculus.Ltc.Interaction
