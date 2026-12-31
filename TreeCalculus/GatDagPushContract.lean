/-
# Compact graph admission: independent wire contract

The operational identity is the serialized graph and its root address. The
request names that root and supplies its exact stored invocation selector.
Seed programs, inputs and ordinary proof certificates occur only at seed nodes;
no expanded branching endpoint occurs in the admission data. The guard is a
parameter of the receiver and is repeated in the wire format for exact binding.

Not proved here. Persistent installation, checker replacement, proof search,
allocation and peak storage are not part of this finite closed-task contract.
The compiled admission program and its execution theorem are separate modules.
-/
import TreeCalculus.GatDag15GraphBridge
import TreeCalculus.GatDag15Lookup

namespace TreeCalculus
namespace Gat

/-- Retained evidence identifies an actual compact graph/root, not an expansion. -/
structure gdpGraph where
  nodes : List r15DagCallNode
  root : Nat
  deriving DecidableEq

/-- Each invocation is confined to the root and its stored input contract. -/
structure gdpRequest where
  root : Nat
  input : Tree
  deriving DecidableEq

def gdpCertificate (G : Tree) (g : gdpGraph) : Tree :=
  .fork G (.fork (r15DagIndex g.root) (r15DagCallCodeList g.nodes))

def gdpRequestCode (q : gdpRequest) : Tree := .fork (r15DagIndex q.root) q.input

def gdpWire (G : Tree) (g : gdpGraph) (q : gdpRequest) : Tree :=
  .fork (gdpCertificate G g) (gdpRequestCode q)

/-- Independent admission meaning. Both arms, every seed and the entire suffix
are covered by chronological validity; the selected node binds the request.
No validation algorithm, assumed safety field or expanded endpoint occurs here. -/
def gdpAccepted (P : GtiSch) (G raw : Tree) : Prop :=
  ∃ (g : gdpGraph) (q : gdpRequest) (node : r15DagCallNode),
    raw = gdpWire G g q ∧ r15DagGraphValidFrom P G 0 g.nodes ∧
    g.root = q.root ∧ r15DagLookup g.nodes g.root = some node ∧
    r15DagGraphInput node = q.input

/-- Admission success returns precisely this existing interpreter input.
The extra unary stem gives fuel root + 1 without copying an expanded program. -/
def gdpRouted (g : gdpGraph) : Tree :=
  r15DagInterpreterInput g.nodes (g.root + 1) g.root

theorem gdpWire_size (G : Tree) (g : gdpGraph) (q : gdpRequest) :
    (gdpWire G g q).size = G.size + (r15DagCallCodeList g.nodes).size +
      (g.root + 1) + (q.root + 1) + q.input.size + 4 := by
  simp only [gdpWire, gdpCertificate, gdpRequestCode, Tree.size, r15DagIndex_size]
  omega

theorem gdpAccepted_safe_path {P : GtiSch} {G raw : Tree}
    (h : gdpAccepted P G raw) :
    ∃ (g : gdpGraph) (q : gdpRequest) (seed : r15DagCall) (d l w : Nat),
      raw = gdpWire G g q ∧ g.root = q.root ∧
      r15DagGraphPath g.nodes g.root seed d l w ∧ d ≤ g.root + 1 ∧
      r15DagCallSafe G seed := by
  obtain ⟨g, q, node, hr, hv, hroot, hn, _⟩ := h
  obtain ⟨seed, d, l, w, hp, hd⟩ := r15DagGraph_path_exists hv g.root
    (r15DagLookup_range hn)
  exact ⟨g, q, seed, d, l, w, hr, hroot, hp, hd,
    r15DagGraphPath_terminal_safe hv hp⟩

theorem gdpAccepted_interpreter_total {P : GtiSch} {G raw : Tree}
    (h : gdpAccepted P G raw) :
    ∃ (g : gdpGraph) (q : gdpRequest) (r : Tree) (m : Nat),
      raw = gdpWire G g q ∧ g.root = q.root ∧
      Tree.EvalC r15DagInterpreterT (gdpRouted g) r m ∧ Tree.Eval G r Tree.tt := by
  obtain ⟨g, q, node, hr, hv, hroot, hn, _⟩ := h
  obtain ⟨r, m, he, hg⟩ := r15DagInterpreter_total
    ((r15DagGraph_validate_iff _ _ _ _).2 hv) g.root (r15DagLookup_range hn)
  exact ⟨g, q, r, m, hr, hroot, he, hg⟩

end Gat
end TreeCalculus
