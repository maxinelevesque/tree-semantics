/-
# The eager table's agent and constructor increments

**`agent_increments`** and **`node_increments`** kernel-check all fifteen
entries in the declared `eagerTable` order. `nodeWeight` counts only L/S/F.
`copies`, `erases`, and `burns` count D interactions, E interactions, and
constructor-consuming dispatch interactions in an actual rule trace.
**`node_increment`** identifies each rule's constructor change as copying
minus erasure minus dispatch burn. Builds AL/AS preserve constructor count.

This gives the same accounting shape as `Tree.Rev.EvalT.ledger`:
input nodes plus copied volume equal result nodes plus erased volume plus
consumed nodes. Here volume means the actual number of D/E-constructor
interactions; the next module telescopes these into endpoint size laws.

Not proved here. These trace counts are not `Rev.Trace.cvol`, `evol` and
`burn` in general: `EvalT` skips the second S branch when the first returns a
K-tree, and the eager table does not (`IxTreeLedgerRev` gives an example). A
comparison needs a trace for strict `Tree.Eval`, a restricted fragment, or
correction terms; none is assumed or proved.
-/
import TreeCalculus.IxLedgerRun
import TreeCalculus.IxTreeTerms

namespace TreeCalculus.Ix.TC.Ledger

private instance : DecidableEq treeSig.Kind := inferInstanceAs (DecidableEq Kind)

/-- One for constructors and zero for administrative/consumer agents. -/
def nodeWeight (k : treeSig.Kind) : Int := if producer k then 1 else 0

/-- Actual number of constructor agents, as an integer. -/
noncomputable def nodeCount (N : Net treeSig) : Int := Ix.Ledger.count nodeWeight N

/-- All fifteen agent changes: AL,AS,AF,TL,TS,TF,SelL,SelS,SelF,DL,DS,DF,EL,ES,EF. -/
theorem agent_increments : eagerTable.map (Ix.Ledger.increment (fun _ => 1)) =
    [-1, -1, -1, -1, 2, -1, 0, 1, 2, 0, 1, 2, -2, -1, 0] := by decide

/-- Constructor changes in the same table order; D adds one, E removes one. -/
theorem node_increments : eagerTable.map (Ix.Ledger.increment nodeWeight) =
    [0, 0, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1] := by decide

/-- Number of occurrences of a particular rule in a labelled run. -/
def occurrences (r : Rule treeSig) (rs : List (Rule treeSig)) : Nat :=
  (rs.filter (fun s => decide (s = r))).length

def copyEvent (r : Rule treeSig) : Nat := match r.left with | .D => 1 | _ => 0
def eraseEvent (r : Rule treeSig) : Nat := match r.left with | .E => 1 | _ => 0

/-- AF and all T/Sel dispatches consume one constructor each; AL/AS build. -/
def burnEvent (r : Rule treeSig) : Nat :=
  match r.left, r.right with
  | .A, .F | .T, _ | .Sel, _ => 1
  | _, _ => 0

def copies (rs : List (Rule treeSig)) : Nat := (rs.map copyEvent).sum
def erases (rs : List (Rule treeSig)) : Nat := (rs.map eraseEvent).sum
def burns (rs : List (Rule treeSig)) : Nat := (rs.map burnEvent).sum

/-- A finite check identifies the constructor meaning of every table entry. -/
theorem node_increment {r : Rule treeSig} (hr : r ∈ eagerTable) :
    Ix.Ledger.increment nodeWeight r =
      (copyEvent r : Int) - (eraseEvent r : Int) - (burnEvent r : Int) := by
  have h : ∀ r ∈ eagerTable, Ix.Ledger.increment nodeWeight r =
      (copyEvent r : Int) - (eraseEvent r : Int) - (burnEvent r : Int) := by decide
  exact h r hr

/-- Specialize the general weighted run telescope to every compiled application. -/
theorem compile_count_law (w : treeSig.Kind → Int) {f x : Tree} {G : Net treeSig}
    {rs : List (Rule treeSig)} {l : Nat}
    (h : Ix.Ledger.Run eagerTable (compile f x) rs l G) :
    Ix.Ledger.count w G = Ix.Ledger.count w (compile f x) +
      (rs.map (Ix.Ledger.increment w)).sum :=
  h.count_law w eagerTable_wellFormed (compile_wf f x)

/-- Copy, erase, and consumed constructor counts telescope on actual runs. -/
theorem run_nodes {N G : Net treeSig} {rs : List (Rule treeSig)} {l : Nat}
    (hw : WF N) (h : Ix.Ledger.Run eagerTable N rs l G) :
    nodeCount N + (copies rs : Int) =
      nodeCount G + (erases rs : Int) + (burns rs : Int) := by
  induction h with
  | refl => simp [copies, erases, burns]
  | @step N G r a b rs l hr ha hb hj ho ht ih =>
    have hw' := (Step.fire hr ha hb hj ho).wf eagerTable_wellFormed hw
    have hc := Ix.Ledger.fire_count nodeWeight hw ha hb
      (ActivePair.ne hw.wiring ⟨by simp [ha], by simp [hb], hj⟩)
    have hi := node_increment hr
    have tail := ih hw'
    simp only [copies, erases, burns, List.map_cons, List.sum_cons,
      Int.natCast_add] at tail ⊢
    unfold nodeCount Ix.Ledger.increment at *
    omega

end TreeCalculus.Ix.TC.Ledger
