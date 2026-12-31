/-
# Validate the exact request, then execute it in compact form

`gdpAgent_total_safe` covers every raw tree. Acceptance is performed by the
compiled validator/routing program, whose independent contract checks all
nodes. Its output contains the exact validated graph/root with sufficient
fuel. Rejection returns the receiver's specified default. The seed-system
soundness and safety of that default are explicit hypotheses.

`gdpAgent_accept_counted` charges actual validation steps separately from
navigation and the selected seed's actual execution. It never replaces seed
execution by a constant, and never passes expanded endpoints to admission.

Not proved here. There is no persistent state transition or checker change,
no discovery algorithm, no validation polynomial in raw size, and no runtime
lower bound from expanded syntax. Allocation and peak storage are unmeasured.
-/
import TreeCalculus.GatDagPushCompile

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Triage on validation output: leaf rejects, stem executes its payload. -/
def gdpApply (d : Tree) : Tree := .fork (.fork d r15DagInterpreterT) .leaf

def gdpAgent (Ax G d : Tree) : Tree := gfbComp (gdpApply d) (gdpRouteT Ax G)

theorem gdpAgent_reject_counted {Ax G d raw : Tree}
    (h : gdpCheckB Ax G raw = false) :
    ∃ validationSteps,
      Tree.EvalC (gdpRouteT Ax G) raw .leaf validationSteps ∧
      Tree.EvalC (gdpAgent Ax G d) raw d (validationSteps + 3) := by
  obtain ⟨validationSteps, hv⟩ := gdpRoute_evalC Ax G raw
  rw [gdpRoute_reject h] at hv
  refine ⟨validationSteps, hv, ?_⟩
  exact (Tree.EvalC.s (Tree.EvalC.k (gdpApply d) raw) hv
    (Tree.EvalC.tleaf d r15DagInterpreterT .leaf)).cast (by omega)

theorem gdpAgent_reject {Ax G d raw : Tree} (h : gdpCheckB Ax G raw = false) :
    Tree.Eval (gdpAgent Ax G d) raw d := by
  obtain ⟨_, _, he⟩ := gdpAgent_reject_counted (d := d) h
  exact he.eval

theorem gdpAgent_exec {P : GtiSch} {G d : Tree} {g : gdpGraph} {q : gdpRequest}
    (h : gdpAccepted P G (gdpWire G g q)) {r : Tree}
    (he : Tree.Eval r15DagInterpreterT (gdpRouted g) r) :
    Tree.Eval (gdpAgent P.Ax G d) (gdpWire G g q) r := by
  have hv := gdpRoute_eval P.Ax G (gdpWire G g q)
  rw [gdpRoute_accept h] at hv
  exact gfbComp_eval hv (Tree.Eval.tstem he)

/-- Exact additive composition of paid validation, compact navigation and
the selected stored seed call. All counts concern these same actual trees. -/
theorem gdpAgent_accept_counted {P : GtiSch} {G d : Tree}
    {g : gdpGraph} {q : gdpRequest}
    (ha : gdpAccepted P G (gdpWire G g q))
    {seed : r15DagCall} {depth lookupWork expandedWrapper : Nat}
    (hp : r15DagGraphPath g.nodes g.root seed depth lookupWork expandedWrapper)
    (hf : depth ≤ g.root + 1) {r : Tree} {seedSteps : Nat}
    (hs : Tree.EvalC seed.1 seed.2 r seedSteps) :
    ∃ validationSteps executionSteps,
      Tree.EvalC (gdpRouteT P.Ax G) (gdpWire G g q) (.stem (gdpRouted g)) validationSteps ∧
      Tree.EvalC r15DagInterpreterT (gdpRouted g) r executionSteps ∧
      Tree.EvalC (gdpAgent P.Ax G d) (gdpWire G g q) r
        (validationSteps + executionSteps + 3) ∧
      executionSteps ≤ 500 * (100 * lookupWork + 500 * depth) + seedSteps + 31 := by
  obtain ⟨validationSteps, hv⟩ := gdpRoute_evalC P.Ax G (gdpWire G g q)
  rw [gdpRoute_accept ha] at hv
  obtain ⟨executionSteps, he, hbound⟩ := r15DagInterpreter_run hp hf hs
  refine ⟨validationSteps, executionSteps, hv, he, ?_, hbound⟩
  exact (Tree.EvalC.s (Tree.EvalC.k (gdpApply d) (gdpWire G g q)) hv
    (Tree.EvalC.tstem he)).cast (by omega)

/-- Admission or rejection is total on all raw inputs. P's sound seed system
supplies seed termination; strictly earlier references supply path termination. -/
theorem gdpAgent_total_safe (P : GtiSch) (G d raw : Tree)
    (hd : Tree.Eval G d Tree.tt) :
    ∃ r steps, Tree.EvalC (gdpAgent P.Ax G d) raw r steps ∧ Tree.Eval G r Tree.tt := by
  cases hc : gdpCheckB P.Ax G raw with
  | false =>
    obtain ⟨validationSteps, _, he⟩ := gdpAgent_reject_counted (d := d) hc
    exact ⟨d, validationSteps + 3, he, hd⟩
  | true =>
    have ha := (gdpCheckB_iff P G raw).1 hc
    obtain ⟨g, q, node, hr, hv, _, hn, _⟩ := ha
    obtain ⟨seed, depth, lookupWork, wrappers, hp, hf⟩ :=
      r15DagGraph_path_exists hv g.root (r15DagLookup_range hn)
    obtain ⟨r, hs, hg⟩ := r15DagGraphPath_terminal_safe hv hp
    obtain ⟨seedSteps, hseed⟩ := hs.cost
    have hac : gdpAccepted P G (gdpWire G g q) := hr ▸ (gdpCheckB_iff P G raw).1 hc
    obtain ⟨v, e, _, _, he, _⟩ := gdpAgent_accept_counted (d := d) hac hp hf hseed
    exact ⟨r, v + e + 3, hr.symm ▸ he, hg⟩

theorem gdpAgent_safe_all {P : GtiSch} {G d raw r : Tree}
    (hd : Tree.Eval G d Tree.tt) (h : Tree.Eval (gdpAgent P.Ax G d) raw r) :
    Tree.Eval G r Tree.tt := by
  obtain ⟨v, steps, he, hg⟩ := gdpAgent_total_safe P G d raw hd
  have hr := Tree.Eval.det h he.eval
  simpa only [hr] using hg

/-- Exact all-raw behavior. Successful execution concerns precisely the
canonical graph/root named in that raw wire, not a reconstructed expansion. -/
theorem gdpAgent_all_spec (P : GtiSch) (G d raw r : Tree) :
    Tree.Eval (gdpAgent P.Ax G d) raw r ↔
      (¬ gdpAccepted P G raw ∧ r = d) ∨
      ∃ (g : gdpGraph) (q : gdpRequest), raw = gdpWire G g q ∧
        gdpAccepted P G raw ∧ Tree.Eval r15DagInterpreterT (gdpRouted g) r := by
  constructor
  · intro h
    cases hc : gdpCheckB P.Ax G raw with
    | false =>
      refine Or.inl ⟨?_, Tree.Eval.det h (gdpAgent_reject (d := d) hc)⟩
      intro ha
      have hh := (gdpCheckB_iff P G raw).2 ha
      rw [hc] at hh
      cases hh
    | true =>
      have ha := (gdpCheckB_iff P G raw).1 hc
      obtain ⟨g, q, node, hr, hv, hroot, hn, hx⟩ := ha
      have hac : gdpAccepted P G (gdpWire G g q) := hr ▸ (gdpCheckB_iff P G raw).1 hc
      obtain ⟨route, hroute, happly⟩ := gfbComp_inv h
      have hvroute := gdpRoute_eval P.Ax G raw
      have hrouteout : gdpRoute P.Ax G raw = .stem (gdpRouted g) := by
        rw [hr, gdpRoute_accept hac]
      rw [hrouteout] at hvroute
      have eroute := Tree.Eval.det hroute hvroute
      rw [eroute] at happly
      cases happly with
      | tstem he => exact Or.inr ⟨g, q, hr, (gdpCheckB_iff P G raw).1 hc, he⟩
  · rintro (⟨ha, rfl⟩ | ⟨g, q, hr, ha, he⟩)
    · have hc : gdpCheckB P.Ax G raw = false := by
        cases hc : gdpCheckB P.Ax G raw with
        | false => rfl
        | true => exact False.elim (ha ((gdpCheckB_iff P G raw).1 hc))
      exact gdpAgent_reject hc
    · have hac : gdpAccepted P G (gdpWire G g q) := hr ▸ ha
      rw [hr]
      exact gdpAgent_exec hac he

end Gat
end TreeCalculus
