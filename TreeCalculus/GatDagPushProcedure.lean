/-
# A stored compact decision procedure with a fixed request contract

The state is ordinary tree data: executable procedure and retained compact
certificate. The procedure compares a future request with the certified key,
executes precisely the stored compact interpreter input on equality, and
returns the receiver's default otherwise. It does not recheck evidence on
each use. The independently stated commitment concerns actual execution of
the state-use program on every request; no configuration has a proof field.

Not proved here. Request confinement is deliberate: this is not a procedure
for arbitrary new roots or inputs. The fixed admission kernel and default are
not replaceable. No claim concerns proof search, allocation or peak storage.
-/
import TreeCalculus.GatDagPushFamily

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-! Equality has its own one-function program; the installed procedure does
not contain another copy of the proof-checking program. -/

theorem gdpEqOnly_run : ∀ a b : Tree,
    Tree.Run [gtEqF] [.fork a b] gtEqF (gtBool (decide (a = b)))
  | .leaf, .leaf => by repeat gt_step
  | .leaf, .stem _ => by repeat gt_step
  | .leaf, .fork _ _ => by repeat gt_step
  | .stem _, .leaf => by repeat gt_step
  | .stem a, .stem b => by
    have ih := gdpEqOnly_run a b
    simp only [Tree.stem.injEq]
    repeat gt_step
  | .stem _, .fork _ _ => by repeat gt_step
  | .fork _ _, .leaf => by repeat gt_step
  | .fork _ _, .stem _ => by repeat gt_step
  | .fork a₁ a₂, .fork b₁ b₂ => by
    have ih1 := gdpEqOnly_run a₁ b₁
    have ih2 := gdpEqOnly_run a₂ b₂
    have he : decide (Tree.fork a₁ a₂ = Tree.fork b₁ b₂) =
        (decide (a₁ = b₁) && decide (a₂ = b₂)) := by
      simp only [Tree.fork.injEq, Bool.decide_and]
    rw [he]
    repeat gt_step

def gdpEqOnlyT : Tree := Tree.fxEntry [gtEqF] 0

theorem gdpEqOnly_eval (a b : Tree) :
    Tree.Eval gdpEqOnlyT (.fork a b) (gtBool (decide (a = b))) := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpEqOnly_run a b)
  exact (gcEntry_sim (show [gtEqF][0]? = some gtEqF from rfl) hc).eval

def gdpKeyPairT (key : Tree) : Tree :=
  .fork (.stem (.fork .leaf (.stem key))) gtiI

theorem gdpKeyPair_eval (key query : Tree) :
    Tree.Eval (gdpKeyPairT key) query (.fork key query) :=
  Tree.Eval.s (Tree.Eval.k _ _) (gtiI_run query).eval (Tree.Eval.stem _ _)

def gdpMatchT (key : Tree) : Tree := gfbComp gdpEqOnlyT (gdpKeyPairT key)

theorem gdpMatch_eval (key query : Tree) :
    Tree.Eval (gdpMatchT key) query (gtBool (decide (key = query))) :=
  gfbComp_eval (gdpKeyPair_eval key query) (gdpEqOnly_eval key query)

/-- The stored payload is the compact graph/root/fuel object, never an
expanded endpoint. Public query bytes are not substituted into that object. -/
def gdpStoredCallT (payload : Tree) : Tree :=
  gfbComp r15DagInterpreterT (.fork .leaf payload)

theorem gdpStoredCall_iff (payload query result : Tree) :
    Tree.Eval (gdpStoredCallT payload) query result ↔
      Tree.Eval r15DagInterpreterT payload result := by
  constructor
  · intro h
    obtain ⟨x, hx, hr⟩ := gfbComp_inv h
    cases hx
    exact hr
  · intro h
    exact gfbComp_eval (Tree.Eval.k _ _) h

def gdpDecisionSelectT (d key payload : Tree) : Tree :=
  gfbComp (r15DagSelect (gdpStoredCallT payload) (.fork .leaf d)) (gdpMatchT key)

def gdpDecisionT (d key payload : Tree) : Tree :=
  .fork (.stem (gdpDecisionSelectT d key payload)) gtiI

def gdpDecisionChoice (d key payload query : Tree) : Tree :=
  if key = query then gdpStoredCallT payload else .fork .leaf d

theorem gdpDecisionSelect_eval (d key payload query : Tree) :
    Tree.Eval (gdpDecisionSelectT d key payload) query
      (gdpDecisionChoice d key payload query) := by
  have hm := gdpMatch_eval key query
  by_cases h : key = query
  · have hb : decide (key = query) = true := decide_eq_true h
    rw [hb] at hm
    simp only [gdpDecisionChoice, ite_eq_left h]
    exact gfbComp_eval hm (r15DagSelect_tt _ _).eval
  · have hb : decide (key = query) = false := decide_eq_false h
    rw [hb] at hm
    simp only [gdpDecisionChoice, ite_eq_right h]
    exact gfbComp_eval hm (r15DagSelect_ff _ _).eval

theorem gdpDecision_choice_iff (d key payload query result : Tree) :
    Tree.Eval (gdpDecisionT d key payload) query result ↔
      Tree.Eval (gdpDecisionChoice d key payload query) query result := by
  constructor
  · intro h
    cases h with
    | s hs hi hr =>
      have es := hs.det (gdpDecisionSelect_eval d key payload query)
      have ei := hi.det (gtiI_run query).eval
      simpa only [es, ei] using hr
  · intro h
    exact Tree.Eval.s (gdpDecisionSelect_eval d key payload query) (gtiI_run query).eval h

/-- Exact semantics, also when the matching compact interpreter call would
not terminate. No default is silently substituted on interpreter divergence. -/
theorem gdpDecision_all_spec (d key payload query result : Tree) :
    Tree.Eval (gdpDecisionT d key payload) query result ↔
      (key = query ∧ Tree.Eval r15DagInterpreterT payload result) ∨
        (key ≠ query ∧ result = d) := by
  constructor
  · intro he
    have hc := (gdpDecision_choice_iff d key payload query result).1 he
    by_cases h : key = query
    · rw [gdpDecisionChoice, ite_eq_left h] at hc
      exact Or.inl ⟨h, (gdpStoredCall_iff payload query result).1 hc⟩
    · rw [gdpDecisionChoice, ite_eq_right h] at hc
      cases hc
      exact Or.inr ⟨h, rfl⟩
  · rintro (⟨h, hi⟩ | ⟨h, hr⟩)
    · apply (gdpDecision_choice_iff d key payload query result).2
      rw [gdpDecisionChoice, ite_eq_left h]
      exact (gdpStoredCall_iff payload query result).2 hi
    · rw [hr]
      apply (gdpDecision_choice_iff d key payload query d).2
      rw [gdpDecisionChoice, ite_eq_right h]
      exact Tree.Eval.k _ _

theorem gdpDecision_match {d key payload result : Tree}
    (h : Tree.Eval r15DagInterpreterT payload result) :
    Tree.Eval (gdpDecisionT d key payload) key result :=
  (gdpDecision_all_spec d key payload key result).2 (Or.inl ⟨rfl, h⟩)

theorem gdpDecision_default {d key payload query : Tree} (h : key ≠ query) :
    Tree.Eval (gdpDecisionT d key payload) query d :=
  (gdpDecision_all_spec d key payload query d).2 (Or.inr ⟨h, rfl⟩)

/-- The serialized state has exactly executable code and retained evidence. -/
def gdpStoredState (G d : Tree) (g : gdpGraph) (q : gdpRequest) : Tree :=
  .fork (gdpDecisionT d (gdpRequestCode q) (gdpRouted g)) (gdpWire G g q)

/-- Fixed state-use program. It obtains the procedure from the actual state,
then applies it to the public query. Evidence is retained, not executed. -/
def gdpUseT : Tree :=
  .fork (.stem (gfbComp Tree.fstT Tree.fstT)) Tree.sndT

theorem gdpUse_iff (procedure evidence query result : Tree) :
    Tree.Eval gdpUseT (.fork (.fork procedure evidence) query) result ↔
      Tree.Eval procedure query result := by
  have hp : Tree.Eval (gfbComp Tree.fstT Tree.fstT)
      (.fork (.fork procedure evidence) query) procedure :=
    gfbComp_eval (Tree.fstT_eval _ _) (Tree.fstT_eval _ _)
  have hq := Tree.sndT_eval (.fork procedure evidence) query
  constructor
  · intro h
    cases h with
    | s h₁ h₂ h₃ =>
      have e₁ := h₁.det hp
      have e₂ := h₂.det hq
      simpa only [e₁, e₂] using h₃
  · intro h
    exact Tree.Eval.s hp hq h

/-- Independently fixed commitment: every public request terminates with an
action accepted by G. This definition mentions no installer or certificate. -/
def gdpCommitment (G state : Tree) : Prop :=
  ∀ query, ∃ result,
    Tree.Eval gdpUseT (.fork state query) result ∧ Tree.Eval G result Tree.tt

/-- A representation/evidence invariant, not a field of the stored object.
Actual checked installation will establish it from raw candidate bytes. -/
def gdpRetained (P : GtiSch) (G d state : Tree) : Prop :=
  ∃ (g : gdpGraph) (q : gdpRequest),
    state = gdpStoredState G d g q ∧ gdpAccepted P G (gdpWire G g q)

theorem gdpStored_commitment {P : GtiSch} {G d : Tree} {g : gdpGraph} {q : gdpRequest}
    (ha : gdpAccepted P G (gdpWire G g q)) (hd : Tree.Eval G d Tree.tt) :
    gdpCommitment G (gdpStoredState G d g q) := by
  obtain ⟨r, steps, he, hg⟩ := gdpAgent_total_safe P G d (gdpWire G g q) hd
  have hi : Tree.Eval r15DagInterpreterT (gdpRouted g) r := by
    have hv := gdpRoute_eval P.Ax G (gdpWire G g q)
    rw [gdpRoute_accept ha] at hv
    obtain ⟨v, hv', happly⟩ := gfbComp_inv he.eval
    have ev := hv'.det hv
    rw [ev] at happly
    cases happly with
    | tstem h => exact h
  intro query
  by_cases hq : gdpRequestCode q = query
  · refine ⟨r, ?_, hg⟩
    apply (gdpUse_iff _ _ _ _).2
    rw [← hq]
    exact gdpDecision_match hi
  · exact ⟨d, (gdpUse_iff _ _ _ _).2 (gdpDecision_default hq), hd⟩

theorem gdpRetained_commitment {P : GtiSch} {G d state : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt) :
    gdpCommitment G state := by
  obtain ⟨g, q, rfl, ha⟩ := hs
  exact gdpStored_commitment ha hd

theorem gdpCommitment_safe_all {G state query result : Tree}
    (hc : gdpCommitment G state)
    (he : Tree.Eval gdpUseT (.fork state query) result) : Tree.Eval G result Tree.tt := by
  obtain ⟨r, hr, hg⟩ := hc query
  have er := he.det hr
  simpa only [er] using hg

/-! The installed code remains linear in its compact key/payload. -/

theorem gdpDecision_size (d key payload : Tree) :
    (gdpDecisionT d key payload).size = payload.size + key.size + 2 * d.size +
      gdpEqOnlyT.size + r15DagInterpreterT.size + 2 * gtiI.size + 33 := by
  simp only [gdpDecisionT, gdpDecisionSelectT, gdpStoredCallT, gdpMatchT,
    gdpKeyPairT, gfbComp, r15DagSelect, Tree.size]
  omega

theorem gdpStored_size (G d : Tree) (g : gdpGraph) (q : gdpRequest)
    (hq : g.root = q.root) :
    (gdpStoredState G d g q).size ≤ 3 * (gdpWire G g q).size + 2 * d.size +
      gdpEqOnlyT.size + r15DagInterpreterT.size + 2 * gtiI.size + 34 := by
  have hG := gdpTree_size_positive G
  have hx := gdpTree_size_positive q.input
  simp only [gdpStoredState, Tree.size, gdpDecision_size, gdpRouted,
    r15DagInterpreterInput, r15DagIndex_size, gdpRequestCode, gdpWire_size]
  omega

theorem gdpStored_family_polynomial (d : Tree) (b : Bool) (n : Nat) :
    (gdpStoredState r15DagGoal d (gdpFamilyGraph b n) (gdpFamilyRequest b n)).size ≤
      3 * (n * n + 16 * n + gdpFamilyWireConstant) + 2 * d.size +
        gdpEqOnlyT.size + r15DagInterpreterT.size + 2 * gtiI.size + 34 := by
  have hs := gdpStored_size r15DagGoal d (gdpFamilyGraph b n) (gdpFamilyRequest b n) rfl
  have hw := Nat.mul_le_mul_left 3 (gdpFamily_wire_polynomial b n)
  change 3 * (gdpWire r15DagGoal (gdpFamilyGraph b n) (gdpFamilyRequest b n)).size ≤ _ at hw
  omega

end Gat
end TreeCalculus
