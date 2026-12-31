/-
# Preservation by actual returned states and finite checked updates

The invariant is derived from whole-graph admission and correspondence to the
literal code returned by the compiled installer. Initial state may be produced
by that same installer from arbitrary placeholder bytes. Subsequent updates
and requests use the actual returned state, with a fixed external admission
kernel. Old retained evidence can be reused for its exact key/payload under
that same kernel; changing a certificate or procedure requires fresh checking.

Not proved here. There is no replacement of the kernel or transport to a
different guard, no incremental recertification algorithm, and no assertion
of liveness, infinite resource adequacy or a polynomial over update histories.
The state retains the current certificate, not an unbounded evidence archive.
-/
import TreeCalculus.GatDagPushInstall

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- All-raw, exact installation contract. Success stores only the generated
procedure and its identical checked wire; failure retains every old byte. -/
theorem gdpInstall_exact_spec (P : GtiSch) (G d old candidate out : Tree) :
    Tree.Eval (gdpInstallT P.Ax G d) (.fork old candidate) out ↔
      (¬ gdpAccepted P G candidate ∧ out = old) ∨
      ∃ (g : gdpGraph) (q : gdpRequest),
        candidate = gdpWire G g q ∧ gdpAccepted P G candidate ∧
          out = gdpStoredState G d g q := by
  constructor
  · intro he
    cases hc : gdpCheckB P.Ax G candidate with
    | false =>
      refine Or.inl ⟨?_, he.det (gdpInstall_reject hc)⟩
      intro ha
      have ht := (gdpCheckB_iff P G candidate).2 ha
      rw [hc] at ht
      cases ht
    | true =>
      have ha := (gdpCheckB_iff P G candidate).1 hc
      have hcanonical := ha
      obtain ⟨g, q, node, hr, _⟩ := hcanonical
      have hac : gdpAccepted P G (gdpWire G g q) := hr ▸ ha
      have hi := gdpInstall_accept (d := d) (old := old) hac
      rw [← hr] at hi
      exact Or.inr ⟨g, q, hr, ha, he.det hi⟩
  · rintro (⟨ha, rfl⟩ | ⟨g, q, hr, ha, rfl⟩)
    · have hc : gdpCheckB P.Ax G candidate = false := by
        cases hc : gdpCheckB P.Ax G candidate with
        | false => rfl
        | true => exact False.elim (ha ((gdpCheckB_iff P G candidate).1 hc))
      exact gdpInstall_reject hc
    · have hac : gdpAccepted P G (gdpWire G g q) := hr ▸ ha
      rw [hr]
      exact gdpInstall_accept hac

theorem gdpInstall_retained {P : GtiSch} {G d old : Tree}
    (hs : gdpRetained P G d old) (candidate : Tree) :
    gdpRetained P G d (gdpInstall P.Ax G d old candidate) := by
  cases hc : gdpCheckB P.Ax G candidate with
  | false => simpa only [gdpInstall, hc, Bool.false_eq_true, ite_false] using hs
  | true =>
    have ha := (gdpCheckB_iff P G candidate).1 hc
    have hcanonical := ha
    obtain ⟨g, q, node, hr, _⟩ := hcanonical
    simp only [gdpInstall, hc, ite_true]
    rw [hr, gdpPack_wire]
    exact ⟨g, q, rfl, hr ▸ ha⟩

/-- The preservation statement concerns the actual returned state, not a
configuration carrying an assumed correctness field. -/
theorem gdpInstall_returned {P : GtiSch} {G d old candidate out : Tree}
    (hs : gdpRetained P G d old) (hd : Tree.Eval G d Tree.tt)
    (he : Tree.Eval (gdpInstallT P.Ax G d) (.fork old candidate) out) :
    gdpRetained P G d out ∧ gdpCommitment G out := by
  have hout := (gdpInstall_all_spec P.Ax G d old candidate out).1 he
  have hs' := hout.symm ▸ gdpInstall_retained hs candidate
  exact ⟨hs', gdpRetained_commitment hs' hd⟩

/-- Accepted installation creates an invariant state from arbitrary old
bytes. Bootstrapping therefore requires no postulated correct configuration. -/
theorem gdpInstall_from_any {P : GtiSch} {G d candidate : Tree}
    (ha : gdpAccepted P G candidate) (hd : Tree.Eval G d Tree.tt) (old : Tree) :
    ∃ out steps,
      Tree.EvalC (gdpInstallT P.Ax G d) (.fork old candidate) out steps ∧
      gdpRetained P G d out ∧ gdpCommitment G out := by
  obtain ⟨steps, he⟩ := gdpInstall_evalC P.Ax G d old candidate
  have hc := (gdpCheckB_iff P G candidate).2 ha
  have hcanonical := ha
  obtain ⟨g, q, node, hr, _⟩ := hcanonical
  have hout : gdpInstall P.Ax G d old candidate = gdpStoredState G d g q := by
    simp only [gdpInstall, hc, ite_true]
    rw [hr, gdpPack_wire]
  have hs : gdpRetained P G d (gdpInstall P.Ax G d old candidate) :=
    ⟨g, q, hout, hr ▸ ha⟩
  exact ⟨_, steps, he, hs, gdpRetained_commitment hs hd⟩

/-- The next public request executes from the returned bytes and is paid by
an actual finite EvalC run. Neither its action nor its step count is assumed. -/
theorem gdpNext_after_install {P : GtiSch} {G d old candidate out : Tree}
    (hs : gdpRetained P G d old) (hd : Tree.Eval G d Tree.tt)
    (he : Tree.Eval (gdpInstallT P.Ax G d) (.fork old candidate) out) (query : Tree) :
    ∃ result steps,
      Tree.EvalC gdpUseT (.fork out query) result steps ∧ Tree.Eval G result Tree.tt := by
  obtain ⟨result, hrun, hg⟩ := (gdpInstall_returned hs hd he).2 query
  obtain ⟨steps, hc⟩ := hrun.cost
  exact ⟨result, steps, hc, hg⟩

theorem gdpUpdates_retained {P : GtiSch} {G d : Tree} (history : Tree) :
    ∀ state, gdpRetained P G d state →
      gdpRetained P G d (gdpUpdates P.Ax G d state history) := by
  induction history with
  | leaf => intro state hs; exact hs
  | stem _ _ => intro state hs; exact hs
  | fork candidate rest _ ih =>
    intro state hs
    exact ih _ (gdpInstall_retained hs candidate)

/-- Every raw finite history runs through the actual compiled loop. Both
successful and rejected candidates, and malformed stopping suffixes, occur
inside this universal theorem. -/
theorem gdpUpdates_returned {P : GtiSch} {G d state history out : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt)
    (he : Tree.Eval (gdpUpdatesT P.Ax G d) (.fork state history) out) :
    gdpRetained P G d out ∧ gdpCommitment G out := by
  have hout := (gdpUpdates_all_spec P.Ax G d state history out).1 he
  have hs' := hout.symm ▸ gdpUpdates_retained history state hs
  exact ⟨hs', gdpRetained_commitment hs' hd⟩

theorem gdpUpdates_total_safe {P : GtiSch} {G d state : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt) (history : Tree) :
    ∃ out steps, Tree.EvalC (gdpUpdatesT P.Ax G d) (.fork state history) out steps ∧
      gdpRetained P G d out ∧ gdpCommitment G out := by
  obtain ⟨steps, he⟩ := gdpUpdates_evalC P.Ax G d state history
  exact ⟨_, steps, he, gdpUpdates_returned hs hd he.eval⟩

def gdpHistoryCode : List Tree → Tree
  | [] => .leaf
  | candidate :: rest => .fork candidate (gdpHistoryCode rest)

/-- Every prefix is itself run by the compiled update loop. Updates may have
been chosen after earlier observations: no independence restriction is placed
on the finite list of raw candidate bytes. -/
theorem gdpEvery_prefix {P : GtiSch} {G d state : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt)
    (candidates : List Tree) (k : Nat) :
    ∃ out steps, Tree.EvalC (gdpUpdatesT P.Ax G d)
      (.fork state (gdpHistoryCode (candidates.take k))) out steps ∧
      gdpRetained P G d out ∧ gdpCommitment G out :=
  gdpUpdates_total_safe hs hd _

/-- Later suffixes continue from the actual earlier result, using exactly the
same kernel. This is not a reset to a separately assumed correct state. -/
theorem gdpUpdates_append (Ax G d state : Tree) (xs ys : List Tree) :
    gdpUpdates Ax G d state (gdpHistoryCode (xs ++ ys)) =
      gdpUpdates Ax G d (gdpUpdates Ax G d state (gdpHistoryCode xs))
        (gdpHistoryCode ys) := by
  induction xs generalizing state with
  | nil => rfl
  | cons candidate rest ih =>
    simp only [List.cons_append, gdpHistoryCode, gdpUpdates]
    exact ih _

/-! Exact scope of old-evidence reuse. -/

theorem gdpStored_reuse_spec (G d : Tree) (g : gdpGraph) (q : gdpRequest)
    (query result : Tree) :
    Tree.Eval gdpUseT (.fork (gdpStoredState G d g q) query) result ↔
      (gdpRequestCode q = query ∧ Tree.Eval r15DagInterpreterT (gdpRouted g) result) ∨
        (gdpRequestCode q ≠ query ∧ result = d) := by
  change Tree.Eval gdpUseT
    (.fork (.fork (gdpDecisionT d (gdpRequestCode q) (gdpRouted g)) (gdpWire G g q)) query)
      result ↔ _
  rw [gdpUse_iff, gdpDecision_all_spec]

/-- Equality of the actual axiom-checking tree is sufficient transport between
two sound descriptions of the *same* admission kernel. No unchecked transport
to a different checker or guard is claimed. -/
theorem gdpAccepted_same_kernel (P Q : GtiSch) (G raw : Tree) (hAx : P.Ax = Q.Ax) :
    gdpAccepted P G raw ↔ gdpAccepted Q G raw := by
  rw [← gdpCheckB_iff P G raw, ← gdpCheckB_iff Q G raw, hAx]

theorem gdpRetained_same_kernel {P Q : GtiSch} {G d state : Tree}
    (hAx : P.Ax = Q.Ax) (hs : gdpRetained P G d state) : gdpRetained Q G d state := by
  obtain ⟨g, q, he, ha⟩ := hs
  exact ⟨g, q, he, (gdpAccepted_same_kernel P Q G _ hAx).1 ha⟩

/-- A rejected candidate leaves the exact old evidence and procedure reusable;
the conclusion is byte equality, not merely preservation of safety. -/
theorem gdpRejected_keeps_evidence {P : GtiSch} {G d old candidate out : Tree}
    (hc : ¬ gdpAccepted P G candidate)
    (he : Tree.Eval (gdpInstallT P.Ax G d) (.fork old candidate) out) : out = old := by
  cases hb : gdpCheckB P.Ax G candidate with
  | false => exact he.det (gdpInstall_reject hb)
  | true => exact False.elim (hc ((gdpCheckB_iff P G candidate).1 hb))

end Gat
end TreeCalculus
