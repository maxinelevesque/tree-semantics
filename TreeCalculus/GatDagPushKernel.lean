/-
# One fixed command kernel for stored requests and checked modifications

The kernel accepts `fork state command`. A stem command asks the stored
procedure a public query. A fork with leaf tag supplies a fresh compact update
certificate. Other commands retain the state. A reply is `fork next response`:
queries wrap their safe action in stem and leave the state unchanged; updates
return the actual checked installer state and an empty response. Installed
decision procedures therefore have no route around future admission.

Not proved here. The kernel is fixed, not a proposed checker replacement.
Finite mixed traces record actual kernel runs; no autonomous scheduler,
certificate search, infinite liveness or resource allowance is assumed.
-/
import TreeCalculus.GatDagPushPersistent

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def gdpPairResultsT (p q : Tree) : Tree :=
  .fork (.stem (gfbComp .leaf p)) q

theorem gdpPairResults_eval {p q input a b : Tree}
    (hp : Tree.Eval p input a) (hq : Tree.Eval q input b) :
    Tree.Eval (gdpPairResultsT p q) input (.fork a b) :=
  Tree.Eval.s (gfbComp_eval hp (Tree.Eval.leaf a)) hq (Tree.Eval.stem a b)

def gdpAnswerT : Tree :=
  gdpPairResultsT Tree.fstT (gfbComp .leaf gdpUseT)

def gdpInstallReplyT (Ax G d : Tree) : Tree :=
  gdpPairResultsT (gdpInstallT Ax G d) (.fork .leaf .leaf)

def gdpNoopT : Tree := gdpPairResultsT gtiI (.fork .leaf .leaf)

/-- Dispatch creates a literal call pair. It never runs arbitrary code taken
from an update candidate before the checked installer authorizes it. -/
def gdpDispatch (Ax G d : Tree) : Tree → Tree
  | .fork state (.stem query) => .fork gdpAnswerT (.fork state query)
  | .fork state (.fork .leaf candidate) =>
    .fork (gdpInstallReplyT Ax G d) (.fork state candidate)
  | .fork state _ => .fork gdpNoopT state
  | raw => .fork gdpNoopT raw

def gdpDispatchF (Ax G d : Tree) : Tree.FO :=
  .case (.var 0)
    (.fork (Tree.quoteFO gdpNoopT) (.var 0))
    (.fork (Tree.quoteFO gdpNoopT) (.var 1))
    (.case (.var 0)
      (.fork (Tree.quoteFO gdpNoopT) (.var 1))
      (.fork (Tree.quoteFO gdpAnswerT) (.fork (.var 2) (.var 0)))
      (.case (.var 1)
        (.fork (Tree.quoteFO (gdpInstallReplyT Ax G d)) (.fork (.var 3) (.var 0)))
        (.fork (Tree.quoteFO gdpNoopT) (.var 4))
        (.fork (Tree.quoteFO gdpNoopT) (.var 5))))

theorem gdpDispatch_run (Ax G d raw : Tree) :
    Tree.Run [gdpDispatchF Ax G d] [raw] (gdpDispatchF Ax G d) (gdpDispatch Ax G d raw) := by
  cases raw with
  | leaf =>
    unfold gdpDispatch gdpDispatchF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | stem _ =>
    unfold gdpDispatch gdpDispatchF
    repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
  | fork state command =>
    cases command with
    | leaf =>
      unfold gdpDispatch gdpDispatchF
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    | stem query =>
      unfold gdpDispatch gdpDispatchF
      repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav
    | fork tag candidate =>
      cases tag <;> unfold gdpDispatch gdpDispatchF <;>
        repeat first | exact Tree.quoteFO_run _ _ _ | gpw_nav

def gdpDispatchT (Ax G d : Tree) : Tree := Tree.fxEntry [gdpDispatchF Ax G d] 0

theorem gdpDispatch_eval (Ax G d raw : Tree) :
    Tree.Eval (gdpDispatchT Ax G d) raw (gdpDispatch Ax G d raw) := by
  obtain ⟨k, weight, hc⟩ := Tree.gcRunC_of_run (gdpDispatch_run Ax G d raw)
  exact (gcEntry_sim (show [gdpDispatchF Ax G d][0]? = some (gdpDispatchF Ax G d) from rfl) hc).eval

def gdpKernelT (Ax G d : Tree) : Tree := gfbComp gtlCall (gdpDispatchT Ax G d)

theorem gdpKernel_call {Ax G d raw B input result : Tree}
    (hd : gdpDispatch Ax G d raw = .fork B input) (he : Tree.Eval B input result) :
    Tree.Eval (gdpKernelT Ax G d) raw result := by
  have hdispatch := gdpDispatch_eval Ax G d raw
  rw [hd] at hdispatch
  exact gfbComp_eval hdispatch
    (Tree.Eval.s (Tree.fstT_eval B input) (Tree.sndT_eval B input) he)

theorem gdpKernel_ask {Ax G d state query action : Tree}
    (he : Tree.Eval gdpUseT (.fork state query) action) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state (.stem query)) (.fork state (.stem action)) :=
  gdpKernel_call rfl (gdpPairResults_eval (Tree.fstT_eval _ _)
    (gfbComp_eval he (Tree.Eval.leaf action)))

theorem gdpKernel_update {Ax G d state candidate next : Tree}
    (he : Tree.Eval (gdpInstallT Ax G d) (.fork state candidate) next) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state (.fork .leaf candidate)) (.fork next .leaf) :=
  gdpKernel_call rfl (gdpPairResults_eval he (Tree.Eval.k _ _))

theorem gdpKernel_leaf (Ax G d state : Tree) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state .leaf) (.fork state .leaf) :=
  gdpKernel_call rfl (gdpPairResults_eval (gtiI_run state).eval (Tree.Eval.k _ _))

theorem gdpKernel_bad_stem_tag (Ax G d state tag candidate : Tree) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state (.fork (.stem tag) candidate))
      (.fork state .leaf) :=
  gdpKernel_call rfl (gdpPairResults_eval (gtiI_run state).eval (Tree.Eval.k _ _))

theorem gdpKernel_bad_fork_tag (Ax G d state a b candidate : Tree) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state (.fork (.fork a b) candidate))
      (.fork state .leaf) :=
  gdpKernel_call rfl (gdpPairResults_eval (gtiI_run state).eval (Tree.Eval.k _ _))

def gdpResponseSafe (G response : Tree) : Prop :=
  response = .leaf ∨ ∃ action, response = .stem action ∧ Tree.Eval G action Tree.tt

/-- Every command from an invariant state terminates. Query code is used only
for the action; it cannot supply the next state or bypass checked admission. -/
theorem gdpKernel_total {P : GtiSch} {G d state : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt) (command : Tree) :
    ∃ reply, Tree.Eval (gdpKernelT P.Ax G d) (.fork state command) reply := by
  cases command with
  | leaf => exact ⟨_, gdpKernel_leaf _ _ _ _⟩
  | stem query =>
    obtain ⟨action, he, _⟩ := gdpRetained_commitment hs hd query
    exact ⟨_, gdpKernel_ask he⟩
  | fork tag candidate =>
    cases tag with
    | leaf => exact ⟨_, gdpKernel_update (gdpInstall_eval _ _ _ _ _)⟩
    | stem tag => exact ⟨_, gdpKernel_bad_stem_tag _ _ _ _ _ _⟩
    | fork a b => exact ⟨_, gdpKernel_bad_fork_tag _ _ _ _ _ _ _⟩

theorem gdpKernel_returned {P : GtiSch} {G d state command reply : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt)
    (he : Tree.Eval (gdpKernelT P.Ax G d) (.fork state command) reply) :
    ∃ next response, reply = .fork next response ∧ gdpRetained P G d next ∧
      gdpCommitment G next ∧ gdpResponseSafe G response := by
  have hc := gdpRetained_commitment hs hd
  cases command with
  | leaf => exact ⟨_, _, he.det (gdpKernel_leaf _ _ _ _), hs, hc, Or.inl rfl⟩
  | stem query =>
    obtain ⟨action, huse, hg⟩ := hc query
    exact ⟨_, _, he.det (gdpKernel_ask huse), hs, hc, Or.inr ⟨action, rfl, hg⟩⟩
  | fork tag candidate =>
    cases tag with
    | leaf =>
      have hi := gdpInstall_eval P.Ax G d state candidate
      have hr := gdpInstall_returned hs hd hi
      exact ⟨_, _, he.det (gdpKernel_update hi), hr.1, hr.2, Or.inl rfl⟩
    | stem tag =>
      exact ⟨_, _, he.det (gdpKernel_bad_stem_tag _ _ _ _ _ _), hs, hc, Or.inl rfl⟩
    | fork a b =>
      exact ⟨_, _, he.det (gdpKernel_bad_fork_tag _ _ _ _ _ _ _), hs, hc, Or.inl rfl⟩

theorem gdpKernel_total_counted {P : GtiSch} {G d state : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt) (command : Tree) :
    ∃ next response steps,
      Tree.EvalC (gdpKernelT P.Ax G d) (.fork state command) (.fork next response) steps ∧
      gdpRetained P G d next ∧ gdpCommitment G next ∧ gdpResponseSafe G response := by
  obtain ⟨reply, he⟩ := gdpKernel_total hs hd command
  obtain ⟨next, response, rfl, hn, hc, hr⟩ := gdpKernel_returned hs hd he
  obtain ⟨steps, hsteps⟩ := he.cost
  exact ⟨next, response, steps, hsteps, hn, hc, hr⟩

theorem gdpKernel_ask_returned {P : GtiSch} {G d state query reply : Tree}
    (hs : gdpRetained P G d state) (hd : Tree.Eval G d Tree.tt)
    (he : Tree.Eval (gdpKernelT P.Ax G d) (.fork state (.stem query)) reply) :
    ∃ action, reply = .fork state (.stem action) ∧
      Tree.Eval gdpUseT (.fork state query) action ∧ Tree.Eval G action Tree.tt := by
  obtain ⟨action, huse, hg⟩ := gdpRetained_commitment hs hd query
  exact ⟨action, he.det (gdpKernel_ask huse), huse, hg⟩

theorem gdpKernel_update_exact (Ax G d state candidate reply : Tree) :
    Tree.Eval (gdpKernelT Ax G d) (.fork state (.fork .leaf candidate)) reply ↔
      reply = .fork (gdpInstall Ax G d state candidate) .leaf := by
  have he := gdpKernel_update (gdpInstall_eval Ax G d state candidate)
  constructor
  · intro h; exact h.det he
  · rintro rfl; exact he

/-- A concrete finite protocol trace of actual kernel evaluations. This
relation has no correctness field or assumed transition-preservation axiom. -/
inductive gdpKernelTrace (Ax G d : Tree) : Tree → List Tree → Tree → List Tree → Prop where
  | nil (state : Tree) : gdpKernelTrace Ax G d state [] state []
  | step {state command next response final : Tree} {commands responses : List Tree} :
    Tree.Eval (gdpKernelT Ax G d) (.fork state command) (.fork next response) →
    gdpKernelTrace Ax G d next commands final responses →
    gdpKernelTrace Ax G d state (command :: commands) final (response :: responses)

/-- Arbitrary finite interleavings preserve the next-state invariant and all
query actions, including candidates selected after earlier observations. -/
theorem gdpKernelTrace_preserves {P : GtiSch} {G d state final : Tree}
    {commands responses : List Tree} (hd : Tree.Eval G d Tree.tt)
    (ht : gdpKernelTrace P.Ax G d state commands final responses) :
    gdpRetained P G d state → gdpRetained P G d final ∧ gdpCommitment G final ∧
      ∀ response ∈ responses, gdpResponseSafe G response := by
  induction ht with
  | nil state =>
    intro hs
    exact ⟨hs, gdpRetained_commitment hs hd, by intro response h; cases h⟩
  | step he _ ih =>
    intro hs
    obtain ⟨next, response, heq, hn, hc, hr⟩ := gdpKernel_returned hs hd he
    obtain ⟨rfl, rfl⟩ := Tree.fork.inj heq
    obtain ⟨hf, hcf, hrs⟩ := ih hn
    refine ⟨hf, hcf, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · simpa only [h] using hr
    · exact hrs a h

/-- Totality as well as safety for every supplied finite command list. The
existence of traces is obtained from actual kernel executions at each step. -/
theorem gdpKernelTrace_total {P : GtiSch} {G d : Tree} (hd : Tree.Eval G d Tree.tt)
    (commands : List Tree) :
    ∀ state, gdpRetained P G d state →
      ∃ final responses, gdpKernelTrace P.Ax G d state commands final responses ∧
        gdpRetained P G d final ∧ gdpCommitment G final ∧
          ∀ response ∈ responses, gdpResponseSafe G response := by
  induction commands with
  | nil =>
    intro state hs
    exact ⟨state, [], .nil _, hs, gdpRetained_commitment hs hd,
      by intro response h; cases h⟩
  | cons command commands ih =>
    intro state hs
    obtain ⟨next, response, steps, he, hn, hc, hr⟩ := gdpKernel_total_counted hs hd command
    obtain ⟨final, responses, ht, hf, hcf, hrs⟩ := ih next hn
    refine ⟨final, response :: responses, .step he.eval ht, hf, hcf, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · simpa only [h] using hr
    · exact hrs a h

end Gat
end TreeCalculus
