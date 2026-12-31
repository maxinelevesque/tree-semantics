/-
# N5 push D: communication necessity at the cuts of the recurrent paid session

Observer (explicit). At a receiver's round-j ingress the permitted policy
input is `gnpSignalAccess parameters receiver mailbox`:

* `parameters`: arbitrary FIXED public data (may include the receiver's own
  requests, the public schedule and anything not varying with the erased
  remote request);
* `receiver`: the receiver's COMPLETE actual local state at that cut, i.e.
  its installed code/checkers, current certificate, retained history and
  remaining allowance, exactly as produced by the session's earlier rounds;
* `mailbox`: the delivered message.

Excluded: timing (EvalC counts of the bit-dependent paid receiver are NOT
observable here; no constant-time claim is made), the remote peer's raw
state/code, extra channels, and any task query before provisioning.
`gfp_early_query_escape` shows that admitting such an early query defeats
the argument, so the restriction is material.

Indistinguishability. `gfp_fold_local` (Session) shows each peer's actual
state is a fold over its OWN start state, own requests and RECEIVED
requests only. Hence B's cut before round j is determined by B's accessible
history up to round j−1 and its own round-j request; it does not depend on
A's round-j request. With the round-j mailbox erased, B's entire accessible
input is identical in both worlds, so every fixed deterministic tree policy
fails in one world (`gfp_session_local_necessity`), while the actual paid
protocol serves both worlds at that same cut.

Scope: this is LOCAL ingress necessity at each round of the same protocol.
It is not a complete adaptive distributed theorem for a central controller
that may inspect both raw states; nor is it timing secrecy, authentication,
or randomized-policy necessity. New source; UNCOMPILED.
-/
import TreeCalculus.GatFormationPushSession

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The one-slot output grammar at any remaining allowance, plus an actual
accepting run of the requested private task on the returned checker. -/
def gfpServes (world : Bool) (output : Tree) : Prop :=
  (∃ (t : Nat) (s : gnpSignalData), output = gnpSignalDataCode t s) ∧
    ∃ k, Tree.EvalC (gnpSignalRequest world) output Tree.tt k

theorem gfp_serves_iff (t : Nat) (s : gnpSignalData) (world : Bool) :
    gfpServes world (gnpSignalDataCode t s) ↔ s.choice = world := by
  constructor
  · intro h
    exact (gnpSignal_request_iff s t world).1 h.2
  · intro h
    exact ⟨⟨t, s, rfl⟩, (gnpSignal_request_iff s t world).2 h⟩

theorem gfp_serves_incompatible (output : Tree) :
    ¬ (gfpServes false output ∧ gfpServes true output) := by
  rintro ⟨⟨⟨t, s, rfl⟩, h0⟩, ⟨_, h1⟩⟩
  have e0 := (gnpSignal_request_iff s t false).1 h0
  have e1 := (gnpSignal_request_iff s t true).1 h1
  have he : false = true := e0.symm.trans e1
  cases he

def gfpPolicySuccess (policy parameters receiver : Tree) (mailbox : Bool → Tree) (world : Bool) : Prop :=
  ∃ output k, Tree.EvalC policy (gnpSignalAccess parameters receiver (mailbox world)) output k ∧
    gfpServes world output

theorem gfp_erasure_no_both (policy parameters receiver : Tree) (mailbox : Bool → Tree)
    (he : mailbox false = mailbox true) :
    ¬ (gfpPolicySuccess policy parameters receiver mailbox false ∧
      gfpPolicySuccess policy parameters receiver mailbox true) := by
  rintro ⟨⟨out0, k0, h0, t0⟩, ⟨out1, k1, h1, t1⟩⟩
  rw [← he] at h1
  have ho : out0 = out1 := Tree.Eval.det h0.eval h1.eval
  subst out1
  exact gfp_serves_incompatible out0 ⟨t0, t1⟩

theorem gfp_erasure_fails (policy parameters receiver : Tree) (mailbox : Bool → Tree)
    (he : mailbox false = mailbox true) :
    ∃ world, ¬ gfpPolicySuccess policy parameters receiver mailbox world := by
  classical
  by_cases h0 : gfpPolicySuccess policy parameters receiver mailbox false
  · refine ⟨true, ?_⟩
    intro h1
    exact gfp_erasure_no_both policy parameters receiver mailbox he ⟨h0, h1⟩
  · exact ⟨false, h0⟩

/-- The actual controller at a base cut serves either request it receives. -/
theorem gfp_controller_serves (parameters : Tree) (q : gnpSignalPeer) (n : Nat) (world : Bool) :
    gfpPolicySuccess gnpSignalController parameters (gnpSignalPeerCode (n + 1) q) gnpSourcePair world := by
  obtain ⟨_, x, _, hx⟩ := gnpSignal_peer_receive q n world
  refine ⟨gnpSignalDataCode n (gnpSignalPeerResult q world), _,
    r15NetCompose_cost (Tree.gcSnd parameters (.fork (gnpSignalPeerCode (n + 1) q) (gnpSourcePair world))) hx,
    (gfp_serves_iff n _ world).2 rfl⟩

/-- B's actual local state at its round-(j+1) ingress after a session prefix,
given its own round-(j+1) request. A's round-(j+1) request is not an argument. -/
def gfpReceiverCut (s : gnpSignalData) (own : Bool) (n : Nat) : Tree :=
  gnpSignalPeerCode (n + 1) (gfpLoadPeer (gfpRetractPeer s) own)

/-- The cut is literally the state reached inside the session's actual round:
the same retract and load executions lead to it, and the actual reciprocal
then installs the received request there. -/
theorem gfp_cut_in_round (sA sB : gnpSignalData) (m n : Nat) (a b : Bool)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) :
    ∃ rB cB k,
      Tree.EvalC gfpRetract (gnpSignalDataCode (n + 1 + 1) sB) (gnpSignalPeerCode (n + 1) (gfpRetractPeer sB)) rB ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode (n + 1) (gfpRetractPeer sB)) (gnpSourcePair b))
        (gfpReceiverCut sB b n) cB ∧
      Tree.EvalC gfpRoundN
        (.fork (.fork (gnpSignalDataCode (m + 2) sA) (gnpSignalDataCode (n + 2) sB)) (gfpReq a b))
        (.fork (gnpSignalDataCode m (gfpAdvance sA a b)) (gnpSignalDataCode n (gfpAdvance sB b a))) k := by
  obtain ⟨_, rB, _, cB, _, _, hrB, _, hcB, _, _⟩ := gfp_round_core_exec sA sB m n a b hA hB
  obtain ⟨k, hk⟩ := gfp_roundN_exec sA sB m n a b hA hB
  exact ⟨rB, cB, k, hrB, hcB, hk⟩

/-- Local necessity for EVERY later round of the same paid session. The
positive side is the actual protocol component at the actual cut; the
negative side keeps that complete cut state and any fixed parameters,
erasing only the round's incoming request. -/
theorem gfp_session_local_necessity (pA pB : gnpSignalPeer) (a1 b1 : Bool)
    (rs : List (Bool × Bool)) (own : Bool) (n : Nat) (parameters : Tree) :
    (∀ world, gfpPolicySuccess gnpSignalController parameters
      (gfpReceiverCut (gfpSessionFinal pA pB a1 b1 rs).2 own n) gnpSourcePair world) ∧
    (∀ policy : Tree, ∃ world, ¬ gfpPolicySuccess policy parameters
      (gfpReceiverCut (gfpSessionFinal pA pB a1 b1 rs).2 own n) (fun _ => .leaf) world) := by
  constructor
  · intro world
    exact gfp_controller_serves parameters _ n world
  · intro policy
    exact gfp_erasure_fails policy parameters _ (fun _ => .leaf) rfl

/-- The cut is computed from B's accessible history alone: its start state,
own requests and received requests. -/
theorem gfp_cut_local (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool))
    (own : Bool) (n : Nat) :
    gfpReceiverCut (gfpSessionFinal pA pB a1 b1 rs).2 own n =
      gfpReceiverCut (gfpLocalFold (gfpFirstResult pB b1 a1) (rs.map (fun r => (r.2, r.1)))) own n := by
  unfold gfpSessionFinal
  rw [(gfp_fold_local rs (gfpFirstResult pA a1 b1) (gfpFirstResult pB b1 a1)).2]

/-- Two sessions that differ ONLY in A's private start state, A's own requests
and A's round-(j+1) request give B literally the same cut. -/
theorem gfp_cut_independent (pA pA' pB : gnpSignalPeer) (a1 b1 : Bool)
    (rs rs' : List (Bool × Bool)) (hB : rs.map (fun r => (r.2, r.1)) = rs'.map (fun r => (r.2, r.1)))
    (own : Bool) (n : Nat) :
    gfpReceiverCut (gfpSessionFinal pA pB a1 b1 rs).2 own n =
      gfpReceiverCut (gfpSessionFinal pA' pB a1 b1 rs').2 own n := by
  rw [gfp_cut_local, gfp_cut_local, hB]

/-- Timing/early-query boundary control: if the mailbox could carry the
private task label before provisioning, one fixed policy succeeds in both
worlds at the same cut. -/
theorem gfp_early_query_escape (parameters : Tree) (s : gnpSignalData) (own : Bool) (n : Nat)
    (world : Bool) :
    ∃ output k,
      Tree.EvalC gnpSignalWithEarlyQuery
        (gnpSignalAccess parameters (gfpReceiverCut s own n) (gtBool world)) output k ∧
      gfpServes world output := by
  obtain ⟨a, ha⟩ := gnpSignal_early_query_access parameters (gfpReceiverCut s own n) world
  obtain ⟨out, k, hk, ht⟩ := gfp_controller_serves parameters (gfpLoadPeer (gfpRetractPeer s) own) n world
  exact ⟨out, a + k + 2, r15NetCompose_cost ha hk, ht⟩

end Gat
end TreeCalculus
