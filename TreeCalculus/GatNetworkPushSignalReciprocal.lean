/-
# Reciprocal message-selected formation for independent private requests

A's request selects B's capability. B's actual returned state retains B's
independent pre-receive request; the reply revalidates it in B's new vocabulary
and sends it to select A's capability. Both returned states and actual
allowance predecessors are retained. Neither request is a code parameter.

The necessity claim is local to each explicit mailbox/controller boundary.
It does not quantify an unrestricted central controller allowed to inspect
both raw private states. Each receiver has its own full state and may know its
own request and all fixed public parameters; the other request is independent.
Not proved here: extra channels, timing observations, early private task
queries, unrestricted installation, physical linearity, scheduling beyond
this exchange, private-fact truth or external communication correspondence. Source UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushSignalReply

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

structure gnpSignalPeer where
  request : Bool
  certificate : Deriv
  history : List gnpRepeatEvidence

def gnpSignalPeerOld (p : gnpSignalPeer) : gnpRepeatData :=
  ⟨false, p.request, p.certificate, p.history⟩

def gnpSignalPeerCode (tokens : Nat) (p : gnpSignalPeer) : Tree :=
  gnpRepeatDataCode tokens (gnpSignalPeerOld p)

def gnpSignalPeerValid (p : gnpSignalPeer) : Prop := gnpRepeatInvariant (gnpSignalPeerOld p)

def gnpSignalPeerResult (p : gnpSignalPeer) (received : Bool) : gnpSignalData :=
  gnpSignalReceived p.request p.certificate p.history received

theorem gnpSignal_peer_result_valid (p : gnpSignalPeer) (received : Bool) (h : gnpSignalPeerValid p) :
    gnpSignalInvariant (gnpSignalPeerResult p received) :=
  gnpSignal_received_valid p.request received p.certificate p.history h.1 h.2

theorem gnpSignal_peer_receive (p : gnpSignalPeer) (n : Nat) (received : Bool) :
    ∃ c x,
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode (n + 1) p) (gnpSourcePair received))
        (gnpRepeatConfig false received (n + 1) (gnpRepeatReceivedD false received)
          ((false, p.request, p.certificate) :: p.history)) c ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (n + 1) p) (gnpSourcePair received))
        (gnpSignalDataCode n (gnpSignalPeerResult p received)) x := by
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec (gnpSignalPeerOld p) (n + 1) received
  obtain ⟨q, r, k, _, _, hs⟩ := gnpSignal_select_exec received n (gnpRepeatReceivedD false received)
    ((false, p.request, p.certificate) :: p.history) (gnpRepeat_received_checked false received)
  obtain ⟨j, hj⟩ := gnpSignal_ingress_exec received (r15NetCompose_cost hc hs)
  exact ⟨c, j + (c + (q + r + k + 23) + 2) + 13, hc, hj⟩

def gnpSignalRight : Tree :=
  gnpPairPrograms Tree.fstT
    (gfbComp gnpSignalIngress (gnpPairPrograms Tree.sndT (gfbComp (gnpRepeatEmit id) Tree.fstT)))

def gnpSignalLeft : Tree :=
  gnpPairPrograms
    (gfbComp gnpSignalIngress (gnpPairPrograms Tree.fstT (gfbComp gnpSignalReply Tree.sndT))) Tree.sndT

def gnpSignalReciprocal : Tree := gfbComp gnpSignalLeft gnpSignalRight

theorem gnpSignal_right_exec (a b : gnpSignalPeer) (m n : Nat)
    (ha : gnpSignalPeerValid a) (hb : gnpSignalPeerValid b) :
    ∃ e x,
      Tree.EvalC (gnpRepeatEmit id) (gnpSignalPeerCode (m + 1) a) (gnpSourcePair a.request) e ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (n + 1) b) (gnpSourcePair a.request))
        (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) x ∧
      Tree.EvalC gnpSignalRight (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b))
        (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) (e + x + 26) ∧
      gnpSignalInvariant (gnpSignalPeerResult b a.request) := by
  obtain ⟨e, he⟩ := gnpRepeat_emit_exec id (gnpSignalPeerOld a) (m + 1) ha
  obtain ⟨c, x, _, hx⟩ := gnpSignal_peer_receive b n a.request
  have hm := r15NetCompose_cost
    (Tree.gcFst (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b)) he
  have hp := gnpPairPrograms_exec
    (Tree.gcSnd (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b)) hm
  exact ⟨e, x, he, hx, (gnpPairPrograms_exec
    (Tree.gcFst (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b))
    (r15NetCompose_cost hp hx)).cast (by omega), gnpSignal_peer_result_valid b a.request hb⟩

/-- B reads its independent old request from B's actual returned state.
That old evidence is transported and checked at B's current presentation
before its emitted message becomes A's actual ingress input. -/
theorem gnpSignal_left_exec (a b : gnpSignalPeer) (m n : Nat)
    (ha : gnpSignalPeerValid a) (hb : gnpSignalPeerValid b) :
    ∃ e x,
      Tree.EvalC gnpSignalReply (gnpSignalDataCode n (gnpSignalPeerResult b a.request)) (gnpSourcePair b.request) e ∧
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (m + 1) a) (gnpSourcePair b.request))
        (gnpSignalDataCode m (gnpSignalPeerResult a b.request)) x ∧
      Tree.EvalC gnpSignalLeft
        (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request)))
        (.fork (gnpSignalDataCode m (gnpSignalPeerResult a b.request))
          (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) (e + x + 29) ∧
      gnpSignalInvariant (gnpSignalPeerResult a b.request) := by
  obtain ⟨u, v, e, _, _, he, _⟩ := gnpSignal_reply_exec a.request a.request b.request n
    (gnpSignalD a.request a.request (gnpRepeatReceivedD false a.request)) b.certificate
    (false, a.request, gnpRepeatReceivedD false a.request) b.history hb.1
  obtain ⟨c, x, _, hx⟩ := gnpSignal_peer_receive a m b.request
  have hm := r15NetCompose_cost
    (Tree.gcSnd (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) he
  have hp := gnpPairPrograms_exec
    (Tree.gcFst (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) hm
  exact ⟨e, x, he, hx, (gnpPairPrograms_exec (r15NetCompose_cost hp hx)
    (Tree.gcSnd (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request)))).cast (by omega),
    gnpSignal_peer_result_valid a b.request ha⟩

theorem gnpSignal_reciprocal_exec (a b : gnpSignalPeer) (m n : Nat)
    (ha : gnpSignalPeerValid a) (hb : gnpSignalPeerValid b) :
    ∃ u v,
      Tree.EvalC gnpSignalRight (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b))
        (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) u ∧
      Tree.EvalC gnpSignalLeft
        (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalDataCode n (gnpSignalPeerResult b a.request)))
        (.fork (gnpSignalDataCode m (gnpSignalPeerResult a b.request))
          (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) v ∧
      Tree.EvalC gnpSignalReciprocal (.fork (gnpSignalPeerCode (m + 1) a) (gnpSignalPeerCode (n + 1) b))
        (.fork (gnpSignalDataCode m (gnpSignalPeerResult a b.request))
          (gnpSignalDataCode n (gnpSignalPeerResult b a.request))) (u + v + 2) ∧
      gnpSignalInvariant (gnpSignalPeerResult a b.request) ∧ gnpSignalInvariant (gnpSignalPeerResult b a.request) := by
  obtain ⟨e1, x1, _, _, hr, hiB⟩ := gnpSignal_right_exec a b m n ha hb
  obtain ⟨e2, x2, _, _, hl, hiA⟩ := gnpSignal_left_exec a b m n ha hb
  exact ⟨e1 + x1 + 26, e2 + x2 + 29, hr, hl, r15NetCompose_cost hr hl, hiA, hiB⟩

theorem gnpSignal_reciprocal_accounting (a b : gnpSignalPeer) :
    (gnpSignalPeerResult a b.request).choice = b.request ∧
    (gnpSignalPeerResult b a.request).choice = a.request ∧
    (gnpSignalPeerResult a b.request).history.length = a.history.length + 2 ∧
    (gnpSignalPeerResult b a.request).history.length = b.history.length + 2 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

def gnpSignalInspectBoth : Tree :=
  gnpPairPrograms (gfbComp gnpSignalInspect Tree.fstT) (gfbComp gnpSignalInspect Tree.sndT)

theorem gnpSignal_inspect_both (s t : gnpSignalData) (m n : Nat)
    (hs : gnpSignalInvariant s) (ht : gnpSignalInvariant t) :
    ∃ k, Tree.EvalC gnpSignalInspectBoth (.fork (gnpSignalDataCode m s) (gnpSignalDataCode n t))
      (.fork (.fork (gnpAnswer s.bit) (gnpSignalPrivatePair s.choice))
        (.fork (gnpAnswer t.bit) (gnpSignalPrivatePair t.choice))) k := by
  obtain ⟨u1, v1, h1⟩ := gnpSignal_inspect_exec s m hs
  obtain ⟨u2, v2, h2⟩ := gnpSignal_inspect_exec t n ht
  exact ⟨_, gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gnpSignalDataCode m s) (gnpSignalDataCode n t)) h1)
    (r15NetCompose_cost (Tree.gcSnd (gnpSignalDataCode m s) (gnpSignalDataCode n t)) h2)⟩

def gnpSignalReciprocalObserved : Tree := gfbComp gnpSignalInspectBoth gnpSignalReciprocal

def gnpSignalPeerSeed (request : Bool) : gnpSignalPeer := ⟨request, gnpRepeatReceivedD false request, []⟩

theorem gnpSignal_peer_seed_valid (request : Bool) : gnpSignalPeerValid (gnpSignalPeerSeed request) :=
  gnpRepeat_seed_valid false request

def gnpSignalReciprocalAnswer (a b : Bool) : Tree := .fork (gnpSignalAnswer b) (gnpSignalAnswer a)

/-- One fixed same-run procedure realizes both independent remote requests,
using both actual returned checker/capability programs. -/
theorem gnpSignal_reciprocal_full (a b : Bool) (m n : Nat) :
    ∃ k w,
      Tree.EvalC gnpSignalReciprocal
        (.fork (gnpSignalPeerCode (m + 1) (gnpSignalPeerSeed a))
          (gnpSignalPeerCode (n + 1) (gnpSignalPeerSeed b)))
        (.fork (gnpSignalDataCode m (gnpSignalPeerResult (gnpSignalPeerSeed a) b))
          (gnpSignalDataCode n (gnpSignalPeerResult (gnpSignalPeerSeed b) a))) k ∧
      Tree.EvalC gnpSignalReciprocalObserved
        (.fork (gnpSignalPeerCode (m + 1) (gnpSignalPeerSeed a))
          (gnpSignalPeerCode (n + 1) (gnpSignalPeerSeed b)))
        (gnpSignalReciprocalAnswer a b) (k + w + 2) ∧
      gnpSignalInvariant (gnpSignalPeerResult (gnpSignalPeerSeed a) b) ∧
      gnpSignalInvariant (gnpSignalPeerResult (gnpSignalPeerSeed b) a) := by
  obtain ⟨u, v, _, _, hm, hiA, hiB⟩ := gnpSignal_reciprocal_exec (gnpSignalPeerSeed a) (gnpSignalPeerSeed b)
    m n (gnpSignal_peer_seed_valid a) (gnpSignal_peer_seed_valid b)
  obtain ⟨w, hw⟩ := gnpSignal_inspect_both _ _ m n hiA hiB
  exact ⟨u + v + 2, w, hm, r15NetCompose_cost hm hw, hiA, hiB⟩

theorem gnpSignal_reciprocal_nonconstant_left (b : Bool) :
    gnpSignalReciprocalAnswer false b ≠ gnpSignalReciprocalAnswer true b := by
  intro he
  have hh := congrArg (fun t => match t with | .fork _ r => r | _ => .leaf) he
  exact gnpSignal_answer_nonconstant hh

theorem gnpSignal_reciprocal_nonconstant_right (a : Bool) :
    gnpSignalReciprocalAnswer a false ≠ gnpSignalReciprocalAnswer a true := by
  intro he
  have hh := congrArg (fun t => match t with | .fork l _ => l | _ => .leaf) he
  exact gnpSignal_answer_nonconstant hh

/-- Applies at either local receiver boundary. The fixed parameters can
include that receiver's own request and sent-message history. They cannot
vary with the independent remote request being erased. For A the actual
right-stage output still contains exactly this unchanged local frame. -/
theorem gnpSignal_reciprocal_directional_necessity (parameters : Tree) (own : Bool) (policy : Tree) :
    ∃ remote, ¬ gnpSignalPolicySuccess policy (.fork parameters (gtBool own))
      (gnpSignalPeerCode 1 (gnpSignalPeerSeed own)) (fun _ => .leaf) remote :=
  gnpSignal_erasure_fails_somewhere policy (.fork parameters (gtBool own))
    (gnpSignalPeerCode 1 (gnpSignalPeerSeed own)) (fun _ => .leaf) rfl

end Gat
end TreeCalculus
