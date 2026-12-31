/-
# Actual formation succeeds; erasing its only pre-installation signal cannot

The receiver is a one-shot provisioning service. It has its entire own state,
including installed code, proof, history and allowance, and arbitrary fixed
policy parameters. Its mailbox is the only input that varies with the remote
task before it spends the one installation allowance. Its policy code is the
same in the compared worlds. A task query arrives only after provisioning.
No raw sender state/code, external clock or hidden copy of the erased payload
is a policy argument. Timing is NOT an observable in this pure tree interface.

Success must return one of the two primitive installed states and actually
accept the requested private operation through that returned stored checker.
It is not mere output of a label. Arbitrary tree controllers are quantified;
their successful outputs must obey the explicit one-slot installation grammar.

This boundary is material: an early task query, a second mailbox, world-varying
initial policy data, or an installation permitting both signatures defeats the
argument. The early-query procedure below exhibits that escape operationally.
Not proved here: those richer settings, randomized policies, timing secrecy,
authentication, private-fact truth, global linear resources, modal cooperation
or an external communication adapter. All new c2 source remains UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushSignalFormation

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The grammar is imposed on installed code/presentation, not as a field
asserting the desired private task. Evidence and history are not presumed
valid by this grammar; the positive execution establishes their invariant. -/
def gnpSignalOutcome (output : Tree) : Prop := ∃ s : gnpSignalData, output = gnpSignalDataCode 0 s

def gnpSignalServes (world : Bool) (output : Tree) : Prop :=
  gnpSignalOutcome output ∧ ∃ k, Tree.EvalC (gnpSignalRequest world) output Tree.tt k

theorem gnpSignal_serves_iff (s : gnpSignalData) (world : Bool) :
    gnpSignalServes world (gnpSignalDataCode 0 s) ↔ s.choice = world := by
  constructor
  · intro h
    exact (gnpSignal_request_iff s 0 world).1 h.2
  · intro h
    exact ⟨⟨s, rfl⟩, (gnpSignal_request_iff s 0 world).2 h⟩

/-- Incompatibility follows from actual checker execution at the returned
state. The primitive grammar itself did not postulate task incompatibility. -/
theorem gnpSignal_outcome_incompatible (output : Tree) :
    ¬ (gnpSignalServes false output ∧ gnpSignalServes true output) := by
  rintro ⟨⟨⟨s, rfl⟩, h0⟩, ⟨_, h1⟩⟩
  have e0 := (gnpSignal_request_iff s 0 false).1 h0
  have e1 := (gnpSignal_request_iff s 0 true).1 h1
  have he : false = true := e0.symm.trans e1
  cases he

def gnpSignalPolicySuccess (policy parameters receiver : Tree) (channel : Tree → Tree) (world : Bool) : Prop :=
  ∃ output k, Tree.EvalC policy (gnpSignalAccess parameters receiver (channel (gnpSourcePair world))) output k ∧
    gnpSignalServes world output

theorem gnpSignal_erased_inputs (parameters receiver : Tree) (channel : Tree → Tree)
    (he : channel (gnpSourcePair false) = channel (gnpSourcePair true)) :
    gnpSignalAccess parameters receiver (channel (gnpSourcePair false)) =
      gnpSignalAccess parameters receiver (channel (gnpSourcePair true)) := by
  rw [he]

/-- Quantifies every deterministic tree policy with the same code, complete
local initial state and parameters. There is no hidden world argument to it. -/
theorem gnpSignal_erasure_no_both (policy parameters receiver : Tree) (channel : Tree → Tree)
    (he : channel (gnpSourcePair false) = channel (gnpSourcePair true)) :
    ¬ (gnpSignalPolicySuccess policy parameters receiver channel false ∧
      gnpSignalPolicySuccess policy parameters receiver channel true) := by
  rintro ⟨⟨out0, k0, h0, t0⟩, ⟨out1, k1, h1, t1⟩⟩
  rw [← he] at h1
  have ho : out0 = out1 := Tree.Eval.det h0.eval h1.eval
  subst out1
  exact gnpSignal_outcome_incompatible out0 ⟨t0, t1⟩

theorem gnpSignal_erasure_fails_somewhere (policy parameters receiver : Tree) (channel : Tree → Tree)
    (he : channel (gnpSourcePair false) = channel (gnpSourcePair true)) :
    ∃ world, ¬ gnpSignalPolicySuccess policy parameters receiver channel world := by
  classical
  by_cases h0 : gnpSignalPolicySuccess policy parameters receiver channel false
  · refine ⟨true, ?_⟩
    intro h1
    exact gnpSignal_erasure_no_both policy parameters receiver channel he ⟨h0, h1⟩
  · exact ⟨false, h0⟩

def gnpSignalReceiverSeed : Tree := gnpRepeatDataCode 1 (gnpRepeatSeed false false)

theorem gnpSignal_full_controller_success (parameters : Tree) (world : Bool) :
    gnpSignalPolicySuccess gnpSignalController parameters gnpSignalReceiverSeed id world := by
  obtain ⟨c, p, k, q, _, _, _, hq⟩ := gnpSignal_controller_exec parameters false world 0
    (gnpRepeatReceivedD false false) []
  refine ⟨gnpSignalDataCode 0 (gnpSignalReceived false (gnpRepeatReceivedD false false) [] world), q, hq, ?_⟩
  exact (gnpSignal_serves_iff _ world).2 rfl

/-- The positive side is the actual fixed sender/controller procedure with
an operational cut at its installed state, followed by actual protected and
private task use. The negative side keeps that entire receiver seed and any
fixed parameters, erasing only the transmitted request at the mailbox. -/
theorem gnpSignal_communication_necessary (parameters : Tree) :
    (∀ world : Bool, ∃ k w,
      Tree.EvalC (gnpSignalProcedure parameters)
        (.fork (gnpRepeatDataCode 0 (gnpRepeatSeed true world)) gnpSignalReceiverSeed)
        (gnpSignalDataCode 0 (gnpSignalReceived false (gnpRepeatReceivedD false false) [] world)) k ∧
      Tree.EvalC (gnpSignalProcedureObserved parameters)
        (.fork (gnpRepeatDataCode 0 (gnpRepeatSeed true world)) gnpSignalReceiverSeed)
        (gnpSignalAnswer world) (k + w + 2) ∧
      gnpSignalServes world (gnpSignalDataCode 0 (gnpSignalReceived false (gnpRepeatReceivedD false false) [] world))) ∧
    (∀ policy : Tree, ∃ world : Bool,
      ¬ gnpSignalPolicySuccess policy parameters gnpSignalReceiverSeed (fun _ => .leaf) world) := by
  constructor
  · intro world
    obtain ⟨k, w, hk, ho, _⟩ := gnpSignal_full_success parameters world
    exact ⟨k, w, hk, ho, (gnpSignal_serves_iff _ world).2 rfl⟩
  · intro policy
    exact gnpSignal_erasure_fails_somewhere policy parameters gnpSignalReceiverSeed (fun _ => .leaf) rfl

/-- A later task query would be a replacement signal if made accessible
before installation. This procedure does not need the erased old mailbox:
it reconstructs the legitimate request from the newly available task label. -/
def gnpSignalRevealRows : List (Tree × Tree) :=
  [(gtBool false, gnpSourcePair false), (gtBool true, gnpSourcePair true)]

def gnpSignalEarlyQueryAccess : Tree :=
  gnpPairPrograms Tree.fstT
    (gnpPairPrograms (gfbComp Tree.fstT Tree.sndT)
      (gfbComp (r15NetTableCode gnpSignalRevealRows) (gfbComp Tree.sndT Tree.sndT)))

def gnpSignalWithEarlyQuery : Tree := gfbComp gnpSignalController gnpSignalEarlyQueryAccess

theorem gnpSignal_early_query_access (parameters receiver : Tree) (world : Bool) :
    ∃ k, Tree.EvalC gnpSignalEarlyQueryAccess (gnpSignalAccess parameters receiver (gtBool world))
      (gnpSignalAccess parameters receiver (gnpSourcePair world)) k := by
  have ht := r15NetTable_evalC gnpSignalRevealRows (gtBool world)
  have hv : r15NetLookup gnpSignalRevealRows (gtBool world) = gnpSourcePair world := by cases world <;> rfl
  rw [hv] at ht
  have hp := r15NetCompose_cost
    (r15NetCompose_cost (Tree.gcSnd parameters (.fork receiver (gtBool world))) (Tree.gcSnd receiver (gtBool world))) ht
  have hr := r15NetCompose_cost (Tree.gcSnd parameters (.fork receiver (gtBool world))) (Tree.gcFst receiver (gtBool world))
  exact ⟨_, gnpPairPrograms_exec (Tree.gcFst parameters (.fork receiver (gtBool world))) (gnpPairPrograms_exec hr hp)⟩

theorem gnpSignal_early_query_success (parameters : Tree) (world : Bool) :
    ∃ output k,
      Tree.EvalC gnpSignalWithEarlyQuery (gnpSignalAccess parameters gnpSignalReceiverSeed (gtBool world)) output k ∧
      gnpSignalServes world output := by
  obtain ⟨a, ha⟩ := gnpSignal_early_query_access parameters gnpSignalReceiverSeed world
  obtain ⟨out, k, hk, ht⟩ := gnpSignal_full_controller_success parameters world
  exact ⟨out, a + k + 2, r15NetCompose_cost ha hk, ht⟩

end Gat
end TreeCalculus
