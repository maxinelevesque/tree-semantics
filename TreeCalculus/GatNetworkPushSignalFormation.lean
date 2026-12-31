/-
# Message-selected actual capability formation

One fixed policy first receives and checks a reduced request, observes its
actual current certificate, selects one of the two permitted installations,
and uses the returned capability. Sender code is fixed across the two worlds;
only its private state and consequently the transmitted request differ.

Not proved here: arbitrary incoming proof completeness, private-fact truth,
sender authentication, timing secrecy, physical linear resource use, modal
cooperation or external communication correspondence. The finite ingress grammar accepts the
two canonical request certificates emitted by the actual sender. All accepted
requests still execute native proof translation/receipt. Source UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushSignalInstall

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSignalDecisionRows : List (Tree × Tree) :=
  [(gnpAnswer false, gtBool false), (gnpAnswer true, gtBool true)]

def gnpSignalPolicy : Tree :=
  gfbComp (r15NetTableCode gnpSignalDecisionRows) gnpRepeatObserveCurrent

/-- The action is read from the received, checked current proof. It is not
a world-dependent code parameter supplied to the policy. -/
theorem gnpSignal_policy_exec (bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    ∃ p, Tree.EvalC gnpSignalPolicy (gnpRepeatConfig false bit tokens d history) (gtBool bit) p := by
  obtain ⟨u, hu⟩ := gnpRepeat_observe_current false bit tokens d history hc
  have ht := r15NetTable_evalC gnpSignalDecisionRows (gnpAnswer bit)
  have hv : r15NetLookup gnpSignalDecisionRows (gnpAnswer bit) = gtBool bit := by cases bit <;> rfl
  rw [hv] at ht
  exact ⟨_, r15NetCompose_cost hu ht⟩

def gnpSignalActionRows : List (Tree × Tree) :=
  [(gtBool false, .stem (gnpSignalInstall false)), (gtBool true, .stem (gnpSignalInstall true))]

def gnpSignalActionRoute : Tree := gfbComp gnpRouteUnwrap (r15NetTableCode gnpSignalActionRows)

theorem gnpSignal_action_route (choice : Bool) :
    ∃ r, Tree.EvalC gnpSignalActionRoute (gtBool choice) (gnpSignalInstall choice) r := by
  have ht := r15NetTable_evalC gnpSignalActionRows (gtBool choice)
  have hv : r15NetLookup gnpSignalActionRows (gtBool choice) = .stem (gnpSignalInstall choice) := by
    cases choice <;> rfl
  rw [hv] at ht
  exact ⟨_, r15NetCompose_cost ht (gnpRoute_unwrap _)⟩

def gnpSignalApply : Tree := .fork (.stem (gfbComp gnpSignalActionRoute Tree.sndT)) Tree.fstT

theorem gnpSignal_apply_exec (choice : Bool) {state output : Tree} {k : Nat}
    (h : Tree.EvalC (gnpSignalInstall choice) state output k) :
    ∃ r, Tree.EvalC gnpSignalApply (.fork state (gtBool choice)) output (r + k + 12) := by
  obtain ⟨r, hr⟩ := gnpSignal_action_route choice
  have hf := r15NetCompose_cost (Tree.gcSnd state (gtBool choice)) hr
  exact ⟨r, (Tree.EvalC.s hf (Tree.gcFst _ _) h).cast (by omega)⟩

theorem gnpSignal_apply_missing (state action : Tree)
    (hm : r15NetLookup gnpSignalActionRows action = .leaf) :
    Tree.EvalC gnpSignalApply (.fork state action) .leaf (r15NetTableW gnpSignalActionRows action + 34) := by
  have ht := r15NetTable_evalC gnpSignalActionRows action
  rw [hm] at ht
  have hr := r15NetCompose_cost ht gnpRoute_unwrap_missing
  exact (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd state action) hr)
    (Tree.gcFst state action) (Tree.EvalC.k .leaf state)).cast (by omega)

def gnpSignalSelect : Tree := gfbComp gnpSignalApply (gnpPairPrograms Tree.idT gnpSignalPolicy)

theorem gnpSignal_select_exec (bit : Bool) (n : Nat) (d : Deriv) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    ∃ p r k,
      Tree.EvalC gnpSignalPolicy (gnpRepeatConfig false bit (n + 1) d history) (gtBool bit) p ∧
      Tree.EvalC (gnpSignalInstall bit) (gnpRepeatConfig false bit (n + 1) d history)
        (gnpSignalDataCode n (gnpSignalAfter bit bit d history)) k ∧
      Tree.EvalC gnpSignalSelect (gnpRepeatConfig false bit (n + 1) d history)
        (gnpSignalDataCode n (gnpSignalAfter bit bit d history)) (p + r + k + 23) := by
  obtain ⟨p, hp⟩ := gnpSignal_policy_exec bit (n + 1) d history hc
  obtain ⟨k, hk⟩ := gnpSignal_install_exec bit bit n d history hc
  obtain ⟨r, hr⟩ := gnpSignal_apply_exec bit hk
  have hm := gnpPairPrograms_exec (gtiI_run (gnpRepeatConfig false bit (n + 1) d history)) hp
  exact ⟨p, r, k, hp, hk, (r15NetCompose_cost hm hr).cast (by omega)⟩

theorem gnpSignal_select_no_allowance (bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    ∃ k, Tree.EvalC gnpSignalSelect (gnpRepeatConfig false bit 0 d history) .leaf k := by
  obtain ⟨p, hp⟩ := gnpSignal_policy_exec bit 0 d history hc
  obtain ⟨k, hk⟩ := gnpSignal_no_allowance bit bit d history
  obtain ⟨r, hr⟩ := gnpSignal_apply_exec bit hk
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec (gtiI_run _) hp) hr⟩

def gnpSignalReceiveInstall : Tree := gfbComp gnpSignalSelect gnpRepeatIngest

/-- Both accepted message rows select the SAME receiver program. The request
does not pick a precomputed final state: native receipt and policy run inside. -/
def gnpSignalIngressRows : List (Tree × Tree) :=
  [(gnpSourcePair false, .stem gnpSignalReceiveInstall), (gnpSourcePair true, .stem gnpSignalReceiveInstall)]

def gnpSignalIngressRoute : Tree := gfbComp gnpRouteUnwrap (r15NetTableCode gnpSignalIngressRows)

def gnpSignalIngress : Tree := .fork (.stem (gfbComp gnpSignalIngressRoute Tree.sndT)) Tree.idT

theorem gnpSignal_ingress_route (bit : Bool) :
    ∃ r, Tree.EvalC gnpSignalIngressRoute (gnpSourcePair bit) gnpSignalReceiveInstall r := by
  have ht := r15NetTable_evalC gnpSignalIngressRows (gnpSourcePair bit)
  have hv : r15NetLookup gnpSignalIngressRows (gnpSourcePair bit) = .stem gnpSignalReceiveInstall := by
    cases bit <;> rfl
  rw [hv] at ht
  exact ⟨_, r15NetCompose_cost ht (gnpRoute_unwrap _)⟩

theorem gnpSignal_ingress_exec (bit : Bool) {receiver output : Tree} {k : Nat}
    (h : Tree.EvalC gnpSignalReceiveInstall (.fork receiver (gnpSourcePair bit)) output k) :
    ∃ r, Tree.EvalC gnpSignalIngress (.fork receiver (gnpSourcePair bit)) output (r + k + 13) := by
  obtain ⟨r, hr⟩ := gnpSignal_ingress_route bit
  exact ⟨r, (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd _ _) hr) (gtiI_run _) h).cast (by omega)⟩

theorem gnpSignal_ingress_missing (receiver message : Tree)
    (hm : r15NetLookup gnpSignalIngressRows message = .leaf) :
    Tree.EvalC gnpSignalIngress (.fork receiver message) .leaf (r15NetTableW gnpSignalIngressRows message + 35) := by
  have ht := r15NetTable_evalC gnpSignalIngressRows message
  rw [hm] at ht
  have hr := r15NetCompose_cost ht gnpRoute_unwrap_missing
  exact (Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd receiver message) hr)
    (gtiI_run _) (Tree.EvalC.k .leaf (.fork receiver message))).cast (by omega)

theorem gnpSignal_ingress_malformed (receiver : Tree) :
    Tree.EvalC gnpSignalIngress (.fork receiver .leaf) .leaf (r15NetTableW gnpSignalIngressRows .leaf + 35) :=
  gnpSignal_ingress_missing receiver .leaf rfl

/-- Entire permitted receiver input: arbitrary fixed policy parameters, the
full local state (including code, proof, history and allowance), and mailbox.
No remote raw state/code, external task query or clock is an extra argument. -/
def gnpSignalAccess (parameters receiver message : Tree) : Tree := .fork parameters (.fork receiver message)

def gnpSignalController : Tree := gfbComp gnpSignalIngress Tree.sndT

def gnpSignalReceived (anchor : Bool) (d : Deriv) (history : List gnpRepeatEvidence) (world : Bool) : gnpSignalData :=
  gnpSignalAfter world world (gnpRepeatReceivedD false world) ((false, anchor, d) :: history)

theorem gnpSignal_received_valid (anchor world : Bool) (d : Deriv) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ anchor) d = true)
    (hh : ∀ e ∈ history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) :
    gnpSignalInvariant (gnpSignalReceived anchor d history world) := by
  apply gnpSignal_after_invariant world world (gnpRepeatReceivedD false world)
    ((false, anchor, d) :: history) (gnpRepeat_received_checked false world)
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · exact hc
  · exact hh e he

/-- Operational cuts exhibit the actual received proof, the selected action,
and native migration of that proof into the actual installed presentation. -/
theorem gnpSignal_controller_exec (parameters : Tree) (anchor world : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) :
    ∃ c p k q,
      Tree.EvalC gnpRepeatIngest
        (.fork (gnpRepeatConfig false anchor (n + 1) d history) (gnpSourcePair world))
        (gnpRepeatConfig false world (n + 1) (gnpRepeatReceivedD false world) ((false, anchor, d) :: history)) c ∧
      Tree.EvalC gnpSignalPolicy
        (gnpRepeatConfig false world (n + 1) (gnpRepeatReceivedD false world) ((false, anchor, d) :: history))
        (gtBool world) p ∧
      Tree.EvalC (gnpSignalInstall world)
        (gnpRepeatConfig false world (n + 1) (gnpRepeatReceivedD false world) ((false, anchor, d) :: history))
        (gnpSignalDataCode n (gnpSignalReceived anchor d history world)) k ∧
      Tree.EvalC gnpSignalController
        (gnpSignalAccess parameters (gnpRepeatConfig false anchor (n + 1) d history) (gnpSourcePair world))
        (gnpSignalDataCode n (gnpSignalReceived anchor d history world)) q := by
  let old : gnpRepeatData := ⟨false, anchor, d, history⟩
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec old (n + 1) world
  obtain ⟨p, r, k, hp, hk, hs⟩ := gnpSignal_select_exec world n (gnpRepeatReceivedD false world)
    ((false, anchor, d) :: history) (gnpRepeat_received_checked false world)
  have hm := r15NetCompose_cost hc hs
  obtain ⟨j, hj⟩ := gnpSignal_ingress_exec world hm
  exact ⟨c, p, k, j + (c + (p + r + k + 23) + 2) + 13 + 8, hc, hp, hk,
    (r15NetCompose_cost
      (Tree.gcSnd parameters (.fork (gnpRepeatConfig false anchor (n + 1) d history) (gnpSourcePair world)))
      hj).cast (by omega)⟩

theorem gnpSignal_controller_no_allowance (parameters : Tree) (anchor world : Bool)
    (d : Deriv) (history : List gnpRepeatEvidence) :
    ∃ k, Tree.EvalC gnpSignalController
      (gnpSignalAccess parameters (gnpRepeatConfig false anchor 0 d history) (gnpSourcePair world)) .leaf k := by
  let old : gnpRepeatData := ⟨false, anchor, d, history⟩
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec old 0 world
  obtain ⟨k, hk⟩ := gnpSignal_select_no_allowance world (gnpRepeatReceivedD false world)
    ((false, anchor, d) :: history) (gnpRepeat_received_checked false world)
  obtain ⟨r, hr⟩ := gnpSignal_ingress_exec world (r15NetCompose_cost hc hk)
  exact ⟨_, r15NetCompose_cost (Tree.gcSnd parameters _) hr⟩

def gnpSignalSendInput : Tree :=
  gnpPairPrograms Tree.sndT (gfbComp (gnpRepeatEmit id) Tree.fstT)

def gnpSignalProcedure (parameters : Tree) : Tree :=
  gfbComp gnpSignalController (gnpPairPrograms (.fork .leaf parameters) gnpSignalSendInput)

/-- Sender code and receiver policy do not depend on the world. The private
sender state is read only by the sender; its actual output crosses the mailbox.
The returned allowance is the receiver's actual predecessor. -/
theorem gnpSignal_procedure_exec (parameters : Tree) (sender : gnpRepeatData) (senderAllowance : Nat)
    (anchor : Bool) (n : Nat) (d : Deriv) (history : List gnpRepeatEvidence)
    (hs : gnpRepeatInvariant sender)
    (hc : check gnpChangedPres (gnpReceivedJ anchor) d = true)
    (hh : ∀ e ∈ history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) :
    ∃ e v w,
      Tree.EvalC (gnpRepeatEmit id) (gnpRepeatDataCode senderAllowance sender) (gnpSourcePair sender.bit) e ∧
      Tree.EvalC (gnpPairPrograms (.fork .leaf parameters) gnpSignalSendInput)
        (.fork (gnpRepeatDataCode senderAllowance sender) (gnpRepeatConfig false anchor (n + 1) d history))
        (gnpSignalAccess parameters (gnpRepeatConfig false anchor (n + 1) d history) (gnpSourcePair sender.bit)) v ∧
      Tree.EvalC gnpSignalController
        (gnpSignalAccess parameters (gnpRepeatConfig false anchor (n + 1) d history) (gnpSourcePair sender.bit))
        (gnpSignalDataCode n (gnpSignalReceived anchor d history sender.bit)) w ∧
      Tree.EvalC (gnpSignalProcedure parameters)
        (.fork (gnpRepeatDataCode senderAllowance sender) (gnpRepeatConfig false anchor (n + 1) d history))
        (gnpSignalDataCode n (gnpSignalReceived anchor d history sender.bit)) (v + w + 2) ∧
      gnpSignalInvariant (gnpSignalReceived anchor d history sender.bit) := by
  obtain ⟨e, he⟩ := gnpRepeat_emit_exec id sender senderAllowance hs
  obtain ⟨c, p, k, w, _, _, _, hw⟩ := gnpSignal_controller_exec parameters anchor sender.bit n d history
  have hm := r15NetCompose_cost
    (Tree.gcFst (gnpRepeatDataCode senderAllowance sender) (gnpRepeatConfig false anchor (n + 1) d history)) he
  have hv := gnpPairPrograms_exec
    (Tree.gcSnd (gnpRepeatDataCode senderAllowance sender) (gnpRepeatConfig false anchor (n + 1) d history)) hm
  have ha := gnpPairPrograms_exec (Tree.EvalC.k parameters
    (.fork (gnpRepeatDataCode senderAllowance sender) (gnpRepeatConfig false anchor (n + 1) d history))) hv
  exact ⟨e, e + 22, w, he, ha.cast (by omega), hw, (r15NetCompose_cost ha hw).cast (by omega),
    gnpSignal_received_valid anchor sender.bit d history hc hh⟩

def gnpSignalInspect : Tree := gnpPairPrograms gnpSignalObserveCurrent gnpSignalUseCapability

theorem gnpSignal_inspect_exec (s : gnpSignalData) (tokens : Nat) (h : gnpSignalInvariant s) :
    ∃ u v, Tree.EvalC gnpSignalInspect (gnpSignalDataCode tokens s)
      (.fork (gnpAnswer s.bit) (gnpSignalPrivatePair s.choice)) (u + v + gnpTaskCost s.bit + 132) := by
  obtain ⟨u, hu⟩ := gnpSignal_observe_current s tokens h
  obtain ⟨v, hv⟩ := gnpSignal_use_capability s tokens
  exact ⟨u, v, (gnpPairPrograms_exec hu hv).cast (by omega)⟩

def gnpSignalProcedureObserved (parameters : Tree) : Tree := gfbComp gnpSignalInspect (gnpSignalProcedure parameters)

def gnpSignalAnswer (world : Bool) : Tree := .fork (gnpAnswer world) (gnpSignalPrivatePair world)

/-- Concrete two-world success. A heterogeneous sender starts with one fixed
private presentation; the receiver always has the same anchor, history and
one installation allowance. The actual full signal selects the capability. -/
theorem gnpSignal_full_success (parameters : Tree) (world : Bool) :
    ∃ k w,
      Tree.EvalC (gnpSignalProcedure parameters)
        (.fork (gnpRepeatDataCode 0 (gnpRepeatSeed true world))
          (gnpRepeatDataCode 1 (gnpRepeatSeed false false)))
        (gnpSignalDataCode 0 (gnpSignalReceived false (gnpRepeatReceivedD false false) [] world)) k ∧
      Tree.EvalC (gnpSignalProcedureObserved parameters)
        (.fork (gnpRepeatDataCode 0 (gnpRepeatSeed true world))
          (gnpRepeatDataCode 1 (gnpRepeatSeed false false))) (gnpSignalAnswer world) (k + w + 2) ∧
      gnpSignalInvariant (gnpSignalReceived false (gnpRepeatReceivedD false false) [] world) := by
  obtain ⟨e, v, k, _, _, _, hm, hi⟩ := gnpSignal_procedure_exec parameters (gnpRepeatSeed true world) 0 false 0
    (gnpRepeatReceivedD false false) [] (gnpRepeat_seed_valid true world)
    (gnpRepeat_received_checked false false) (by intro e he; cases he)
  obtain ⟨u, t, ho⟩ := gnpSignal_inspect_exec _ 0 hi
  exact ⟨v + k + 2, u + t + gnpTaskCost world + 132, hm, r15NetCompose_cost hm ho, hi⟩

theorem gnpSignal_answer_nonconstant : gnpSignalAnswer false ≠ gnpSignalAnswer true := by
  intro he
  have hh := congrArg (fun t => match t with | .fork l _ => l | _ => .leaf) he
  have hb := gnpAnswer_injective hh
  cases hb

end Gat
end TreeCalculus
