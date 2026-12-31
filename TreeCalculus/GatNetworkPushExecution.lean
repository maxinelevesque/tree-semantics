/-
# One payload through projection, dynamic routing, translation and observation

The selector's returned code is actually applied to the delivered certificate.
The observer executes the native target checker before reading the protected
judgement. Every intermediate below is a literal cut of the same composed
tree program, with composition and dynamic-application overhead included.

Not proved here: a closed arithmetic upper bound for general GAT translation,
proof search, allocation/peak space, a game equilibrium, or external communication adapters.
Private-history erasure concerns the delivered word, not observable timing.
-/
import TreeCalculus.GatNetworkPushInterface

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem gnpEntry_exec {P : List Tree.FO} {f : Nat} {body : Tree.FO}
    {input output : Tree} (hf : P[f]? = some body)
    (h : Tree.Run P [input] body output) :
    ∃ n, Tree.EvalC (Tree.fxEntry P f) input output n := by
  obtain ⟨k, w, hw⟩ := Tree.gcRunC_of_run h
  exact ⟨w + 18, gcEntry_sim hf hw⟩

def gnpSourcePair (bit : Bool) : Tree := r15NetProofPair (gnpSourceJ bit) gnpSourceD

def gnpReceivedPair (changed bit : Bool) : Tree :=
  r15NetProofPair (gnpReceivedJ bit) (gnpReceivedD changed bit)

/-- Histories are arbitrary private data; the channel sends the proof pair. -/
def gnpPrivateInput (bit : Bool) (history : Tree) : Tree := .fork (gnpSourcePair bit) history

def gnpSend : Tree := gfbComp Tree.idT Tree.fstT

theorem gnpSend_exec (bit : Bool) (history : Tree) :
    Tree.EvalC gnpSend (gnpPrivateInput bit history) (gnpSourcePair bit) 9 :=
  r15NetCompose_cost (Tree.gcFst _ _) (gtiI_run _)

theorem gnpPrivate_collision (bit : Bool) :
    gnpPrivateInput bit .leaf ≠ gnpPrivateInput bit (.stem .leaf) ∧
    Tree.EvalC gnpSend (gnpPrivateInput bit .leaf) (gnpSourcePair bit) 9 ∧
    Tree.EvalC gnpSend (gnpPrivateInput bit (.stem .leaf)) (gnpSourcePair bit) 9 := by
  constructor
  · intro h
    cases h
  · exact ⟨gnpSend_exec bit _, gnpSend_exec bit _⟩

def gnpTranslate (changed : Bool) : Tree :=
  r15NetTranslate gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed)

def gnpReceipt (changed : Bool) : Tree :=
  r15NetReceiver gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed)

theorem gnpTranslate_exec (changed bit : Bool) :
    ∃ n, Tree.EvalC (gnpTranslate changed) (gnpSourcePair bit) (gnpReceivedPair changed bit) n :=
  r15NetTranslate_total _ _ _ _ _ _ (gnpSource_checked bit)
    (gnpForeign_checked changed) (gnpForeign_regular changed)

theorem gnpTranslate_bad_certificate (changed : Bool) (J : Judgement) (d : Deriv)
    (hc : check gnpSourcePres J d = false) :
    ∃ n, Tree.EvalC (gnpTranslate changed) (r15NetProofPair J d) .leaf n := by
  have hs := r15NetTransfer_lift gnpSourcePres (gnpTargetPres changed)
    gnpForeignMorph (gnpForeignDs changed) (guChk_run gnpSourcePres J d)
  rw [hc] at hs
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed))
    (f := guProg.length)
    (body := r15NetTranslateF gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed)) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call
    (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

theorem gnpTranslate_malformed (changed : Bool) :
    ∃ n, Tree.EvalC (gnpTranslate changed) .leaf .leaf n := by
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed))
    (f := guProg.length)
    (body := r15NetTranslateF gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed)) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

def gnpRouteQuery (changed : Bool) : Tree :=
  .fork (r15NetIndex (0 : Fin 3)) (if changed then r15NetIndex (2 : Fin 3) else r15NetIndex (1 : Fin 3))

def gnpRouteRows : List (Tree × Tree) :=
  [(gnpRouteQuery false, .stem (gnpTranslate false)),
   (gnpRouteQuery true, .stem (gnpTranslate true))]

def gnpRouteTable : Tree := r15NetTableCode gnpRouteRows

def gnpRouteCost (query : Tree) : Nat := r15NetTableW gnpRouteRows query + 18

theorem gnpRoute_exec (changed : Bool) :
    Tree.EvalC gnpRouteTable (gnpRouteQuery changed) (.stem (gnpTranslate changed))
      (gnpRouteCost (gnpRouteQuery changed)) := by
  have h := r15NetTable_evalC gnpRouteRows (gnpRouteQuery changed)
  cases changed <;> exact h

def gnpReject : Tree := .fork .leaf .leaf

/-- Missing or malformed selector results produce an executable rejection
function, never the leaf regarded as an arbitrary program. -/
def gnpRouteUnwrap : Tree :=
  .fork (.fork gnpReject Tree.idT) (.fork .leaf (.fork .leaf gnpReject))

theorem gnpRoute_unwrap (code : Tree) :
    Tree.EvalC gnpRouteUnwrap (.stem code) code 5 := .tstem (gtiI_run code)

theorem gnpRoute_unwrap_missing :
    Tree.EvalC gnpRouteUnwrap .leaf gnpReject 1 := .tleaf _ _ _

def gnpRouteSelect : Tree := gfbComp gnpRouteUnwrap gnpRouteTable

/-- S applies the selected code to the very payload in the second field. -/
def gnpRouted : Tree :=
  .fork (.stem (gfbComp gnpRouteSelect Tree.fstT)) Tree.sndT

theorem gnpRouted_exec (changed : Bool) {input output : Tree} {n : Nat}
    (h : Tree.EvalC (gnpTranslate changed) input output n) :
    Tree.EvalC gnpRouted (.fork (gnpRouteQuery changed) input) output
      (gnpRouteCost (gnpRouteQuery changed) + n + 19) := by
  have hs := r15NetCompose_cost (gnpRoute_exec changed) (gnpRoute_unwrap (gnpTranslate changed))
  have hf := r15NetCompose_cost (Tree.gcFst (gnpRouteQuery changed) input) hs
  exact (Tree.EvalC.s hf (Tree.gcSnd _ _) h).cast (by omega)

theorem gnpRouted_missing (query payload : Tree)
    (hm : r15NetLookup gnpRouteRows query = .leaf) :
    Tree.EvalC gnpRouted (.fork query payload) .leaf (gnpRouteCost query + 16) := by
  have ht := r15NetTable_evalC gnpRouteRows query
  rw [hm] at ht
  have hs := r15NetCompose_cost ht gnpRoute_unwrap_missing
  have hf := r15NetCompose_cost (Tree.gcFst query payload) hs
  exact (Tree.EvalC.s hf (Tree.gcSnd _ _) (Tree.EvalC.k .leaf payload)).cast (by
    unfold gnpRouteCost
    omega)

theorem gnpMissing_route (payload : Tree) :
    Tree.EvalC gnpRouted
      (.fork (.fork (r15NetIndex (2 : Fin 3)) (r15NetIndex (0 : Fin 3))) payload)
      .leaf
      (gnpRouteCost (.fork (r15NetIndex (2 : Fin 3)) (r15NetIndex (0 : Fin 3))) + 16) :=
  gnpRouted_missing _ payload rfl

theorem gnpMalformed_route (payload : Tree) :
    Tree.EvalC gnpRouted (.fork (.fork .leaf .leaf) payload) .leaf
      (gnpRouteCost (.fork .leaf .leaf) + 16) :=
  gnpRouted_missing _ payload rfl

def gnpEnvelope (query : Tree) : Tree :=
  .fork (.stem (.fork .leaf (.stem query))) Tree.idT

theorem gnpEnvelope_exec (query payload : Tree) :
    Tree.EvalC (gnpEnvelope query) payload (.fork query payload) 7 :=
  (Tree.EvalC.s (Tree.EvalC.k _ _) (gtiI_run _) (Tree.EvalC.stem _ _)).cast (by omega)

/-- Turn the target checker's answer into a real accept/reject function. -/
def gnpCheckDecision : Tree :=
  .fork (.fork gnpReject (.fork .leaf Tree.idT)) (.fork .leaf (.fork .leaf gnpReject))

theorem gnpCheckDecision_yes : Tree.EvalC gnpCheckDecision Tree.tt Tree.idT 2 :=
  .tstem (.k _ _)

theorem gnpCheckDecision_no : Tree.EvalC gnpCheckDecision Tree.ff gnpReject 1 :=
  .tleaf _ _ _

def gnpCheckKeep (checker : Tree) : Tree :=
  .fork (.stem (gfbComp gnpCheckDecision checker)) Tree.idT

theorem gnpCheckKeep_yes {checker input : Tree} {n : Nat}
    (h : Tree.EvalC checker input Tree.tt n) :
    Tree.EvalC (gnpCheckKeep checker) input input (n + 13) := by
  exact (Tree.EvalC.s (r15NetCompose_cost h gnpCheckDecision_yes)
    (gtiI_run input) (gtiI_run input)).cast (by omega)

theorem gnpCheckKeep_no {checker input : Tree} {n : Nat}
    (h : Tree.EvalC checker input Tree.ff n) :
    Tree.EvalC (gnpCheckKeep checker) input .leaf (n + 9) := by
  exact (Tree.EvalC.s (r15NetCompose_cost h gnpCheckDecision_no)
    (gtiI_run input) (Tree.EvalC.k .leaf input)).cast (by omega)

/-- Rejection is leaf; both successful protected answers are tagged. -/
def gnpAnswer (bit : Bool) : Tree := .stem (gtBool bit)

theorem gnpAnswer_injective {a b : Bool} (h : gnpAnswer a = gnpAnswer b) : a = b := by
  cases a <;> cases b <;> simp_all [gnpAnswer, gtBool]

theorem gnpAnswer_ne_error (bit : Bool) : gnpAnswer bit ≠ .leaf := by
  cases bit <;> decide +kernel

def gnpTaskRows : List (Tree × Tree) :=
  [(gtJ (gnpReceivedJ false), gnpAnswer false), (gtJ (gnpReceivedJ true), gnpAnswer true)]

def gnpTaskCode : Tree := gfbComp (r15NetTableCode gnpTaskRows) Tree.fstT

def gnpTaskCost (bit : Bool) : Nat := r15NetTableW gnpTaskRows (gtJ (gnpReceivedJ bit)) + 18

theorem gnpTask_exec (bit : Bool) (d : Deriv) :
    Tree.EvalC gnpTaskCode (r15NetProofPair (gnpReceivedJ bit) d) (gnpAnswer bit)
      (gnpTaskCost bit + 5) := by
  have ht := r15NetTable_evalC gnpTaskRows (gtJ (gnpReceivedJ bit))
  have hv : r15NetLookup gnpTaskRows (gtJ (gnpReceivedJ bit)) = gnpAnswer bit := by
    cases bit <;> rfl
  rw [hv] at ht
  exact (r15NetCompose_cost (Tree.gcFst _ _) ht).cast (by
    unfold gnpTaskCost
    omega)

theorem gnpTask_leaf : ∃ n, Tree.EvalC gnpTaskCode .leaf .leaf n := by
  have hf : Tree.EvalC Tree.fstT .leaf .leaf 1 := .tleaf _ _ _
  exact ⟨_, r15NetCompose_cost hf (r15NetTable_evalC gnpTaskRows .leaf)⟩

def gnpObserve (changed : Bool) : Tree := gfbComp gnpTaskCode (gnpCheckKeep (gnpReceipt changed))

/-- The receipt is an actual check of this exact translated derivation. -/
theorem gnpObserve_exec (changed bit : Bool) (d : Deriv)
    (hc : check (gnpTargetPres changed) (gnpReceivedJ bit) d = true) :
    ∃ w,
      Tree.EvalC (gnpReceipt changed) (r15NetProofPair (gnpReceivedJ bit) d) Tree.tt w ∧
      Tree.EvalC (gnpObserve changed) (r15NetProofPair (gnpReceivedJ bit) d) (gnpAnswer bit)
        (w + gnpTaskCost bit + 20) := by
  obtain ⟨w, hw⟩ := r15NetReceiver_total gnpSourcePres (gnpTargetPres changed)
    gnpForeignMorph (gnpForeignDs changed) (gnpReceivedJ bit) d
  rw [hc] at hw
  exact ⟨w, hw, (r15NetCompose_cost (gnpCheckKeep_yes hw) (gnpTask_exec bit d)).cast (by omega)⟩

theorem gnpObserve_bad_certificate (changed bit : Bool) :
    ∃ n, Tree.EvalC (gnpObserve changed)
      (r15NetProofPair (gnpReceivedJ bit) .teleNil) .leaf n := by
  obtain ⟨n, hn⟩ := r15NetReceiver_total gnpSourcePres (gnpTargetPres changed)
    gnpForeignMorph (gnpForeignDs changed) (gnpReceivedJ bit) .teleNil
  have hc : check (gnpTargetPres changed) (gnpReceivedJ bit) .teleNil = false := by
    cases bit <;> rfl
  rw [hc] at hn
  obtain ⟨m, hm⟩ := gnpTask_leaf
  exact ⟨_, r15NetCompose_cost (gnpCheckKeep_no hn) hm⟩

theorem gnpReceipt_malformed (changed : Bool) :
    ∃ n, Tree.EvalC (gnpReceipt changed) .leaf Tree.ff n := by
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpSourcePres (gnpTargetPres changed) gnpForeignMorph (gnpForeignDs changed))
    (f := guProg.length + 1) (body := r15NetReceiverF (gnpTargetPres changed)) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (by omega)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gnpObserve_malformed (changed : Bool) :
    ∃ n, Tree.EvalC (gnpObserve changed) .leaf .leaf n := by
  obtain ⟨n, hn⟩ := gnpReceipt_malformed changed
  obtain ⟨m, hm⟩ := gnpTask_leaf
  exact ⟨_, r15NetCompose_cost (gnpCheckKeep_no hn) hm⟩

def gnpExchangeOn (changed : Bool) (query : Tree) : Tree :=
  gfbComp (gnpObserve changed)
    (gfbComp gnpRouted (gfbComp (gnpEnvelope query) gnpSend))

def gnpExchange (changed : Bool) : Tree := gnpExchangeOn changed (gnpRouteQuery changed)

/-- Same-data culmination. The four costs refer to the named cuts of this
single program. The total includes send/wire, envelope, dynamic selection,
source/morphism/regularity checks, proof translation, receipt and observation. -/
theorem gnpExchange_exec (changed bit : Bool) (history : Tree) :
    ∃ u w,
      Tree.EvalC (gnpTranslate changed) (gnpSourcePair bit) (gnpReceivedPair changed bit) u ∧
      Tree.EvalC (gnpReceipt changed) (gnpReceivedPair changed bit) Tree.tt w ∧
      Tree.EvalC gnpRouted (.fork (gnpRouteQuery changed) (gnpSourcePair bit))
        (gnpReceivedPair changed bit) (gnpRouteCost (gnpRouteQuery changed) + u + 19) ∧
      Tree.EvalC (gnpExchange changed) (gnpPrivateInput bit history) (gnpAnswer bit)
        (gnpRouteCost (gnpRouteQuery changed) + u + w + gnpTaskCost bit + 61) := by
  obtain ⟨u, hu⟩ := gnpTranslate_exec changed bit
  obtain ⟨w, hw, ho⟩ := gnpObserve_exec changed bit (gnpReceivedD changed bit)
    (gnpReceived_checked changed bit)
  have hr := gnpRouted_exec changed hu
  have hp := r15NetCompose_cost (gnpSend_exec bit history)
    (gnpEnvelope_exec (gnpRouteQuery changed) (gnpSourcePair bit))
  exact ⟨u, w, hu, hw, hr,
    (r15NetCompose_cost (r15NetCompose_cost hp hr) ho).cast (by omega)⟩

/-- The observed answer is the interpretation of the original source term. -/
theorem gnpExchange_semantic (changed bit : Bool) (history : Tree) :
    ∃ n, Tree.EvalC (gnpExchange changed) (gnpPrivateInput bit history)
      (gnpAnswer (r15NetBoolModel.ev [] (gnpSourceTerm bit))) n := by
  rw [(gnpProtected_semantics bit).1]
  obtain ⟨u, w, _, _, _, h⟩ := gnpExchange_exec changed bit history
  exact ⟨_, h⟩

/-- A missing route is propagated through the entire observer, not merely
reported by a disconnected selector theorem. -/
theorem gnpExchange_missing (changed bit : Bool) (history query : Tree)
    (hm : r15NetLookup gnpRouteRows query = .leaf) :
    ∃ n, Tree.EvalC (gnpExchangeOn changed query) (gnpPrivateInput bit history) .leaf n := by
  obtain ⟨m, ho⟩ := gnpObserve_malformed changed
  have hp := r15NetCompose_cost (gnpSend_exec bit history) (gnpEnvelope_exec query _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost hp (gnpRouted_missing query (gnpSourcePair bit) hm)) ho⟩

theorem gnpExchange_bad_certificate (changed bit : Bool) (history : Tree) :
    ∃ n, Tree.EvalC (gnpExchange changed)
      (.fork (r15NetProofPair (gnpSourceJ bit) .teleNil) history) .leaf n := by
  obtain ⟨u, hu⟩ := gnpTranslate_bad_certificate changed (gnpSourceJ bit) .teleNil
    (by cases bit <;> rfl)
  obtain ⟨w, hw⟩ := gnpObserve_malformed changed
  have hs : Tree.EvalC gnpSend
      (.fork (r15NetProofPair (gnpSourceJ bit) .teleNil) history)
      (r15NetProofPair (gnpSourceJ bit) .teleNil) 9 :=
    r15NetCompose_cost (Tree.gcFst _ _) (gtiI_run _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hs (gnpEnvelope_exec _ _))
      (gnpRouted_exec changed hu)) hw⟩

theorem gnpExchange_malformed (changed : Bool) :
    ∃ n, Tree.EvalC (gnpExchange changed) .leaf .leaf n := by
  obtain ⟨u, hu⟩ := gnpTranslate_malformed changed
  obtain ⟨w, hw⟩ := gnpObserve_malformed changed
  have hs : Tree.EvalC gnpSend .leaf .leaf 7 :=
    r15NetCompose_cost (show Tree.EvalC Tree.fstT .leaf .leaf 1 from .tleaf _ _ _) (gtiI_run _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hs (gnpEnvelope_exec _ _))
      (gnpRouted_exec changed hu)) hw⟩

theorem gnpRejected_no_answer {code input : Tree} {n : Nat}
    (h : Tree.EvalC code input .leaf n) (bit : Bool) :
    ¬ Tree.Eval code input (gnpAnswer bit) := by
  intro ha
  exact gnpAnswer_ne_error bit (Tree.Eval.det ha h.eval)

/-- Any concrete counted run supplies an exact funding boundary. -/
theorem gnpPaid_exact {code input output : Tree} {n : Nat}
    (h : Tree.EvalC code input output n) (budget : Nat) :
    r15NetPaid code input output budget ↔ n ≤ budget := by
  constructor
  · rintro ⟨m, hm, hk⟩
    have he := (Tree.EvalC.det hm h).2
    omega
  · intro hk
    exact ⟨n, h, hk⟩

theorem gnpUnderfunded {code input output : Tree} {n budget : Nat}
    (h : Tree.EvalC code input output n) (hk : budget < n) :
    ¬ r15NetPaid code input output budget := by
  rw [gnpPaid_exact h]
  omega

/-- An exact positive/negative funding characterization for these same runs;
no time bound is supplied as an endpoint assumption. -/
theorem gnpExchange_funding (changed bit : Bool) (history : Tree) :
    ∃ n, Tree.EvalC (gnpExchange changed) (gnpPrivateInput bit history) (gnpAnswer bit) n ∧
      ∀ budget, r15NetPaid (gnpExchange changed) (gnpPrivateInput bit history)
        (gnpAnswer bit) budget ↔ n ≤ budget := by
  obtain ⟨u, w, _, _, _, h⟩ := gnpExchange_exec changed bit history
  exact ⟨_, h, gnpPaid_exact h⟩

end Gat
end TreeCalculus
