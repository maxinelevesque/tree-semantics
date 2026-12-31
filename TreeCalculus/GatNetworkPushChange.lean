/-
# A paid private-presentation change and use of the actually installed code

Admission authenticates the current serialized state and its one token,
checks/translates the delivered old certificate with the actual GAT morphism
and regularity routines, checks the new certificate, and only then serializes
the new presentation, zero remaining tokens, checker and exchange program.
The next exchange reads and executes that stored program.

Not proved here: persistent arbitrary updates, changes of the public task
interface, heap costs, or imported external communication formation. The older r15Form grammar
installs only its two constant-arrow programs, so it cannot install this GAT
checker; admission and payment here are proved from the concrete operations.
One installation token and tree evaluation counts are different resources.
-/
import TreeCalculus.GatNetworkPushExecution

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Code fields are derived from the presentation, not arbitrary correctness
or cost fields. Arbitrary raw alleged states are authenticated by equality. -/
def gnpState (changed : Bool) (tokens : Nat) : Tree :=
  .fork (gtPres (gnpTargetPres changed))
    (.fork (Tree.num tokens) (.fork (gnpReceipt changed) (gnpExchange changed)))

def gnpInitialState : Tree := gnpState false 1

def gnpFinalState : Tree := gnpState true 0

def gnpStateRows : List (Tree × Tree) := [(gnpInitialState, Tree.tt)]

def gnpStateCheck : Tree := gfbComp (r15NetTableCode gnpStateRows) Tree.fstT

def gnpStateCost (state : Tree) : Nat := r15NetTableW gnpStateRows state + 18

theorem gnpStateCheck_exec (payload : Tree) :
    Tree.EvalC gnpStateCheck (.fork gnpInitialState payload) Tree.tt
      (gnpStateCost gnpInitialState + 5) := by
  have ht := r15NetTable_evalC gnpStateRows gnpInitialState
  have hm : r15NetLookup gnpStateRows gnpInitialState = Tree.tt := by
    simp only [gnpStateRows, r15NetLookup, ite_true]
  rw [hm] at ht
  exact (r15NetCompose_cost (Tree.gcFst _ _) ht).cast (by
    unfold gnpStateCost
    omega)

theorem gnpStateCheck_refuse (state payload : Tree) (h : state ≠ gnpInitialState) :
    Tree.EvalC gnpStateCheck (.fork state payload) Tree.ff (gnpStateCost state + 5) := by
  have ht := r15NetTable_evalC gnpStateRows state
  have hm : r15NetLookup gnpStateRows state = .leaf := by
    simp only [gnpStateRows, r15NetLookup, h, ite_false]
  rw [hm] at ht
  exact (r15NetCompose_cost (Tree.gcFst _ _) ht).cast (by
    unfold gnpStateCost
    omega)

def gnpChangeTranslate : Tree :=
  r15NetTranslate gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs

def gnpChangeReceipt : Tree :=
  r15NetReceiver gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs

def gnpMigratedJ (J : Judgement) : Judgement := gmJ gnpChangeMorph J

def gnpMigratedD (J : Judgement) (d : Deriv) : Deriv :=
  gmD gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs J d

def gnpInstallResult (J : Judgement) (d : Deriv) : Tree :=
  .stem (.fork gnpFinalState (r15NetProofPair (gnpMigratedJ J) (gnpMigratedD J d)))

/-- Quoting the actual installed code is charged by the weighted compiler. -/
def gnpPackageF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.stem (.fork (Tree.quoteFO gnpFinalState) (.var 2)))

def gnpPackage : Tree := Tree.fxEntry [gnpPackageF] 0

def gnpPackageCost : Nat := r15NetQuoteW gnpFinalState + 531

theorem gnpPackage_exec (a b : Tree) :
    Tree.EvalC gnpPackage (.fork a b) (.stem (.fork gnpFinalState (.fork a b)))
      gnpPackageCost := by
  obtain ⟨k, hq⟩ := r15NetQuote_run [gnpPackageF] [b, a, .fork a b] gnpFinalState
  have hs : Tree.gcRunC [gnpPackageF] [.fork a b] (.var 0) (.fork a b) 1 17 := .var rfl
  have hv : Tree.gcRunC [gnpPackageF] [b, a, .fork a b] (.var 2) (.fork a b) 1 45 := .var rfl
  have hw := Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf)
    hs (Tree.gcRunC.stem (Tree.gcRunC.fork hq hv))
  exact (gcEntry_sim (P := [gnpPackageF]) (f := 0) rfl hw).cast (by
    unfold gnpPackageCost
    omega)

theorem gnpPackage_leaf : ∃ n, Tree.EvalC gnpPackage .leaf .leaf n := by
  exact gnpEntry_exec (P := [gnpPackageF]) (f := 0) (body := gnpPackageF)
    rfl (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)

def gnpInstall : Tree :=
  gfbComp gnpPackage
    (gfbComp (gnpCheckKeep gnpChangeReceipt)
      (gfbComp gnpChangeTranslate (gfbComp Tree.sndT (gnpCheckKeep gnpStateCheck))))

/-- General typed admission, not just the two Boolean fixtures. The checker
proof and translated payload are retained in the very serialized result. -/
theorem gnpInstall_exec (J : Judgement) (d : Deriv)
    (hc : check gnpReceiverPres J d = true) (hJ : gmArgsOK J) :
    ∃ u v,
      Tree.EvalC gnpChangeTranslate (r15NetProofPair J d)
        (r15NetProofPair (gnpMigratedJ J) (gnpMigratedD J d)) u ∧
      Tree.EvalC gnpChangeReceipt
        (r15NetProofPair (gnpMigratedJ J) (gnpMigratedD J d)) Tree.tt v ∧
      Tree.EvalC gnpInstall (.fork gnpInitialState (r15NetProofPair J d))
        (gnpInstallResult J d)
        (gnpStateCost gnpInitialState + u + v + gnpPackageCost + 45) := by
  obtain ⟨u, hu⟩ := r15NetTranslate_total gnpReceiverPres gnpChangedPres
    gnpChangeMorph gnpChangeDs J d hc gnpChange_checked gnpChange_regular
  obtain ⟨v, hv⟩ := r15NetReceiver_total gnpReceiverPres gnpChangedPres
    gnpChangeMorph gnpChangeDs (gnpMigratedJ J) (gnpMigratedD J d)
  unfold gnpMigratedJ gnpMigratedD at hv
  rw [gnpChange_transport J d hc hJ] at hv
  have hs := gnpCheckKeep_yes (gnpStateCheck_exec (r15NetProofPair J d))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact ⟨u, v, hu, hv,
    (r15NetCompose_cost
      (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_yes hv))
      (gnpPackage_exec _ _)).cast (by omega)⟩

theorem gnpChangeTranslate_leaf : ∃ n, Tree.EvalC gnpChangeTranslate .leaf .leaf n := by
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs)
    (f := guProg.length)
    (body := r15NetTranslateF gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gnpChangeReceipt_leaf : ∃ n, Tree.EvalC gnpChangeReceipt .leaf Tree.ff n := by
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs)
    (f := guProg.length + 1) (body := r15NetReceiverF gnpChangedPres) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (by omega)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gnpChangeTranslate_bad (J : Judgement) (d : Deriv)
    (hc : check gnpReceiverPres J d = false) :
    ∃ n, Tree.EvalC gnpChangeTranslate (r15NetProofPair J d) .leaf n := by
  have hs := r15NetTransfer_lift gnpReceiverPres gnpChangedPres
    gnpChangeMorph gnpChangeDs (guChk_run gnpReceiverPres J d)
  rw [hc] at hs
  apply gnpEntry_exec
    (P := r15NetTransferProg gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs)
    (f := guProg.length)
    (body := r15NetTranslateF gnpReceiverPres gnpChangedPres gnpChangeMorph gnpChangeDs) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call
    (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

theorem gnpInstall_bad_certificate (J : Judgement) (d : Deriv)
    (hc : check gnpReceiverPres J d = false) :
    ∃ n, Tree.EvalC gnpInstall (.fork gnpInitialState (r15NetProofPair J d)) .leaf n := by
  obtain ⟨u, hu⟩ := gnpChangeTranslate_bad J d hc
  obtain ⟨v, hv⟩ := gnpChangeReceipt_leaf
  obtain ⟨w, hw⟩ := gnpPackage_leaf
  have hs := gnpCheckKeep_yes (gnpStateCheck_exec (r15NetProofPair J d))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

theorem gnpInstall_malformed :
    ∃ n, Tree.EvalC gnpInstall (.fork gnpInitialState .leaf) .leaf n := by
  obtain ⟨u, hu⟩ := gnpChangeTranslate_leaf
  obtain ⟨v, hv⟩ := gnpChangeReceipt_leaf
  obtain ⟨w, hw⟩ := gnpPackage_leaf
  have hp := r15NetCompose_cost (gnpCheckKeep_yes (gnpStateCheck_exec .leaf)) (Tree.gcSnd _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

/-- Failure to authenticate the exact initial state/token is propagated
through translation, receipt and packaging. No new state is returned. -/
theorem gnpInstall_refuse (state payload : Tree) (h : state ≠ gnpInitialState) :
    ∃ n, Tree.EvalC gnpInstall (.fork state payload) .leaf n := by
  obtain ⟨u, hu⟩ := gnpChangeTranslate_leaf
  obtain ⟨v, hv⟩ := gnpChangeReceipt_leaf
  obtain ⟨w, hw⟩ := gnpPackage_leaf
  have hs := gnpCheckKeep_no (gnpStateCheck_refuse state payload h)
  have hp := r15NetCompose_cost hs
    (show Tree.EvalC Tree.sndT .leaf .leaf 1 from .tleaf _ _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

theorem gnpInstall_no_token (payload : Tree) :
    ∃ n, Tree.EvalC gnpInstall (.fork (gnpState false 0) payload) .leaf n := by
  apply gnpInstall_refuse
  intro h
  have ht := congrArg (fun t => match t with
    | .fork _ (.fork tokens _) => tokens
    | _ => .leaf) h
  cases ht

theorem gnpInstall_no_repeat (payload : Tree) :
    ∃ n, Tree.EvalC gnpInstall (.fork gnpFinalState payload) .leaf n := by
  apply gnpInstall_refuse
  intro h
  have ht := congrArg (fun t => match t with
    | .fork _ (.fork tokens _) => tokens
    | _ => .leaf) h
  cases ht

/-- The protected observation is fixed by the actual admitted change. -/
theorem gnpInstall_protected (bit : Bool) :
    ∃ n w,
      Tree.EvalC gnpInstall
        (.fork gnpInitialState (gnpReceivedPair false bit))
        (gnpInstallResult (gnpReceivedJ bit) (gnpReceivedD false bit)) n ∧
      Tree.EvalC (gnpObserve true)
        (r15NetProofPair (gnpMigratedJ (gnpReceivedJ bit))
          (gnpMigratedD (gnpReceivedJ bit) (gnpReceivedD false bit)))
        (gnpAnswer bit) w := by
  obtain ⟨u, v, _, _, hi⟩ := gnpInstall_exec (gnpReceivedJ bit) (gnpReceivedD false bit)
    (gnpReceived_checked false bit) (by cases bit <;> trivial)
  have hc := gnpChange_transport (gnpReceivedJ bit) (gnpReceivedD false bit)
    (gnpReceived_checked false bit) (by cases bit <;> trivial)
  rw [gnpChange_protected bit] at hc
  obtain ⟨w, _, hw⟩ := gnpObserve_exec true bit
    (gnpMigratedD (gnpReceivedJ bit) (gnpReceivedD false bit)) hc
  refine ⟨_, w + gnpTaskCost bit + 20, hi, ?_⟩
  simpa only [gnpMigratedJ, gnpChange_protected] using hw

/-- Obtain a pair by computing both fields on the same input. -/
def gnpPairPrograms (f g : Tree) : Tree :=
  .fork (.stem (gfbComp .leaf f)) g

theorem gnpPairPrograms_exec {f g input a b : Tree} {u v : Nat}
    (hf : Tree.EvalC f input a u) (hg : Tree.EvalC g input b v) :
    Tree.EvalC (gnpPairPrograms f g) input (.fork a b) (u + v + 5) := by
  exact (Tree.EvalC.s (r15NetCompose_cost hf (Tree.EvalC.leaf a))
    hg (Tree.EvalC.stem a b)).cast (by omega)

def gnpStateExchange : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT Tree.sndT)

theorem gnpStateExchange_exec (changed : Bool) (tokens : Nat) :
    Tree.EvalC gnpStateExchange (gnpState changed tokens) (gnpExchange changed) 22 :=
  r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcSnd _ _)

def gnpResultState : Tree := gfbComp Tree.fstT gnpRouteUnwrap

theorem gnpResultState_exec (J : Judgement) (d : Deriv) :
    Tree.EvalC gnpResultState (gnpInstallResult J d) gnpFinalState 10 :=
  r15NetCompose_cost (gnpRoute_unwrap _) (Tree.gcFst _ _)

def gnpResultExchange : Tree := gfbComp gnpStateExchange gnpResultState

theorem gnpResultExchange_exec (J : Judgement) (d : Deriv) :
    Tree.EvalC gnpResultExchange (gnpInstallResult J d) (gnpExchange true) 34 :=
  r15NetCompose_cost (gnpResultState_exec J d) (gnpStateExchange_exec true 0)

def gnpUseInstalled : Tree :=
  .fork (.stem (gfbComp gnpResultExchange Tree.fstT)) Tree.sndT

theorem gnpUseInstalled_exec (J : Judgement) (d : Deriv)
    {input output : Tree} {n : Nat}
    (h : Tree.EvalC (gnpExchange true) input output n) :
    Tree.EvalC gnpUseInstalled (.fork (gnpInstallResult J d) input) output (n + 46) := by
  have hc := r15NetCompose_cost (Tree.gcFst (gnpInstallResult J d) input) (gnpResultExchange_exec J d)
  exact (Tree.EvalC.s hc (Tree.gcSnd (gnpInstallResult J d) input) h).cast (by omega)

def gnpChangeAndNext : Tree :=
  gfbComp gnpUseInstalled (gnpPairPrograms (gfbComp gnpInstall Tree.fstT) Tree.sndT)

/-- The second payload is arbitrary and may differ from the triggering one.
It is sent through the actual code read from the successful installation. -/
theorem gnpChangeAndNext_exec (trigger next : Bool) (history : Tree) :
    ∃ k n,
      Tree.EvalC gnpInstall
        (.fork gnpInitialState (gnpReceivedPair false trigger))
        (gnpInstallResult (gnpReceivedJ trigger) (gnpReceivedD false trigger)) k ∧
      Tree.EvalC (gnpExchange true) (gnpPrivateInput next history) (gnpAnswer next) n ∧
      Tree.EvalC gnpChangeAndNext
        (.fork (.fork gnpInitialState (gnpReceivedPair false trigger)) (gnpPrivateInput next history))
        (gnpAnswer next) (k + n + 64) := by
  obtain ⟨k, w, hi, _⟩ := gnpInstall_protected trigger
  obtain ⟨u, v, _, _, _, hn⟩ := gnpExchange_exec true next history
  have hp := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (.fork gnpInitialState (gnpReceivedPair false trigger)) (gnpPrivateInput next history)) hi)
    (Tree.gcSnd (.fork gnpInitialState (gnpReceivedPair false trigger)) (gnpPrivateInput next history))
  exact ⟨k, _, hi, hn,
    (r15NetCompose_cost hp
      (gnpUseInstalled_exec (gnpReceivedJ trigger) (gnpReceivedD false trigger) hn)).cast (by omega)⟩

/-- This is the very prefix of gnpExchange false that produces its received
certificate. The update is fed its actual output, not a fresh host fixture. -/
def gnpFirstReceive : Tree :=
  gfbComp gnpRouted (gfbComp (gnpEnvelope (gnpRouteQuery false)) gnpSend)

theorem gnpFirstReceive_exec (bit : Bool) (history : Tree) :
    ∃ u,
      Tree.EvalC (gnpTranslate false) (gnpSourcePair bit) (gnpReceivedPair false bit) u ∧
      Tree.EvalC gnpFirstReceive (gnpPrivateInput bit history) (gnpReceivedPair false bit)
        (gnpRouteCost (gnpRouteQuery false) + u + 39) := by
  obtain ⟨u, hu⟩ := gnpTranslate_exec false bit
  have hp := r15NetCompose_cost (gnpSend_exec bit history)
    (gnpEnvelope_exec (gnpRouteQuery false) (gnpSourcePair bit))
  exact ⟨u, hu, (r15NetCompose_cost hp (gnpRouted_exec false hu)).cast (by omega)⟩

def gnpEvolve : Tree :=
  gfbComp gnpInstall (gfbComp (gnpEnvelope gnpInitialState) gnpFirstReceive)

theorem gnpEvolve_exec (bit : Bool) (history : Tree) :
    ∃ u k,
      Tree.EvalC gnpFirstReceive (gnpPrivateInput bit history) (gnpReceivedPair false bit)
        (gnpRouteCost (gnpRouteQuery false) + u + 39) ∧
      Tree.EvalC gnpInstall (.fork gnpInitialState (gnpReceivedPair false bit))
        (gnpInstallResult (gnpReceivedJ bit) (gnpReceivedD false bit)) k ∧
      Tree.EvalC gnpEvolve (gnpPrivateInput bit history)
        (gnpInstallResult (gnpReceivedJ bit) (gnpReceivedD false bit))
        (gnpRouteCost (gnpRouteQuery false) + u + k + 50) := by
  obtain ⟨u, _, hu⟩ := gnpFirstReceive_exec bit history
  obtain ⟨k, _, hk, _⟩ := gnpInstall_protected bit
  exact ⟨u, k, hu, hk,
    (r15NetCompose_cost
      (r15NetCompose_cost hu (gnpEnvelope_exec gnpInitialState (gnpReceivedPair false bit))) hk).cast (by omega)⟩

def gnpEvolveAndNext : Tree :=
  gfbComp gnpUseInstalled (gnpPairPrograms (gfbComp gnpEvolve Tree.fstT) Tree.sndT)

/-- One complete run: first source payload, actual foreign translation,
paid checked change on its received evidence, and a new exchange using the
installed program. The triggering and subsequent private histories are free. -/
theorem gnpEvolveAndNext_exec (trigger next : Bool) (firstHistory nextHistory : Tree) :
    ∃ u k n,
      Tree.EvalC gnpEvolve (gnpPrivateInput trigger firstHistory)
        (gnpInstallResult (gnpReceivedJ trigger) (gnpReceivedD false trigger))
        (gnpRouteCost (gnpRouteQuery false) + u + k + 50) ∧
      Tree.EvalC (gnpExchange true) (gnpPrivateInput next nextHistory) (gnpAnswer next) n ∧
      Tree.EvalC gnpEvolveAndNext
        (.fork (gnpPrivateInput trigger firstHistory) (gnpPrivateInput next nextHistory))
        (gnpAnswer next) (gnpRouteCost (gnpRouteQuery false) + u + k + n + 114) := by
  obtain ⟨u, k, _, _, he⟩ := gnpEvolve_exec trigger firstHistory
  obtain ⟨n, hn, _⟩ := gnpExchange_funding true next nextHistory
  have hp := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (gnpPrivateInput trigger firstHistory) (gnpPrivateInput next nextHistory)) he)
    (Tree.gcSnd (gnpPrivateInput trigger firstHistory) (gnpPrivateInput next nextHistory))
  exact ⟨u, k, n, he, hn,
    (r15NetCompose_cost hp
      (gnpUseInstalled_exec (gnpReceivedJ trigger) (gnpReceivedD false trigger) hn)).cast (by omega)⟩

def gnpStateReceipt : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.sndT)

theorem gnpStateReceipt_exec (changed : Bool) (tokens : Nat) :
    Tree.EvalC gnpStateReceipt (gnpState changed tokens) (gnpReceipt changed) 19 :=
  r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _)

def gnpUseStateReceipt : Tree :=
  .fork (.stem (gfbComp gnpStateReceipt Tree.fstT)) Tree.sndT

theorem gnpUseStateReceipt_exec (changed : Bool) (tokens : Nat)
    {input output : Tree} {n : Nat} (h : Tree.EvalC (gnpReceipt changed) input output n) :
    Tree.EvalC gnpUseStateReceipt (.fork (gnpState changed tokens) input) output (n + 31) := by
  exact (Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst _ _) (gnpStateReceipt_exec changed tokens))
    (Tree.gcSnd _ _) h).cast (by omega)

/-- The checker actually stored in the changed state accepts a judgement
the old stored checker rejects. This is an operational capability change. -/
theorem gnpStored_capability_change :
    let J := Judgement.tm [] gnpPrivateTerm gnpSort
    let d := tmD gnpChangedPres [] gnpPrivateTerm
    ∃ u v,
      Tree.EvalC gnpUseStateReceipt (.fork gnpInitialState (r15NetProofPair J d)) Tree.ff (u + 31) ∧
      Tree.EvalC gnpUseStateReceipt (.fork gnpFinalState (r15NetProofPair J d)) Tree.tt (v + 31) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpSourcePres (gnpTargetPres false)
    gnpForeignMorph (gnpForeignDs false) (.tm [] gnpPrivateTerm gnpSort)
    (tmD gnpChangedPres [] gnpPrivateTerm)
  obtain ⟨v, hv⟩ := r15NetReceiver_total gnpSourcePres (gnpTargetPres true)
    gnpForeignMorph (gnpForeignDs true) (.tm [] gnpPrivateTerm gnpSort)
    (tmD gnpChangedPres [] gnpPrivateTerm)
  have h0 : check (gnpTargetPres false) (.tm [] gnpPrivateTerm gnpSort)
      (tmD gnpChangedPres [] gnpPrivateTerm) = false := by decide +kernel
  have h1 : check (gnpTargetPres true) (.tm [] gnpPrivateTerm gnpSort)
      (tmD gnpChangedPres [] gnpPrivateTerm) = true := by decide +kernel
  rw [h0] at hu
  rw [h1] at hv
  exact ⟨u, v, gnpUseStateReceipt_exec false 1 hu, gnpUseStateReceipt_exec true 0 hv⟩

end Gat
end TreeCalculus
