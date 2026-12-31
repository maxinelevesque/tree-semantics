/-
# N5 push B: checked current-presentation retraction enabling another Signal update

An installed Signal state has presentation `gnpSignalPres choice`: the base
`gnpChangedPres` plus one private operation at slot 4, nullary or unary.
The accepted installer only runs from base metadata, so a second Signal
installation needs an actual way back. This module supplies it.

* `gfpRetractMorph choice` is a checked regular GAT morphism
  `gnpSignalPres choice → gnpChangedPres`. It is the identity on the base and
  maps the private operation at its ACTUAL arity: nullary to the public zero,
  unary `op4(x)` to the public negation `op2(x)`. For `choice = false` it
  coincides with the accepted Repeat backward morphism. The protected
  judgements `gnpReceivedJ bit` are fixed (`gfp_retract_protected`).
* `gfpRetract` is a compiled FO program. It validates the full installed
  metadata (`gtEq` against `gnpSignalMeta choice`), scans and decrements the
  ACTUAL unary allowance (no reset), checks the current certificate in the
  current installed presentation, runs native proof translation, checks the
  translated certificate in the base presentation, and rebuilds the base
  configuration with the base metadata. History is retained unchanged.
* Refusals are real compiled branches: zero allowance and an invalid current
  certificate both return `leaf` (`gfp_retract_no_allowance`,
  `gfp_retract_bad_certificate`). Historical origin is never substituted for
  the current check.

Retraction is NOT monotone preservation: the returned base checker rejects
BOTH private requests (`gfp_base_rejects_private`). It is permitted here only
because the stated per-round task asks for the current round's request; the
protected public judgement is retained (`gfp_retract_protected_observation`).
History records presentation-labelled evidence only for the base/nullary
presentations (`gnpRepeatEvidence` labels are Booleans), so the retracted
current certificate is retained in its CHECKED BASE TRANSPORT (which the next
load pushes into history); the unary-presentation original is not archived.

`gfp_two_formations` then runs ONE receiver through install(first) →
retract → install(second) on literal returned states, with the remaining
allowance threaded n+3 → n+2 → n+1 → n and both capabilities actually used.

Not proved here: authentication or replay prevention of serialized states,
monotone growth, physical resources, heap bounds or external communication correspondence.
New source; UNCOMPILED until a parent-granted remote check.
-/
import TreeCalculus.GatNetworkPushSignalCycle

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## The checked retraction morphism -/

def gfpRetractImg (choice : Bool) : Tm := if choice then gnpNeg (.var 0) else gnpZero

def gfpRetractMorph (choice : Bool) : GmMorph := gmIdM gnpChangedPres ++ [.op (gfpRetractImg choice)]

def gfpRetractDs (choice : Bool) : List Deriv :=
  gmInclD gnpChangedPres gnpChangedPres ++
    [tmD gnpChangedPres (gnpSignalArity choice) (gfpRetractImg choice)]

theorem gfp_retract_checked (choice : Bool) :
    gmCheck (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) = true := by
  cases choice <;> decide +kernel

theorem gfp_retract_regular (choice : Bool) :
    gmRegular (gnpSignalPres choice) (gfpRetractDs choice) = true := by
  cases choice <;> decide +kernel

theorem gfp_retract_protected (choice bit : Bool) :
    gmJ (gfpRetractMorph choice) (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases choice <;> cases bit <;> rfl

/-- The nullary retraction is literally the accepted Repeat backward map. -/
theorem gfp_retract_nullary_is_repeat :
    gnpSignalPres false = gnpRepeatPres true ∧ gfpRetractMorph false = gnpRepeatMorph true := ⟨rfl, rfl⟩

def gfpRetractD (choice bit : Bool) (d : Deriv) : Deriv :=
  gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) (gnpReceivedJ bit) d

theorem gfpRetractD_checked (choice bit : Bool) (d : Deriv)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = true) :
    check gnpChangedPres (gnpReceivedJ bit) (gfpRetractD choice bit d) = true := by
  have h := gmD_ok (gnpSignal_scoped choice) (gnpRepeat_scoped false)
    (gfp_retract_checked choice) (gfp_retract_regular choice) d hc
    (show gmArgsOK (gnpReceivedJ bit) from by cases bit <;> trivial)
  rwa [gfp_retract_protected choice bit] at h

/-- The private capability is not preserved by the retraction target. -/
theorem gfp_retract_forgets_private (world : Bool) :
    check gnpChangedPres (gnpSignalPrivateJ world) (gnpSignalPrivateD world) = false :=
  gnpSignal_private_missing world

/-! ## The compiled retraction program -/

def gfpBase : Nat := gnpSignalProg.length

def gfpTxIndex (choice : Bool) : Nat := gfpBase + if choice then 1 else 0

def gfpRetractIndex (choice : Bool) : Nat := gfpBase + if choice then 3 else 2

def gfpSelectIndex : Nat := gfpBase + 4

/-- Environment at the end: leaf, new d, new J, leaf, leaf, actual allowance
tail, history, old pair, old allowance, old metadata, rest, frame, input. -/
def gfpRetractFinishF : Tree.FO :=
  .fork (.fork (Tree.quoteFO (gnpRepeatMeta false)) (.var 5))
    (.fork (.fork (.var 2) (.var 1)) (.var 6))

def gfpRetractF (choice : Bool) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 2) .leaf
          (.case (.call gnpRepeatBase (.var 0)) .leaf
            (.case (.call 0 (.fork (.var 5) (Tree.quoteFO (gnpSignalMeta choice)))) .leaf
              (.case (.call (gfpTxIndex choice) (.var 4)) .leaf .leaf
                (.case (.call 5 (.fork (Tree.quoteFO (gtPres gnpChangedPres))
                  (.fork (.var 1) (.var 0)))) .leaf gfpRetractFinishF .leaf))
              .leaf)
            .leaf)
          .leaf)))

/-- Read the installed choice from the actual metadata tag. -/
def gfpRetractSelectF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 1) (.call (gfpRetractIndex false) (.var 6))
          (.case (.var 0) (.call (gfpRetractIndex true) (.var 7)) .leaf .leaf) .leaf)))

def gfpProg : List Tree.FO :=
  gnpSignalProg ++
    [r15NetTranslateF (gnpSignalPres false) gnpChangedPres (gfpRetractMorph false) (gfpRetractDs false),
     r15NetTranslateF (gnpSignalPres true) gnpChangedPres (gfpRetractMorph true) (gfpRetractDs true),
     gfpRetractF false, gfpRetractF true, gfpRetractSelectF]

def gfpRetract : Tree := Tree.fxEntry gfpProg gfpSelectIndex

theorem gfp_old_slot {f : Nat} {body : Tree.FO}
    (hf : gnpSignalProg[f]? = some body) : gfpProg[f]? = some body := by
  unfold gfpProg
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
  exact hf

theorem gfp_lift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gnpSignalProg env e r) : Tree.Run gfpProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (gfp_old_slot hf) ib

theorem gfp_lift_gu {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run guProg env e r) : Tree.Run gfpProg env e r :=
  gfp_lift (gnpSignal_lift (gnpRepeat_lift h))

theorem gfp_tx_slot (choice : Bool) :
    gfpProg[gfpTxIndex choice]? = some
      (r15NetTranslateF (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice)) := by
  cases choice <;> rfl

theorem gfp_retract_slot (choice : Bool) :
    gfpProg[gfpRetractIndex choice]? = some (gfpRetractF choice) := by
  cases choice <;> rfl

theorem gfp_select_slot : gfpProg[gfpSelectIndex]? = some gfpRetractSelectF := by rfl

theorem gfp_translate_run (choice bit : Bool) (d : Deriv)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = true) :
    Tree.Run gfpProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice))
      (r15NetProofPair (gnpReceivedJ bit) (gfpRetractD choice bit d)) := by
  have hs := gfp_lift_gu (guChk_run (gnpSignalPres choice) (gnpReceivedJ bit) d)
  rw [hc] at hs
  have hm := gfp_lift_gu (guCheck_run (gnpSignalPres choice) gnpChangedPres
    (gfpRetractMorph choice) (gfpRetractDs choice))
  rw [gfp_retract_checked choice] at hm
  have hr := gfp_lift_gu (guReg_run (gnpSignalPres choice) (gfpRetractDs choice))
  rw [gfp_retract_regular choice] at hr
  have hj := gfp_lift_gu (guJ_run (gfpRetractMorph choice) (gnpReceivedJ bit))
  rw [gfp_retract_protected choice bit] at hj
  have hd := gfp_lift_gu (guD_run (gnpSignalPres choice) gnpChangedPres
    (gfpRetractMorph choice) (gfpRetractDs choice) d (gnpReceivedJ bit))
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs
  · apply Tree.Run.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hm)
    apply Tree.Run.caseStem (Tree.Run.call (Tree.quoteFO_run _ _ _) rfl hr)
    exact Tree.Run.fork
      (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) rfl hj)
      (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hd)

theorem gfp_translate_bad (choice bit : Bool) (d : Deriv)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = false) :
    Tree.Run gfpProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice))
      .leaf := by
  have hs := gfp_lift_gu (guChk_run (gnpSignalPres choice) (gnpReceivedJ bit) d)
  rw [hc] at hs
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

theorem gfp_retract_run (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = true) :
    Tree.Run gfpProg [gnpSignalConfig choice bit (n + 1) d history] (gfpRetractF choice)
      (gnpRepeatConfig false bit n (gfpRetractD choice bit d) history) := by
  have ht := gfp_translate_run choice bit d hc
  have hr := gfp_lift_gu (guChk_run gnpChangedPres (gnpReceivedJ bit) (gfpRetractD choice bit d))
  rw [gfpRetractD_checked choice bit d hc] at hr
  have he := gfp_lift_gu (gu_lift (gtEq_run (gnpSignalMeta choice) (gnpSignalMeta choice)))
  rw [decide_eq_true (rfl : gnpSignalMeta choice = gnpSignalMeta choice)] at he
  unfold gfpRetractF gnpSignalConfig gnpRepeatConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.var rfl) (gfp_old_slot (gnpSignal_old_slot gnpRepeat_scan_slot))
      (gfp_lift (gnpSignal_lift (gnpRepeat_scan_run n)))
  · apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
    · apply Tree.Run.caseFork (Tree.Run.call (Tree.Run.var rfl) (gfp_tx_slot choice) ht)
      apply Tree.Run.caseStem
      · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr
      · unfold gfpRetractFinishF
        exact Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
          (Tree.Run.fork (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) (Tree.Run.var rfl))

theorem gfp_select_run (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = true) :
    Tree.Run gfpProg [gnpSignalConfig choice bit (n + 1) d history] gfpRetractSelectF
      (gnpRepeatConfig false bit n (gfpRetractD choice bit d) history) := by
  have hs := gfp_retract_run choice bit n d history hc
  unfold gfpRetractSelectF gnpSignalConfig gnpSignalMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases choice
  · apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot false) hs
  · apply Tree.Run.caseStem (Tree.Run.var rfl)
    apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot true) hs

/-- One paid retraction: actual metadata, current proof, and allowance tail. -/
theorem gfp_retract_exec (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = true) :
    ∃ k, Tree.EvalC gfpRetract (gnpSignalConfig choice bit (n + 1) d history)
      (gnpRepeatConfig false bit n (gfpRetractD choice bit d) history) k :=
  gnpEntry_exec gfp_select_slot (gfp_select_run choice bit n d history hc)

theorem gfp_retract_stage_zero (choice bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) :
    Tree.Run gfpProg [gnpSignalConfig choice bit 0 d history] (gfpRetractF choice) .leaf := by
  unfold gfpRetractF gnpSignalConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

/-- Exhaustion is a real compiled refusal, not a reset. -/
theorem gfp_retract_no_allowance (choice bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) :
    ∃ k, Tree.EvalC gfpRetract (gnpSignalConfig choice bit 0 d history) .leaf k := by
  apply gnpEntry_exec (P := gfpProg) (f := gfpSelectIndex) (body := gfpRetractSelectF) gfp_select_slot
  have hs := gfp_retract_stage_zero choice bit d history
  unfold gfpRetractSelectF gnpSignalConfig gnpSignalMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases choice
  · exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot false) hs)
  · exact Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot true) hs))

theorem gfp_retract_stage_bad (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = false) :
    Tree.Run gfpProg [gnpSignalConfig choice bit (n + 1) d history] (gfpRetractF choice) .leaf := by
  have ht := gfp_translate_bad choice bit d hc
  have he := gfp_lift_gu (gu_lift (gtEq_run (gnpSignalMeta choice) (gnpSignalMeta choice)))
  rw [decide_eq_true (rfl : gnpSignalMeta choice = gnpSignalMeta choice)] at he
  unfold gfpRetractF gnpSignalConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.var rfl) (gfp_old_slot (gnpSignal_old_slot gnpRepeat_scan_slot))
      (gfp_lift (gnpSignal_lift (gnpRepeat_scan_run n)))
  · apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
    · exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.var rfl) (gfp_tx_slot choice) ht) Tree.Run.leaf

/-- A current certificate that does not check in the current installed
presentation is refused, even if its history or origin looks legitimate. -/
theorem gfp_retract_bad_certificate (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpSignalPres choice) (gnpReceivedJ bit) d = false) :
    ∃ k, Tree.EvalC gfpRetract (gnpSignalConfig choice bit (n + 1) d history) .leaf k := by
  apply gnpEntry_exec (P := gfpProg) (f := gfpSelectIndex) (body := gfpRetractSelectF) gfp_select_slot
  have hs := gfp_retract_stage_bad choice bit n d history hc
  unfold gfpRetractSelectF gnpSignalConfig gnpSignalMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases choice
  · exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot false) hs)
  · exact Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot true) hs))

/-! ## Peer-level retraction and loading of a new own request -/

/-- The base peer obtained by retracting an installed state. Its "request"
field is the protected value of the retracted current certificate. -/
def gfpRetractPeer (s : gnpSignalData) : gnpSignalPeer :=
  ⟨s.bit, gfpRetractD s.choice s.bit s.certificate, s.history⟩

theorem gfp_retract_data_exec (s : gnpSignalData) (n : Nat)
    (hc : check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate = true) :
    ∃ k, Tree.EvalC gfpRetract (gnpSignalDataCode (n + 1) s) (gnpSignalPeerCode n (gfpRetractPeer s)) k :=
  gfp_retract_exec s.choice s.bit n s.certificate s.history hc

theorem gfp_retract_data_no_allowance (s : gnpSignalData) :
    ∃ k, Tree.EvalC gfpRetract (gnpSignalDataCode 0 s) .leaf k :=
  gfp_retract_no_allowance s.choice s.bit s.certificate s.history

theorem gfp_retract_peer_valid (s : gnpSignalData) (h : gnpSignalInvariant s) :
    gnpSignalPeerValid (gfpRetractPeer s) := by
  constructor
  · exact gfpRetractD_checked s.choice s.bit s.certificate h.1
  · exact h.2

/-- A peer's own new request enters through the declared local input, as a
canonical source certificate delivered to the accepted checked ingest. -/
def gfpLoadPeer (p : gnpSignalPeer) (own : Bool) : gnpSignalPeer :=
  ⟨own, gnpRepeatReceivedD false own, (false, p.request, p.certificate) :: p.history⟩

theorem gfp_load_exec (p : gnpSignalPeer) (tokens : Nat) (own : Bool) :
    ∃ c, Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode tokens p) (gnpSourcePair own))
      (gnpSignalPeerCode tokens (gfpLoadPeer p own)) c :=
  gnpRepeat_ingest_exec (gnpSignalPeerOld p) tokens own

theorem gfp_load_valid (p : gnpSignalPeer) (h : gnpSignalPeerValid p) (own : Bool) :
    gnpSignalPeerValid (gfpLoadPeer p own) :=
  gnpRepeat_receive_invariant (gnpSignalPeerOld p) h own

/-- One full peer round after a previous installation: priced retraction,
local own-request load, then message-selected installation of `received`. -/
def gfpAdvance (s : gnpSignalData) (own received : Bool) : gnpSignalData :=
  gnpSignalPeerResult (gfpLoadPeer (gfpRetractPeer s) own) received

theorem gfp_advance_valid (s : gnpSignalData) (h : gnpSignalInvariant s) (own received : Bool) :
    gnpSignalInvariant (gfpAdvance s own received) :=
  gnpSignal_peer_result_valid _ received (gfp_load_valid _ (gfp_retract_peer_valid s h) own)

theorem gfp_advance_accounting (s : gnpSignalData) (own received : Bool) :
    (gfpAdvance s own received).choice = received ∧
    (gfpAdvance s own received).bit = received ∧
    (gfpAdvance s own received).history.length = s.history.length + 3 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Observations at retracted and reinstalled states -/

/-- After retraction the actual stored checker rejects BOTH private tasks. -/
theorem gfp_base_rejects_private (q : gnpSignalPeer) (tokens : Nat) (world : Bool) :
    ∃ k, Tree.EvalC (gnpSignalRequest world) (gnpSignalPeerCode tokens q) (gtBool false) k := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres false) gnpForeignMorph
    (gnpRepeatForeignDs false) (gnpSignalPrivateJ world) (gnpSignalPrivateD world)
  have hm : check (gnpRepeatPres false) (gnpSignalPrivateJ world) (gnpSignalPrivateD world) = false :=
    gnpSignal_private_missing world
  rw [hm] at hu
  exact ⟨_, Tree.EvalC.s (gnpRepeat_get_receipt false q.request tokens q.certificate q.history)
    (Tree.EvalC.k (gnpSignalPrivatePair world) (gnpSignalPeerCode tokens q)) hu⟩

theorem gfp_base_not_serving (q : gnpSignalPeer) (tokens : Nat) (world : Bool) :
    ¬ ∃ k, Tree.EvalC (gnpSignalRequest world) (gnpSignalPeerCode tokens q) Tree.tt k := by
  rintro ⟨k, hk⟩
  obtain ⟨j, hj⟩ := gfp_base_rejects_private q tokens world
  have he : Tree.stem Tree.leaf = Tree.leaf := Tree.Eval.det hk.eval hj.eval
  cases he

/-- The protected public observation survives the retraction: the stored
base checker accepts the transported certificate and reports its value. -/
theorem gfp_retract_protected_observation (s : gnpSignalData) (h : gnpSignalInvariant s) (tokens : Nat) :
    ∃ u, Tree.EvalC gnpRepeatObserveCurrent (gnpSignalPeerCode tokens (gfpRetractPeer s))
      (gnpAnswer s.bit) (u + gnpTaskCost s.bit + 74) :=
  gnpRepeat_observe_current false s.bit tokens (gfpRetractD s.choice s.bit s.certificate) s.history
    (gfpRetractD_checked s.choice s.bit s.certificate h.1)

/-! ## The same receiver forms two capabilities in sequence -/

def gfpFirstStage : Tree := gnpPairPrograms (gfbComp gnpSignalIngress Tree.fstT) Tree.sndT

def gfpSecondStage : Tree := gnpPairPrograms (gfbComp gfpRetract Tree.fstT) Tree.sndT

/-- Input `fork (fork receiver first) second`. No state is reselected: each
stage consumes the literal output of the previous stage. -/
def gfpTwoFormations : Tree := gfbComp gnpSignalIngress (gfbComp gfpSecondStage gfpFirstStage)

def gfpOnce (p : gnpSignalPeer) (first : Bool) : gnpSignalData := gnpSignalPeerResult p first

def gfpTwice (p : gnpSignalPeer) (first second : Bool) : gnpSignalData :=
  gnpSignalPeerResult (gfpRetractPeer (gfpOnce p first)) second

theorem gfp_two_formations (p : gnpSignalPeer) (n : Nat) (first second : Bool)
    (hp : gnpSignalPeerValid p) :
    ∃ a b c,
      Tree.EvalC gnpSignalIngress (.fork (gnpSignalPeerCode (n + 3) p) (gnpSourcePair first))
        (gnpSignalDataCode (n + 2) (gfpOnce p first)) a ∧
      Tree.EvalC gfpRetract (gnpSignalDataCode (n + 2) (gfpOnce p first))
        (gnpSignalPeerCode (n + 1) (gfpRetractPeer (gfpOnce p first))) b ∧
      Tree.EvalC gnpSignalIngress
        (.fork (gnpSignalPeerCode (n + 1) (gfpRetractPeer (gfpOnce p first))) (gnpSourcePair second))
        (gnpSignalDataCode n (gfpTwice p first second)) c ∧
      Tree.EvalC gfpTwoFormations
        (.fork (.fork (gnpSignalPeerCode (n + 3) p) (gnpSourcePair first)) (gnpSourcePair second))
        (gnpSignalDataCode n (gfpTwice p first second)) (a + b + c + 36) ∧
      gnpSignalInvariant (gfpOnce p first) ∧ gnpSignalInvariant (gfpTwice p first second) ∧
      (gfpOnce p first).choice = first ∧ (gfpTwice p first second).choice = second := by
  have h1 : gnpSignalInvariant (gfpOnce p first) := gnpSignal_peer_result_valid p first hp
  have h2 : gnpSignalInvariant (gfpTwice p first second) :=
    gnpSignal_peer_result_valid _ second (gfp_retract_peer_valid _ h1)
  obtain ⟨_, a, _, ha⟩ := gnpSignal_peer_receive p (n + 2) first
  obtain ⟨b, hb⟩ := gfp_retract_data_exec (gfpOnce p first) (n + 1) h1.1
  obtain ⟨_, c, _, hc⟩ := gnpSignal_peer_receive (gfpRetractPeer (gfpOnce p first)) n second
  have hs1' := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (.fork (gnpSignalPeerCode (n + 3) p) (gnpSourcePair first)) (gnpSourcePair second)) ha)
    (Tree.gcSnd (.fork (gnpSignalPeerCode (n + 3) p) (gnpSourcePair first)) (gnpSourcePair second))
  have hs2 := gnpPairPrograms_exec
    (r15NetCompose_cost
      (Tree.gcFst (gnpSignalDataCode (n + 2) (gfpOnce p first)) (gnpSourcePair second)) hb)
    (Tree.gcSnd (gnpSignalDataCode (n + 2) (gfpOnce p first)) (gnpSourcePair second))
  refine ⟨a, b, c, ha, hb, hc, ?_, h1, h2, rfl, rfl⟩
  exact (r15NetCompose_cost (r15NetCompose_cost hs1' hs2) hc).cast (by omega)

/-- Non-monotone, honest sequence: the first capability is served, then
withdrawn by the paid retraction, then the second capability is served. -/
theorem gfp_two_formations_observed (p : gnpSignalPeer) (n : Nat) (first second : Bool) :
    (∃ k, Tree.EvalC (gnpSignalRequest first) (gnpSignalDataCode (n + 2) (gfpOnce p first)) Tree.tt k) ∧
    (¬ ∃ k, Tree.EvalC (gnpSignalRequest first)
      (gnpSignalPeerCode (n + 1) (gfpRetractPeer (gfpOnce p first))) Tree.tt k) ∧
    (∃ k, Tree.EvalC (gnpSignalRequest second) (gnpSignalDataCode n (gfpTwice p first second)) Tree.tt k) ∧
    (first ≠ second →
      ¬ ∃ k, Tree.EvalC (gnpSignalRequest first) (gnpSignalDataCode n (gfpTwice p first second)) Tree.tt k) := by
  refine ⟨(gnpSignal_request_iff _ (n + 2) first).2 rfl,
    gfp_base_not_serving _ (n + 1) first,
    (gnpSignal_request_iff _ n second).2 rfl, ?_⟩
  intro hne h
  have he := (gnpSignal_request_iff _ n first).1 h
  exact hne he.symm

end Gat
end TreeCalculus
