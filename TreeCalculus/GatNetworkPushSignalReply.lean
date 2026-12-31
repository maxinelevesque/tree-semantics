/-
# Revalidate an actual retained request in the new endpoint presentation

After receiving and installing, the second history entry is the receiver's
actual pre-receive request certificate. The reply reads that retained pair,
checks its base-presentation label, executes native transport selected from
the actual installed metadata, and checks the resulting proof with the actual
stored endpoint checker before observing and emitting its protected value.
Origin provenance alone is not substituted for current-vocabulary validity.

Not proved here: all-raw history authentication, private-fact truth, timing
secrecy, physical linear resources, arbitrary histories or further updates.
This new continuation is UNCOMPILED; all twelve checked files stay frozen.
-/
import TreeCalculus.GatNetworkPushSignalNecessity

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSignalArchiveF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 0) .leaf .leaf
        (.case (.var 0) .leaf .leaf
          (.case (.var 1) .leaf .leaf
            (.case (.var 1) (.var 0) .leaf .leaf)))))

def gnpSignalArchive : Tree := Tree.fxEntry [gnpSignalArchiveF] 0

def gnpSignalReplyData (choice current request : Bool) (currentD oldD : Deriv)
    (first : gnpRepeatEvidence) (history : List gnpRepeatEvidence) : gnpSignalData :=
  ⟨choice, current, currentD, first :: (false, request, oldD) :: history⟩

theorem gnpSignal_archive_exec (choice current request : Bool) (tokens : Nat) (currentD oldD : Deriv)
    (first : gnpRepeatEvidence) (history : List gnpRepeatEvidence) :
    ∃ p, Tree.EvalC gnpSignalArchive
      (gnpSignalDataCode tokens (gnpSignalReplyData choice current request currentD oldD first history))
      (r15NetProofPair (gnpReceivedJ request) oldD) p := by
  apply gnpEntry_exec (P := [gnpSignalArchiveF]) (f := 0) (body := gnpSignalArchiveF) rfl
  unfold gnpSignalArchiveF gnpSignalDataCode gnpSignalConfig gnpSignalReplyData
  simp only [gnpRepeatHistoryCode, List.map_cons, Tree.encEnv]
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) (Tree.Run.var rfl)

def gnpSignalReplyTranslate (choice : Bool) : Tree :=
  r15NetTranslate gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice)

def gnpSignalReplyRows : List (Tree × Tree) :=
  [(gnpSignalMeta false, .stem (gnpSignalReplyTranslate false)),
   (gnpSignalMeta true, .stem (gnpSignalReplyTranslate true))]

def gnpSignalReplyRoute : Tree := gfbComp gnpRouteUnwrap (r15NetTableCode gnpSignalReplyRows)

theorem gnpSignal_reply_route (choice : Bool) :
    ∃ r, Tree.EvalC gnpSignalReplyRoute (gnpSignalMeta choice) (gnpSignalReplyTranslate choice) r := by
  have ht := r15NetTable_evalC gnpSignalReplyRows (gnpSignalMeta choice)
  have hv : r15NetLookup gnpSignalReplyRows (gnpSignalMeta choice) = .stem (gnpSignalReplyTranslate choice) := by
    cases choice
    · change (if gnpSignalMeta false = gnpSignalMeta false then Tree.stem (gnpSignalReplyTranslate false)
        else if gnpSignalMeta false = gnpSignalMeta true then Tree.stem (gnpSignalReplyTranslate true)
        else Tree.leaf) = Tree.stem (gnpSignalReplyTranslate false)
      exact ite_eq_left rfl
    · have hn : gnpSignalMeta true ≠ gnpSignalMeta false := by
        intro he
        have hh := congrArg (fun t => match t with | .fork tag _ => tag | _ => .leaf) he
        cases hh
      change (if gnpSignalMeta true = gnpSignalMeta false then Tree.stem (gnpSignalReplyTranslate false)
        else if gnpSignalMeta true = gnpSignalMeta true then Tree.stem (gnpSignalReplyTranslate true)
        else Tree.leaf) = Tree.stem (gnpSignalReplyTranslate true)
      rw [ite_eq_right hn, ite_eq_left rfl]
  rw [hv] at ht
  exact ⟨_, r15NetCompose_cost ht (gnpRoute_unwrap _)⟩

def gnpSignalReplyTransport : Tree :=
  .fork (.stem (gfbComp gnpSignalReplyRoute gnpSignalGetMeta)) gnpSignalArchive

theorem gnpSignal_reply_transport (choice current request : Bool) (tokens : Nat) (currentD oldD : Deriv)
    (first : gnpRepeatEvidence) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ request) oldD = true) :
    ∃ x, Tree.EvalC gnpSignalReplyTransport
      (gnpSignalDataCode tokens (gnpSignalReplyData choice current request currentD oldD first history))
      (r15NetProofPair (gnpReceivedJ request) (gnpSignalD choice request oldD)) x := by
  obtain ⟨p, hp⟩ := gnpSignal_archive_exec choice current request tokens currentD oldD first history
  obtain ⟨r, hr⟩ := gnpSignal_reply_route choice
  obtain ⟨u, hu⟩ := r15NetTranslate_total gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice)
    (gnpReceivedJ request) oldD hc (gnpSignal_morphism_checked choice) (gnpSignal_regular choice)
  rw [gnpSignal_protected request] at hu
  exact ⟨_, Tree.EvalC.s
    (r15NetCompose_cost (gnpSignal_get_meta
      (gnpSignalReplyData choice current request currentD oldD first history) tokens) hr) hp hu⟩

/-- Input: actual transported archived pair, actual returned installed state. -/
def gnpSignalReplyCheck : Tree :=
  .fork (.stem (gfbComp gnpSignalGetReceipt Tree.sndT)) Tree.fstT

theorem gnpSignal_reply_check (s : gnpSignalData) (tokens : Nat) (request : Bool) (d : Deriv)
    (hc : check (gnpSignalPres s.choice) (gnpReceivedJ request) d = true) :
    ∃ y, Tree.EvalC gnpSignalReplyCheck
      (.fork (r15NetProofPair (gnpReceivedJ request) d) (gnpSignalDataCode tokens s)) Tree.tt y := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres s.choice) gnpSignalMorph
    (gnpSignalDs s.choice) (gnpReceivedJ request) d
  rw [hc] at hu
  exact ⟨_, Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcSnd _ _) (gnpSignal_get_receipt s tokens)) (Tree.gcFst _ _) hu⟩

def gnpSignalReplyObserve : Tree :=
  gfbComp gnpTaskCode (gfbComp Tree.fstT (gnpCheckKeep gnpSignalReplyCheck))

def gnpSignalReply : Tree :=
  gfbComp (gnpRepeatReify id)
    (gfbComp gnpSignalReplyObserve (gnpPairPrograms gnpSignalReplyTransport Tree.idT))

/-- The operational cuts refer to the same retained proof and returned frame.
Both native transport and the installed endpoint checker actually execute. -/
theorem gnpSignal_reply_exec (choice current request : Bool) (tokens : Nat) (currentD oldD : Deriv)
    (first : gnpRepeatEvidence) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ request) oldD = true) :
    let s := gnpSignalReplyData choice current request currentD oldD first history
    ∃ x y k,
      Tree.EvalC gnpSignalReplyTransport (gnpSignalDataCode tokens s)
        (r15NetProofPair (gnpReceivedJ request) (gnpSignalD choice request oldD)) x ∧
      Tree.EvalC gnpSignalReplyCheck
        (.fork (r15NetProofPair (gnpReceivedJ request) (gnpSignalD choice request oldD)) (gnpSignalDataCode tokens s))
        Tree.tt y ∧
      Tree.EvalC gnpSignalReply (gnpSignalDataCode tokens s) (gnpSourcePair request) k ∧
      check (gnpSignalPres choice) (gnpReceivedJ request) (gnpSignalD choice request oldD) = true := by
  dsimp only
  have hv := gnpSignalD_checked choice request oldD hc
  obtain ⟨x, hx⟩ := gnpSignal_reply_transport choice current request tokens currentD oldD first history hc
  obtain ⟨y, hy⟩ := gnpSignal_reply_check
    (gnpSignalReplyData choice current request currentD oldD first history) tokens request (gnpSignalD choice request oldD) hv
  have hp := gnpPairPrograms_exec hx (gtiI_run _)
  have ho := r15NetCompose_cost
    (r15NetCompose_cost (gnpCheckKeep_yes hy) (Tree.gcFst _ _)) (gnpTask_exec request _)
  exact ⟨x, y, _, hx, hy,
    r15NetCompose_cost (r15NetCompose_cost hp ho) (gnpRepeat_reify_exec id request), hv⟩

end Gat
end TreeCalculus
