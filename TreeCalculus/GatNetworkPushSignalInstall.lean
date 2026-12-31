/-
# Checked primitive installation and use of the returned capability

Each branch validates the actual old metadata, consumes the actual allowance
tail, executes the native source/morphism/regularity checks and migration,
checks the migrated proof, and installs its new receipt and capability code.
The task program returns a checked use of the private operation. Arbitrary
private facts are not inferred from a term-formation request.

Not proved here: all-raw history authentication, physical linearity or global
unforgeability of the serialized allowance, unrestricted installation,
monotone update histories or external communication correspondence. This source is UNCOMPILED.
-/
import TreeCalculus.GatNetworkPushSignalInterface

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpSignalReceipt (choice : Bool) : Tree :=
  r15NetReceiver gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice)

def gnpSignalCapability (choice : Bool) : Tree :=
  gfbComp (gnpCheckKeep (gnpSignalReceipt choice)) (.fork .leaf (gnpSignalPrivatePair choice))

theorem gnpSignal_capability_exec (choice : Bool) (input : Tree) :
    ∃ u, Tree.EvalC (gnpSignalCapability choice) input (gnpSignalPrivatePair choice) (u + 16) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres choice)
    gnpSignalMorph (gnpSignalDs choice) (gnpSignalPrivateJ choice) (gnpSignalPrivateD choice)
  rw [gnpSignal_private_self choice] at hu
  exact ⟨u, (r15NetCompose_cost (Tree.EvalC.k (gnpSignalPrivatePair choice) input)
    (gnpCheckKeep_yes hu)).cast (by omega)⟩

def gnpSignalMeta (choice : Bool) : Tree :=
  .fork (gtBool choice) (.fork (gtPres (gnpSignalPres choice))
    (.fork (gnpSignalReceipt choice) (gnpSignalCapability choice)))

def gnpSignalConfig (choice bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) : Tree :=
  .fork (.fork (gnpSignalMeta choice) (Tree.num tokens))
    (.fork (r15NetProofPair (gnpReceivedJ bit) d) (gnpRepeatHistoryCode history))

structure gnpSignalData where
  choice : Bool
  bit : Bool
  certificate : Deriv
  history : List gnpRepeatEvidence

def gnpSignalDataCode (tokens : Nat) (s : gnpSignalData) : Tree :=
  gnpSignalConfig s.choice s.bit tokens s.certificate s.history

def gnpSignalAfter (choice bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) : gnpSignalData :=
  ⟨choice, bit, gnpSignalD choice bit d, (false, bit, d) :: history⟩

def gnpSignalInvariant (s : gnpSignalData) : Prop :=
  check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate = true ∧
  ∀ e ∈ s.history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true

theorem gnpSignal_after_invariant (choice bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true)
    (hh : ∀ e ∈ history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) :
    gnpSignalInvariant (gnpSignalAfter choice bit d history) := by
  constructor
  · exact gnpSignalD_checked choice bit d hc
  · intro e he
    change e ∈ (false, bit, d) :: history at he
    rcases List.mem_cons.1 he with rfl | he
    · exact hc
    · exact hh e he

def gnpSignalBase : Nat := gnpRepeatProg.length

def gnpSignalTxIndex (choice : Bool) : Nat := gnpSignalBase + if choice then 1 else 0

def gnpSignalInstallIndex (choice : Bool) : Nat := gnpSignalBase + if choice then 3 else 2

def gnpSignalFinishF (choice : Bool) : Tree.FO :=
  .fork (.fork (Tree.quoteFO (gnpSignalMeta choice)) (.var 5))
    (.fork (.fork (.var 2) (.var 1)) (.fork (.fork .leaf (.var 7)) (.var 6)))

/-- Environment indices follow the accepted repeated installer. Only the
selected target changes; the old frame, allowance and proof are actual input. -/
def gnpSignalInstallF (choice : Bool) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 2) .leaf
          (.case (.call gnpRepeatBase (.var 0)) .leaf
            (.case (.call 0 (.fork (.var 5) (Tree.quoteFO (gnpRepeatMeta false)))) .leaf
              (.case (.call (gnpSignalTxIndex choice) (.var 4)) .leaf .leaf
                (.case (.call 5 (.fork (Tree.quoteFO (gtPres (gnpSignalPres choice)))
                  (.fork (.var 1) (.var 0)))) .leaf (gnpSignalFinishF choice) .leaf))
              .leaf)
            .leaf)
          .leaf)))

def gnpSignalProg : List Tree.FO :=
  gnpRepeatProg ++
    [r15NetTranslateF gnpChangedPres (gnpSignalPres false) gnpSignalMorph (gnpSignalDs false),
     r15NetTranslateF gnpChangedPres (gnpSignalPres true) gnpSignalMorph (gnpSignalDs true),
     gnpSignalInstallF false, gnpSignalInstallF true]

def gnpSignalInstall (choice : Bool) : Tree := Tree.fxEntry gnpSignalProg (gnpSignalInstallIndex choice)

theorem gnpSignal_old_slot {f : Nat} {body : Tree.FO}
    (hf : gnpRepeatProg[f]? = some body) : gnpSignalProg[f]? = some body := by
  unfold gnpSignalProg
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
  exact hf

theorem gnpSignal_lift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run gnpRepeatProg env e r) : Tree.Run gnpSignalProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib => exact .call ia (gnpSignal_old_slot hf) ib

theorem gnpSignal_tx_slot (choice : Bool) :
    gnpSignalProg[gnpSignalTxIndex choice]? = some
      (r15NetTranslateF gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice)) := by
  cases choice <;> rfl

theorem gnpSignal_install_slot (choice : Bool) :
    gnpSignalProg[gnpSignalInstallIndex choice]? = some (gnpSignalInstallF choice) := by
  cases choice <;> rfl

theorem gnpSignal_translate_run (choice bit : Bool) (d : Deriv)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    Tree.Run gnpSignalProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice))
      (r15NetProofPair (gnpReceivedJ bit) (gnpSignalD choice bit d)) := by
  have hs := gnpSignal_lift (gnpRepeat_lift (guChk_run gnpChangedPres (gnpReceivedJ bit) d))
  rw [hc] at hs
  have hm := gnpSignal_lift (gnpRepeat_lift (guCheck_run gnpChangedPres (gnpSignalPres choice)
    gnpSignalMorph (gnpSignalDs choice)))
  rw [gnpSignal_morphism_checked choice] at hm
  have hr := gnpSignal_lift (gnpRepeat_lift (guReg_run gnpChangedPres (gnpSignalDs choice)))
  rw [gnpSignal_regular choice] at hr
  have hj := gnpSignal_lift (gnpRepeat_lift (guJ_run gnpSignalMorph (gnpReceivedJ bit)))
  rw [gnpSignal_protected bit] at hj
  have hd := gnpSignal_lift (gnpRepeat_lift (guD_run gnpChangedPres (gnpSignalPres choice)
    gnpSignalMorph (gnpSignalDs choice) d (gnpReceivedJ bit)))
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

theorem gnpSignal_install_run (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    Tree.Run gnpSignalProg [gnpRepeatConfig false bit (n + 1) d history] (gnpSignalInstallF choice)
      (gnpSignalDataCode n (gnpSignalAfter choice bit d history)) := by
  have ht := gnpSignal_translate_run choice bit d hc
  have hr := gnpSignal_lift (gnpRepeat_lift
    (guChk_run (gnpSignalPres choice) (gnpReceivedJ bit) (gnpSignalD choice bit d)))
  rw [gnpSignalD_checked choice bit d hc] at hr
  have he := gnpSignal_lift (gnpRepeat_lift (gu_lift (gtEq_run (gnpRepeatMeta false) (gnpRepeatMeta false))))
  rw [decide_eq_true (rfl : gnpRepeatMeta false = gnpRepeatMeta false)] at he
  unfold gnpSignalInstallF gnpRepeatConfig gnpSignalDataCode gnpSignalAfter gnpSignalConfig
  simp only [gnpRepeatHistoryCode, List.map_cons, Tree.encEnv]
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.var rfl) (gnpSignal_old_slot gnpRepeat_scan_slot)
      (gnpSignal_lift (gnpRepeat_scan_run n))
  · apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
    · apply Tree.Run.caseFork (Tree.Run.call (Tree.Run.var rfl) (gnpSignal_tx_slot choice) ht)
      apply Tree.Run.caseStem
      · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr
      · unfold gnpSignalFinishF
        exact Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
          (Tree.Run.fork (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))
            (Tree.Run.fork (Tree.Run.fork Tree.Run.leaf (Tree.Run.var rfl)) (Tree.Run.var rfl)))

theorem gnpSignal_install_exec (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = true) :
    ∃ k, Tree.EvalC (gnpSignalInstall choice) (gnpRepeatConfig false bit (n + 1) d history)
      (gnpSignalDataCode n (gnpSignalAfter choice bit d history)) k :=
  gnpEntry_exec (gnpSignal_install_slot choice) (gnpSignal_install_run choice bit n d history hc)

theorem gnpSignal_no_allowance (choice bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) :
    ∃ k, Tree.EvalC (gnpSignalInstall choice) (gnpRepeatConfig false bit 0 d history) .leaf k := by
  apply gnpEntry_exec (gnpSignal_install_slot choice)
  unfold gnpSignalInstallF gnpRepeatConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gnpSignal_malformed (choice : Bool) :
    ∃ k, Tree.EvalC (gnpSignalInstall choice) .leaf .leaf k :=
  gnpEntry_exec (gnpSignal_install_slot choice) (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)

theorem gnpSignal_translate_bad (choice bit : Bool) (d : Deriv)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = false) :
    Tree.Run gnpSignalProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF gnpChangedPres (gnpSignalPres choice) gnpSignalMorph (gnpSignalDs choice)) .leaf := by
  have hs := gnpSignal_lift (gnpRepeat_lift (guChk_run gnpChangedPres (gnpReceivedJ bit) d))
  rw [hc] at hs
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

theorem gnpSignal_bad_certificate (choice bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check gnpChangedPres (gnpReceivedJ bit) d = false) :
    ∃ k, Tree.EvalC (gnpSignalInstall choice) (gnpRepeatConfig false bit (n + 1) d history) .leaf k := by
  have ht := gnpSignal_translate_bad choice bit d hc
  have he := gnpSignal_lift (gnpRepeat_lift (gu_lift (gtEq_run (gnpRepeatMeta false) (gnpRepeatMeta false))))
  rw [decide_eq_true (rfl : gnpRepeatMeta false = gnpRepeatMeta false)] at he
  apply gnpEntry_exec (gnpSignal_install_slot choice)
  unfold gnpSignalInstallF gnpRepeatConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.var rfl) (gnpSignal_old_slot gnpRepeat_scan_slot)
      (gnpSignal_lift (gnpRepeat_scan_run n))
  · apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
    · exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.var rfl) (gnpSignal_tx_slot choice) ht) Tree.Run.leaf

def gnpSignalGetMeta : Tree := gnpRepeatGetMeta
def gnpSignalGetReceipt : Tree := gnpRepeatGetReceipt
def gnpSignalGetPair : Tree := gnpRepeatGetPair
def gnpSignalGetCapability : Tree := gnpRepeatGetExchange

theorem gnpSignal_get_meta (s : gnpSignalData) (tokens : Nat) :
    Tree.EvalC gnpSignalGetMeta (gnpSignalDataCode tokens s) (gnpSignalMeta s.choice) 8 :=
  r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)

theorem gnpSignal_get_receipt (s : gnpSignalData) (tokens : Nat) :
    Tree.EvalC gnpSignalGetReceipt (gnpSignalDataCode tokens s) (gnpSignalReceipt s.choice) 29 :=
  r15NetCompose_cost (gnpSignal_get_meta s tokens)
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _))

theorem gnpSignal_get_capability (s : gnpSignalData) (tokens : Nat) :
    Tree.EvalC gnpSignalGetCapability (gnpSignalDataCode tokens s) (gnpSignalCapability s.choice) 32 :=
  r15NetCompose_cost (gnpSignal_get_meta s tokens)
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcSnd _ _))

theorem gnpSignal_get_pair (s : gnpSignalData) (tokens : Nat) :
    Tree.EvalC gnpSignalGetPair (gnpSignalDataCode tokens s) (r15NetProofPair (gnpReceivedJ s.bit) s.certificate) 11 :=
  r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)

def gnpSignalCheckCurrent : Tree := .fork (.stem gnpSignalGetReceipt) gnpSignalGetPair

theorem gnpSignal_check_current (s : gnpSignalData) (tokens : Nat) (h : gnpSignalInvariant s) :
    ∃ u, Tree.EvalC gnpSignalCheckCurrent (gnpSignalDataCode tokens s) Tree.tt (u + 41) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres s.choice)
    gnpSignalMorph (gnpSignalDs s.choice) (gnpReceivedJ s.bit) s.certificate
  rw [h.1] at hu
  exact ⟨u, (Tree.EvalC.s (gnpSignal_get_receipt s tokens) (gnpSignal_get_pair s tokens) hu).cast (by omega)⟩

def gnpSignalObserveCurrent : Tree :=
  gfbComp gnpTaskCode (gfbComp gnpSignalGetPair (gnpCheckKeep gnpSignalCheckCurrent))

theorem gnpSignal_observe_current (s : gnpSignalData) (tokens : Nat) (h : gnpSignalInvariant s) :
    ∃ u, Tree.EvalC gnpSignalObserveCurrent (gnpSignalDataCode tokens s)
      (gnpAnswer s.bit) (u + gnpTaskCost s.bit + 74) := by
  obtain ⟨u, hu⟩ := gnpSignal_check_current s tokens h
  exact ⟨u, (r15NetCompose_cost
    (r15NetCompose_cost (gnpCheckKeep_yes hu) (gnpSignal_get_pair s tokens))
    (gnpTask_exec s.bit s.certificate)).cast (by omega)⟩

def gnpSignalUseCapability : Tree := .fork (.stem gnpSignalGetCapability) Tree.idT

theorem gnpSignal_use_capability (s : gnpSignalData) (tokens : Nat) :
    ∃ u, Tree.EvalC gnpSignalUseCapability (gnpSignalDataCode tokens s) (gnpSignalPrivatePair s.choice) (u + 53) := by
  obtain ⟨u, hu⟩ := gnpSignal_capability_exec s.choice (gnpSignalDataCode tokens s)
  exact ⟨u, (Tree.EvalC.s (gnpSignal_get_capability s tokens) (gtiI_run _) hu).cast (by omega)⟩

/-- The task query is a post-installation observer. It is not an additional
pre-installation signal available to a policy in the erasure comparison. -/
def gnpSignalRequest (world : Bool) : Tree :=
  .fork (.stem gnpSignalGetReceipt) (.fork .leaf (gnpSignalPrivatePair world))

theorem gnpSignal_request_exec (s : gnpSignalData) (tokens : Nat) (world : Bool) :
    ∃ u, Tree.EvalC (gnpSignalRequest world) (gnpSignalDataCode tokens s)
      (gtBool (decide (s.choice = world))) (u + 31) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres s.choice)
    gnpSignalMorph (gnpSignalDs s.choice) (gnpSignalPrivateJ world) (gnpSignalPrivateD world)
  rw [gnpSignal_private_check] at hu
  exact ⟨u, (Tree.EvalC.s (gnpSignal_get_receipt s tokens)
    (Tree.EvalC.k (gnpSignalPrivatePair world) (gnpSignalDataCode tokens s)) hu).cast (by omega)⟩

theorem gnpSignal_request_iff (s : gnpSignalData) (tokens : Nat) (world : Bool) :
    (∃ k, Tree.EvalC (gnpSignalRequest world) (gnpSignalDataCode tokens s) Tree.tt k) ↔ s.choice = world := by
  obtain ⟨u, hu⟩ := gnpSignal_request_exec s tokens world
  constructor
  · rintro ⟨k, hk⟩
    have he := Tree.Eval.det hu.eval hk.eval
    have hb : decide (s.choice = world) = true := gnpAnswer_injective (congrArg Tree.stem he)
    exact of_decide_eq_true hb
  · intro he
    rw [decide_eq_true he] at hu
    exact ⟨u + 31, hu⟩

end Gat
end TreeCalculus
