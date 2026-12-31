/-
# Actual repeated private presentation changes with a threaded allowance

The two private presentations differ by a new nullary operation. Forward
migration installs that capability; backward migration maps it to zero. Both
checked regular morphisms fix the protected two-value interface. The update
program consumes the predecessor allowance and proof from its actual input,
checks the migrated proof, and retains the old labelled certificate.

Not proved here: monotone unbounded growth of private signatures, arbitrary
updates, global unforgeability of tokens, all-raw terminal-state validity,
modal cooperation, heap bounds or external communication correspondence. This source is a new
UNCOMPILED continuation; the four cycle-2 modules remain frozen.
-/
import TreeCalculus.GatNetworkPushCompatibility

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def gnpRepeatPres (phase : Bool) : Pres :=
  if phase then gnpChangedPres ++ [.op [] gnpSort] else gnpChangedPres

def gnpRepeatMorph (phase : Bool) : GmMorph :=
  gmIdM gnpChangedPres ++ if phase then [.op gnpZero] else []

def gnpRepeatDs (phase : Bool) : List Deriv :=
  gmInclD (gnpRepeatPres (!phase)) gnpChangedPres ++
    if phase then [tmD (gnpRepeatPres (!phase)) [] gnpZero] else []

theorem gnpRepeat_scoped (phase : Bool) : (gnpRepeatPres phase).scoped = true := by
  cases phase <;> decide +kernel

theorem gnpRepeat_morphism_checked (phase : Bool) :
    gmCheck (gnpRepeatPres phase) (gnpRepeatPres (!phase))
      (gnpRepeatMorph phase) (gnpRepeatDs phase) = true := by
  cases phase <;> decide +kernel

theorem gnpRepeat_regular (phase : Bool) :
    gmRegular (gnpRepeatPres phase) (gnpRepeatDs phase) = true := by
  cases phase <;> decide +kernel

theorem gnpRepeat_protected (phase bit : Bool) :
    gmJ (gnpRepeatMorph phase) (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases phase <;> cases bit <;> rfl

def gnpRepeatD (phase bit : Bool) (d : Deriv) : Deriv :=
  gmD (gnpRepeatPres phase) (gnpRepeatPres (!phase))
    (gnpRepeatMorph phase) (gnpRepeatDs phase) (gnpReceivedJ bit) d

theorem gnpRepeatD_checked (phase bit : Bool) (d : Deriv)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    check (gnpRepeatPres (!phase)) (gnpReceivedJ bit) (gnpRepeatD phase bit d) = true := by
  have h := gmD_ok (gnpRepeat_scoped phase) (gnpRepeat_scoped (!phase))
    (gnpRepeat_morphism_checked phase) (gnpRepeat_regular phase) d hc
    (show gmArgsOK (gnpReceivedJ bit) from by cases bit <;> trivial)
  rwa [gnpRepeat_protected phase bit] at h

def gnpRepeatPrivateJ : Judgement := .tm [] (.op 4 []) gnpSort

theorem gnpRepeat_private_check (phase : Bool) :
    check (gnpRepeatPres phase) gnpRepeatPrivateJ gnpSourceD = phase := by
  cases phase <;> decide +kernel

/-- Genuine strict gain at the forward edge; reverse migration forgets it. -/
theorem gnpRepeat_private_gain :
    check (gnpRepeatPres false) gnpRepeatPrivateJ gnpSourceD = false ∧
    check (gnpRepeatPres true) gnpRepeatPrivateJ gnpSourceD = true ∧
    gmJ (gnpRepeatMorph true) gnpRepeatPrivateJ = .tm [] gnpZero gnpSort := by
  exact ⟨gnpRepeat_private_check false, gnpRepeat_private_check true, rfl⟩

theorem gnpRepeat_model (phase : Bool) : gnpReceiverModel.IsModel (gnpRepeatPres phase) := by
  cases phase
  · exact gnpReceiverModel_valid true
  · intro k D hk
    have hm := List.mem_of_getElem? hk
    simp only [gnpRepeatPres, ite_true, gnpChangedPres, gnpReceiverPres,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · trivial
    all_goals intro ρ hρ; trivial

theorem gnpRepeat_semantic_distinction (phase : Bool) :
    ¬ Derivable (gnpRepeatPres phase)
      (.tmEq [] (gnpReceiverTerm false) (gnpReceiverTerm true) gnpSort) := by
  intro h
  have hs := SetModel.gat_sound (gnpRepeat_scoped phase) (gnpRepeat_model phase) h
  have he := (hs [] (by trivial)).2
  rw [(gnpProtected_semantics false).2, (gnpProtected_semantics true).2] at he
  cases he

def gnpRepeatForeignDs (phase : Bool) : List Deriv :=
  [sortD (gnpRepeatPres phase) [] gnpSort,
   tmD (gnpRepeatPres phase) [] gnpZero,
   tmD (gnpRepeatPres phase) [] (gnpNeg gnpZero)]

theorem gnpRepeat_foreign_checked (phase : Bool) :
    gmCheck gnpSourcePres (gnpRepeatPres phase) gnpForeignMorph (gnpRepeatForeignDs phase) = true := by
  cases phase <;> decide +kernel

theorem gnpRepeat_foreign_regular (phase : Bool) :
    gmRegular gnpSourcePres (gnpRepeatForeignDs phase) = true := by
  cases phase <;> decide +kernel

def gnpRepeatReceivedD (phase bit : Bool) : Deriv :=
  gmD gnpSourcePres (gnpRepeatPres phase) gnpForeignMorph (gnpRepeatForeignDs phase)
    (gnpSourceJ bit) gnpSourceD

theorem gnpRepeat_received_checked (phase bit : Bool) :
    check (gnpRepeatPres phase) (gnpReceivedJ bit) (gnpRepeatReceivedD phase bit) = true :=
  gmD_ok gnpSource_scoped (gnpRepeat_scoped phase) (gnpRepeat_foreign_checked phase)
    (gnpRepeat_foreign_regular phase) gnpSourceD (gnpSource_checked bit) trivial

def gnpRepeatReceipt (phase : Bool) : Tree :=
  r15NetReceiver gnpSourcePres (gnpRepeatPres phase) gnpForeignMorph (gnpRepeatForeignDs phase)

def gnpRepeatObserve (phase : Bool) : Tree :=
  gfbComp gnpTaskCode (gnpCheckKeep (gnpRepeatReceipt phase))

theorem gnpRepeat_observe_exec (phase bit : Bool) (d : Deriv)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    ∃ w, Tree.EvalC (gnpRepeatObserve phase) (r15NetProofPair (gnpReceivedJ bit) d)
      (gnpAnswer bit) (w + gnpTaskCost bit + 20) := by
  obtain ⟨w, hw⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres phase)
    gnpForeignMorph (gnpRepeatForeignDs phase) (gnpReceivedJ bit) d
  rw [hc] at hw
  exact ⟨w, (r15NetCompose_cost (gnpCheckKeep_yes hw) (gnpTask_exec bit d)).cast (by omega)⟩

def gnpRepeatForeign (phase : Bool) : Tree :=
  r15NetTranslate gnpSourcePres (gnpRepeatPres phase) gnpForeignMorph (gnpRepeatForeignDs phase)

def gnpRepeatExchange (phase : Bool) : Tree :=
  gfbComp (gnpRepeatObserve phase) (gfbComp (gnpRepeatForeign phase) gnpSend)

theorem gnpRepeat_exchange_exec (phase bit : Bool) (history : Tree) :
    ∃ u w, Tree.EvalC (gnpRepeatExchange phase) (gnpPrivateInput bit history) (gnpAnswer bit)
      (u + w + gnpTaskCost bit + 33) := by
  obtain ⟨u, hu⟩ := r15NetTranslate_total gnpSourcePres (gnpRepeatPres phase)
    gnpForeignMorph (gnpRepeatForeignDs phase) (gnpSourceJ bit) gnpSourceD
    (gnpSource_checked bit) (gnpRepeat_foreign_checked phase) (gnpRepeat_foreign_regular phase)
  obtain ⟨w, hw⟩ := gnpRepeat_observe_exec phase bit (gnpRepeatReceivedD phase bit)
    (gnpRepeat_received_checked phase bit)
  exact ⟨u, w, (r15NetCompose_cost (r15NetCompose_cost (gnpSend_exec bit history) hu) hw).cast (by omega)⟩

def gnpRepeatMeta (phase : Bool) : Tree :=
  .fork (gtBool phase) (.fork (gtPres (gnpRepeatPres phase))
    (.fork (gnpRepeatReceipt phase) (gnpRepeatExchange phase)))

abbrev gnpRepeatEvidence := Bool × Bool × Deriv

def gnpRepeatEvidenceCode (e : gnpRepeatEvidence) : Tree :=
  .fork (gtBool e.1) (r15NetProofPair (gnpReceivedJ e.2.1) e.2.2)

def gnpRepeatHistoryCode (history : List gnpRepeatEvidence) : Tree :=
  Tree.encEnv (history.map gnpRepeatEvidenceCode)

/-- Current installed metadata, remaining allowance, actual current proof,
and labelled retained evidence. No assumed correctness or cost fields. -/
def gnpRepeatConfig (phase bit : Bool) (tokens : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence) : Tree :=
  .fork (.fork (gnpRepeatMeta phase) (Tree.num tokens))
    (.fork (r15NetProofPair (gnpReceivedJ bit) d) (gnpRepeatHistoryCode history))

def gnpRepeatBase : Nat := guProg.length

def gnpRepeatScanF : Tree.FO :=
  .case (.var 0) (.stem .leaf) (.call gnpRepeatBase (.var 0)) .leaf

def gnpRepeatTxIndex (phase : Bool) : Nat := gnpRepeatBase + if phase then 2 else 1

def gnpRepeatStepIndex (phase : Bool) : Nat := gnpRepeatBase + if phase then 4 else 3

/-- Environment after the final successful check:
leaf, new d, new J, leaf, leaf, actual allowance tail, old history,
old proof pair, old allowance, old metadata, old rest, old frame, old config. -/
def gnpRepeatFinishF (phase : Bool) : Tree.FO :=
  .fork (.fork (Tree.quoteFO (gnpRepeatMeta (!phase))) (.var 5))
    (.fork (.fork (.var 2) (.var 1))
      (.fork (.fork (Tree.quoteFO (gtBool phase)) (.var 7)) (.var 6)))

def gnpRepeatStepF (phase : Bool) : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 2) .leaf
          (.case (.call gnpRepeatBase (.var 0)) .leaf
            (.case (.call 0 (.fork (.var 5) (Tree.quoteFO (gnpRepeatMeta phase)))) .leaf
              (.case (.call (gnpRepeatTxIndex phase) (.var 4)) .leaf .leaf
                (.case (.call 5 (.fork (Tree.quoteFO (gtPres (gnpRepeatPres (!phase))))
                  (.fork (.var 1) (.var 0)))) .leaf (gnpRepeatFinishF phase) .leaf))
              .leaf)
            .leaf)
          .leaf)))

/-- Read the phase out of the actual installed metadata; each branch then
authenticates the entire metadata and consumes that configuration's token. -/
def gnpRepeatSelectF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 1) .leaf .leaf
        (.case (.var 1) (.call (gnpRepeatStepIndex false) (.var 6))
          (.case (.var 0) (.call (gnpRepeatStepIndex true) (.var 7)) .leaf .leaf) .leaf)))

/-- One fixed recursive program will generate the finite history internally.
Zero allowance terminates; a positive allowance runs the actual selector
and feeds its complete returned configuration to this same loop. -/
def gnpRepeatLoopF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 0) (.var 4)
        (.call (gnpRepeatBase + 6) (.call (gnpRepeatBase + 5) (.var 5))) .leaf))

def gnpRepeatProg : List Tree.FO :=
  guProg ++ [gnpRepeatScanF,
    r15NetTranslateF (gnpRepeatPres false) (gnpRepeatPres true) (gnpRepeatMorph false) (gnpRepeatDs false),
    r15NetTranslateF (gnpRepeatPres true) (gnpRepeatPres false) (gnpRepeatMorph true) (gnpRepeatDs true),
    gnpRepeatStepF false, gnpRepeatStepF true, gnpRepeatSelectF, gnpRepeatLoopF]

def gnpRepeatStep : Tree := Tree.fxEntry gnpRepeatProg (gnpRepeatBase + 5)

def gnpRepeatLoop : Tree := Tree.fxEntry gnpRepeatProg (gnpRepeatBase + 6)

theorem gnpRepeat_scan_slot : gnpRepeatProg[gnpRepeatBase]? = some gnpRepeatScanF := by rfl

theorem gnpRepeat_tx_slot (phase : Bool) :
    gnpRepeatProg[gnpRepeatTxIndex phase]? = some
      (r15NetTranslateF (gnpRepeatPres phase) (gnpRepeatPres (!phase))
        (gnpRepeatMorph phase) (gnpRepeatDs phase)) := by cases phase <;> rfl

theorem gnpRepeat_step_slot (phase : Bool) :
    gnpRepeatProg[gnpRepeatStepIndex phase]? = some (gnpRepeatStepF phase) := by cases phase <;> rfl

theorem gnpRepeat_select_slot :
    gnpRepeatProg[gnpRepeatBase + 5]? = some gnpRepeatSelectF := by rfl

theorem gnpRepeat_loop_slot :
    gnpRepeatProg[gnpRepeatBase + 6]? = some gnpRepeatLoopF := by rfl

theorem gnpRepeat_lift {env : List Tree} {e : Tree.FO} {r : Tree}
    (h : Tree.Run guProg env e r) : Tree.Run gnpRepeatProg env e r := by
  induction h with
  | var h => exact .var h
  | leaf => exact .leaf
  | stem _ ih => exact .stem ih
  | fork _ _ ia ib => exact .fork ia ib
  | caseLeaf _ _ ia ib => exact .caseLeaf ia ib
  | caseStem _ _ ia ib => exact .caseStem ia ib
  | caseFork _ _ ia ib => exact .caseFork ia ib
  | call _ hf _ ia ib =>
    apply Tree.Run.call ia _ ib
    unfold gnpRepeatProg
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hf).1]
    exact hf

theorem gnpRepeat_scan_run (n : Nat) :
    Tree.Run gnpRepeatProg [Tree.num n] gnpRepeatScanF Tree.tt := by
  induction n with
  | zero => exact .caseLeaf (.var rfl) (.stem .leaf)
  | succ n ih => exact .caseStem (.var rfl) (.call (.var rfl) gnpRepeat_scan_slot ih)

theorem gnpRepeat_translate_run (phase bit : Bool) (d : Deriv)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    Tree.Run gnpRepeatProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF (gnpRepeatPres phase) (gnpRepeatPres (!phase))
        (gnpRepeatMorph phase) (gnpRepeatDs phase))
      (r15NetProofPair (gnpReceivedJ bit) (gnpRepeatD phase bit d)) := by
  have hs := gnpRepeat_lift (guChk_run (gnpRepeatPres phase) (gnpReceivedJ bit) d)
  rw [hc] at hs
  have hm := gnpRepeat_lift (guCheck_run (gnpRepeatPres phase) (gnpRepeatPres (!phase))
    (gnpRepeatMorph phase) (gnpRepeatDs phase))
  rw [gnpRepeat_morphism_checked phase] at hm
  have hr := gnpRepeat_lift (guReg_run (gnpRepeatPres phase) (gnpRepeatDs phase))
  rw [gnpRepeat_regular phase] at hr
  have hj := gnpRepeat_lift (guJ_run (gnpRepeatMorph phase) (gnpReceivedJ bit))
  rw [gnpRepeat_protected phase bit] at hj
  have hd := gnpRepeat_lift (guD_run (gnpRepeatPres phase) (gnpRepeatPres (!phase))
    (gnpRepeatMorph phase) (gnpRepeatDs phase) d (gnpReceivedJ bit))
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

theorem gnpRepeat_stage_run (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    Tree.Run gnpRepeatProg [gnpRepeatConfig phase bit (n + 1) d history] (gnpRepeatStepF phase)
      (gnpRepeatConfig (!phase) bit n (gnpRepeatD phase bit d) ((phase, bit, d) :: history)) := by
  have ht := gnpRepeat_translate_run phase bit d hc
  have hr := gnpRepeat_lift (guChk_run (gnpRepeatPres (!phase)) (gnpReceivedJ bit) (gnpRepeatD phase bit d))
  rw [gnpRepeatD_checked phase bit d hc] at hr
  have he := gnpRepeat_lift (gu_lift (gtEq_run (gnpRepeatMeta phase) (gnpRepeatMeta phase)))
  rw [decide_eq_true (rfl : gnpRepeatMeta phase = gnpRepeatMeta phase)] at he
  unfold gnpRepeatStepF gnpRepeatConfig
  simp only [gnpRepeatHistoryCode, List.map_cons, Tree.encEnv]
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gnpRepeat_scan_slot (gnpRepeat_scan_run n))
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
  · apply Tree.Run.caseFork (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_tx_slot phase) ht)
    apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
        (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr
    · unfold gnpRepeatFinishF
      exact Tree.Run.fork
        (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
        (Tree.Run.fork (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))
          (Tree.Run.fork (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl)) (Tree.Run.var rfl)))

theorem gnpRepeat_select_run (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    Tree.Run gnpRepeatProg [gnpRepeatConfig phase bit (n + 1) d history] gnpRepeatSelectF
      (gnpRepeatConfig (!phase) bit n (gnpRepeatD phase bit d) ((phase, bit, d) :: history)) := by
  have hs := gnpRepeat_stage_run phase bit n d history hc
  unfold gnpRepeatSelectF gnpRepeatConfig gnpRepeatMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases phase
  · apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot false) hs
  · apply Tree.Run.caseStem (Tree.Run.var rfl)
    apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot true) hs

/-- One step consumes the actual serialized allowance tail and retains the
actual old certificate with its presentation label. -/
theorem gnpRepeat_step_exec (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    ∃ u, Tree.EvalC gnpRepeatStep (gnpRepeatConfig phase bit (n + 1) d history)
      (gnpRepeatConfig (!phase) bit n (gnpRepeatD phase bit d) ((phase, bit, d) :: history)) u :=
  gnpEntry_exec gnpRepeat_select_slot (gnpRepeat_select_run phase bit n d history hc)

/-- Concrete compositional two-step theorem. The input of the second run is
literally the output of the first; neither state nor proof is reselected. -/
theorem gnpRepeat_two_steps (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = true) :
    let d1 := gnpRepeatD phase bit d
    let d2 := gnpRepeatD (!phase) bit d1
    ∃ u v,
      Tree.EvalC gnpRepeatStep (gnpRepeatConfig phase bit (n + 2) d history)
        (gnpRepeatConfig (!phase) bit (n + 1) d1 ((phase, bit, d) :: history)) u ∧
      Tree.EvalC gnpRepeatStep (gnpRepeatConfig (!phase) bit (n + 1) d1 ((phase, bit, d) :: history))
        (gnpRepeatConfig phase bit n d2 ((!phase, bit, d1) :: (phase, bit, d) :: history)) v ∧
      Tree.EvalC (gfbComp gnpRepeatStep gnpRepeatStep) (gnpRepeatConfig phase bit (n + 2) d history)
        (gnpRepeatConfig phase bit n d2 ((!phase, bit, d1) :: (phase, bit, d) :: history)) (u + v + 2) ∧
      check (gnpRepeatPres phase) (gnpReceivedJ bit) d2 = true := by
  dsimp only
  obtain ⟨u, hu⟩ := gnpRepeat_step_exec phase bit (n + 1) d history hc
  obtain ⟨v, hv⟩ := gnpRepeat_step_exec (!phase) bit n (gnpRepeatD phase bit d) ((phase, bit, d) :: history)
    (gnpRepeatD_checked phase bit d hc)
  have h2 := gnpRepeatD_checked (!phase) bit (gnpRepeatD phase bit d) (gnpRepeatD_checked phase bit d hc)
  simp only [Bool.not_not] at hv h2
  exact ⟨u, v, hu, hv, r15NetCompose_cost hu hv, h2⟩

theorem gnpRepeat_stage_zero (phase bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) :
    Tree.Run gnpRepeatProg [gnpRepeatConfig phase bit 0 d history] (gnpRepeatStepF phase) .leaf := by
  unfold gnpRepeatStepF gnpRepeatConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gnpRepeat_no_token (phase bit : Bool) (d : Deriv) (history : List gnpRepeatEvidence) :
    ∃ k, Tree.EvalC gnpRepeatStep (gnpRepeatConfig phase bit 0 d history) .leaf k := by
  apply gnpEntry_exec (P := gnpRepeatProg) (f := gnpRepeatBase + 5)
    (body := gnpRepeatSelectF) gnpRepeat_select_slot
  have hs := gnpRepeat_stage_zero phase bit d history
  unfold gnpRepeatSelectF gnpRepeatConfig gnpRepeatMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases phase
  · exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot false) hs)
  · exact Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot true) hs))

theorem gnpRepeat_malformed : ∃ k, Tree.EvalC gnpRepeatStep .leaf .leaf k :=
  gnpEntry_exec (P := gnpRepeatProg) (f := gnpRepeatBase + 5) (body := gnpRepeatSelectF)
    gnpRepeat_select_slot (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)

theorem gnpRepeat_translate_bad (phase bit : Bool) (d : Deriv)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = false) :
    Tree.Run gnpRepeatProg [r15NetProofPair (gnpReceivedJ bit) d]
      (r15NetTranslateF (gnpRepeatPres phase) (gnpRepeatPres (!phase))
        (gnpRepeatMorph phase) (gnpRepeatDs phase)) .leaf := by
  have hs := gnpRepeat_lift (guChk_run (gnpRepeatPres phase) (gnpReceivedJ bit) d)
  rw [hc] at hs
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
    (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

theorem gnpRepeat_stage_bad (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = false) :
    Tree.Run gnpRepeatProg [gnpRepeatConfig phase bit (n + 1) d history] (gnpRepeatStepF phase) .leaf := by
  have ht := gnpRepeat_translate_bad phase bit d hc
  have he := gnpRepeat_lift (gu_lift (gtEq_run (gnpRepeatMeta phase) (gnpRepeatMeta phase)))
  rw [decide_eq_true (rfl : gnpRepeatMeta phase = gnpRepeatMeta phase)] at he
  unfold gnpRepeatStepF gnpRepeatConfig
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.call (Tree.Run.var rfl) gnpRepeat_scan_slot (gnpRepeat_scan_run n))
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
  · exact Tree.Run.caseLeaf (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_tx_slot phase) ht) Tree.Run.leaf

theorem gnpRepeat_bad_certificate (phase bit : Bool) (n : Nat) (d : Deriv)
    (history : List gnpRepeatEvidence)
    (hc : check (gnpRepeatPres phase) (gnpReceivedJ bit) d = false) :
    ∃ k, Tree.EvalC gnpRepeatStep (gnpRepeatConfig phase bit (n + 1) d history) .leaf k := by
  apply gnpEntry_exec (P := gnpRepeatProg) (f := gnpRepeatBase + 5)
    (body := gnpRepeatSelectF) gnpRepeat_select_slot
  have hs := gnpRepeat_stage_bad phase bit n d history hc
  unfold gnpRepeatSelectF gnpRepeatConfig gnpRepeatMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases phase
  · exact Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot false) hs)
  · exact Tree.Run.caseStem (Tree.Run.var rfl) (Tree.Run.caseLeaf (Tree.Run.var rfl)
      (Tree.Run.call (Tree.Run.var rfl) (gnpRepeat_step_slot true) hs))

end Gat
end TreeCalculus
