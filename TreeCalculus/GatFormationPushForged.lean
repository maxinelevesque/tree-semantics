/-
# N5 push B (review R1, F4): forged-judgement regression for the paid retraction

The frozen `gfpRetract` checks that the CURRENT pair is valid in the current
installed presentation. It does not check that the judgement is a protected
received judgement `gnpReceivedJ bit`. This module states the consequence as
an executed Lean regression (a statement about the frozen program, which is
not modified).

Forged input: correct installed metadata `gnpSignalMeta c` and a funded
allowance, but the current pair is the PRIVATE task certificate
`gnpSignalPrivatePair c` (never received as a protected message). The frozen
retraction ADMITS it, debits one token, and returns a configuration of the
canonical base form whose current judgement is literally the protected
`gnpReceivedJ c` (`gfp_forged_judgement`), with a certificate that checks in
the base. The output therefore passes the accepted base invariant, even though
the input carried no received protected evidence (`gfp_forged_laundered`).

This is a regression control, NOT a proof of protected-only raw admission.
A protected-only Retract would need an executed check of the judgement (for
example `gtEq` against both `gnpReceivedJ` encodings) plus an all-raw
specification. Neither is supplied.
-/
import TreeCalculus.GatFormationPushRetract

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

theorem gfp_translate_run_any (choice : Bool) (J : Judgement) (d : Deriv)
    (hc : check (gnpSignalPres choice) J d = true) :
    Tree.Run gfpProg [r15NetProofPair J d]
      (r15NetTranslateF (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice))
      (r15NetProofPair (gmJ (gfpRetractMorph choice) J)
        (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d)) := by
  have hs := gfp_lift_gu (guChk_run (gnpSignalPres choice) J d)
  rw [hc] at hs
  have hm := gfp_lift_gu (guCheck_run (gnpSignalPres choice) gnpChangedPres
    (gfpRetractMorph choice) (gfpRetractDs choice))
  rw [gfp_retract_checked choice] at hm
  have hr := gfp_lift_gu (guReg_run (gnpSignalPres choice) (gfpRetractDs choice))
  rw [gfp_retract_regular choice] at hr
  have hj := gfp_lift_gu (guJ_run (gfpRetractMorph choice) J)
  have hd := gfp_lift_gu (guD_run (gnpSignalPres choice) gnpChangedPres
    (gfpRetractMorph choice) (gfpRetractDs choice) d J)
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

/-- The frozen retraction stage on an arbitrary current pair valid in the
current presentation (judgement not restricted to protected forms). -/
theorem gfp_retract_run_any (choice : Bool) (J : Judgement) (d : Deriv) (n : Nat) (hist : Tree)
    (hc : check (gnpSignalPres choice) J d = true)
    (ht : check gnpChangedPres (gmJ (gfpRetractMorph choice) J)
      (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d) = true) :
    Tree.Run gfpProg
      [.fork (.fork (gnpSignalMeta choice) (Tree.num (n + 1))) (.fork (r15NetProofPair J d) hist)]
      (gfpRetractF choice)
      (.fork (.fork (gnpRepeatMeta false) (Tree.num n))
        (.fork (r15NetProofPair (gmJ (gfpRetractMorph choice) J)
          (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d)) hist)) := by
  have htx := gfp_translate_run_any choice J d hc
  have hr := gfp_lift_gu (guChk_run gnpChangedPres (gmJ (gfpRetractMorph choice) J)
    (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d))
  rw [ht] at hr
  have he := gfp_lift_gu (gu_lift (gtEq_run (gnpSignalMeta choice) (gnpSignalMeta choice)))
  rw [decide_eq_true (rfl : gnpSignalMeta choice = gnpSignalMeta choice)] at he
  unfold gfpRetractF
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseStem (Tree.Run.var rfl)
  apply Tree.Run.caseStem
  · exact Tree.Run.call (Tree.Run.var rfl) (gfp_old_slot (gnpSignal_old_slot gnpRepeat_scan_slot))
      (gfp_lift (gnpSignal_lift (gnpRepeat_scan_run n)))
  · apply Tree.Run.caseStem
    · exact Tree.Run.call (Tree.Run.fork (Tree.Run.var rfl) (Tree.quoteFO_run _ _ _)) rfl he
    · apply Tree.Run.caseFork (Tree.Run.call (Tree.Run.var rfl) (gfp_tx_slot choice) htx)
      apply Tree.Run.caseStem
      · exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
          (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hr
      · unfold gfpRetractFinishF
        exact Tree.Run.fork
          (Tree.Run.fork (Tree.quoteFO_run _ _ _) (Tree.Run.var rfl))
          (Tree.Run.fork (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl)) (Tree.Run.var rfl))

theorem gfp_retract_exec_any (choice : Bool) (J : Judgement) (d : Deriv) (n : Nat) (hist : Tree)
    (hc : check (gnpSignalPres choice) J d = true)
    (ht : check gnpChangedPres (gmJ (gfpRetractMorph choice) J)
      (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d) = true) :
    ∃ k, Tree.EvalC gfpRetract
      (.fork (.fork (gnpSignalMeta choice) (Tree.num (n + 1))) (.fork (r15NetProofPair J d) hist))
      (.fork (.fork (gnpRepeatMeta false) (Tree.num n))
        (.fork (r15NetProofPair (gmJ (gfpRetractMorph choice) J)
          (gmD (gnpSignalPres choice) gnpChangedPres (gfpRetractMorph choice) (gfpRetractDs choice) J d)) hist)) k := by
  have hs := gfp_retract_run_any choice J d n hist hc ht
  apply gnpEntry_exec gfp_select_slot
  unfold gfpRetractSelectF gnpSignalMeta
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  cases choice
  · apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot false) hs
  · apply Tree.Run.caseStem (Tree.Run.var rfl)
    apply Tree.Run.caseLeaf (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.var rfl) (gfp_retract_slot true) hs

/-! ## The forged instance -/

/-- Retraction maps the private task judgement onto a protected judgement. -/
theorem gfp_forged_judgement (c : Bool) :
    gmJ (gfpRetractMorph c) (gnpSignalPrivateJ c) = gnpReceivedJ c := by
  cases c <;> rfl

def gfpForgedD (c : Bool) : Deriv :=
  gmD (gnpSignalPres c) gnpChangedPres (gfpRetractMorph c) (gfpRetractDs c)
    (gnpSignalPrivateJ c) (gnpSignalPrivateD c)

theorem gfp_forged_check_raw (c : Bool) :
    check gnpChangedPres (gmJ (gfpRetractMorph c) (gnpSignalPrivateJ c)) (gfpForgedD c) = true :=
  gmD_ok (gnpSignal_scoped c) (gnpRepeat_scoped false) (gfp_retract_checked c) (gfp_retract_regular c)
    (gnpSignalPrivateD c) (gnpSignal_private_self c) (show gmArgsOK (gnpSignalPrivateJ c) from trivial)

/-- Forged installed state: correct metadata and allowance, but the current
pair is the private task certificate, not received protected evidence. -/
def gfpForgedConfig (c : Bool) (n : Nat) (history : List gnpRepeatEvidence) : Tree :=
  .fork (.fork (gnpSignalMeta c) (Tree.num (n + 1)))
    (.fork (gnpSignalPrivatePair c) (gnpRepeatHistoryCode history))

/-- Regression: the frozen paid retraction admits the forged state and returns
a canonical base configuration with protected judgement `gnpReceivedJ c` and a
certificate valid in the base. -/
theorem gfp_forged_laundered (c : Bool) (n : Nat) (history : List gnpRepeatEvidence) :
    (∃ k, Tree.EvalC gfpRetract (gfpForgedConfig c n history)
      (gnpRepeatConfig false c n (gfpForgedD c) history) k) ∧
    check gnpChangedPres (gnpReceivedJ c) (gfpForgedD c) = true := by
  have ht := gfp_forged_check_raw c
  have h := gfp_retract_exec_any c (gnpSignalPrivateJ c) (gnpSignalPrivateD c) n
    (gnpRepeatHistoryCode history) (gnpSignal_private_self c) ht
  rw [gfp_forged_judgement] at h ht
  exact ⟨h, ht⟩

end Gat
end TreeCalculus
