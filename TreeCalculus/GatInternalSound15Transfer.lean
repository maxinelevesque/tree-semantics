/-
# Actual checked foreign translation authenticated by internal validity

The baseline runnable GAT translator computes the judgement and the SAME
derivation authenticated here. Source acceptance and checked regular
morphism evidence yield target acceptance; target internal soundness is
constructed from the target's explicit finite axiom-validity premise.
The example adds a binary operation and maps r to r composed with r.

Checker evaluation steps have the existing explicit gcChkB bound. All five
other stages have actual EvalC traces, charged separately, not a claim that
translation or code generation is free. Serialized certificate size is a
separate quantity from code numbers and evaluation steps.

Not proved here. A standalone arithmetic upper bound for translator steps,
allocation/live/peak storage, an internally quantified numeric soundness
recursor, item02's unintegrated finite-index network, an installation policy,
or an imported external communication adapter. No uncommitted sibling module is imported.
-/
import TreeCalculus.GatInternalSound15Examples
import TreeCalculus.GatInternalSound15Models
import TreeCalculus.GatUpd
import TreeCalculus.GatCostFO

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Stable baseline interface: authenticate the exact accepted P/J/d,
constructing the target internal function from its finite axiom guard. -/
def r15SoundAuthenticate {P : Pres} (hP : r15SoundGround P = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    {Γ : Ctx} {t u : Tm} {A : Srt} (d : Deriv) {steps : Nat}
    (run : Tree.EvalC gxCheckT (gtEnc P (.tmEq Γ t u A) d) Tree.tt steps) :
    gsa14NatImp g (r15SoundValid g M env P) (r15SoundEval g M env t) (r15SoundEval g M env u) :=
  r15SoundChecked hP hg M env hM he d (gxCheckT_tt.1 run.eval)

/-- Same-data authentication after the ACTUAL regular GAT translation. No
target acceptance or target semantic conclusion is an input. -/
def r15SoundForeignAuthentication {P Q : Pres} {F : GmMorph} {ds : List Deriv}
    (hP : P.scoped = true) (hQ : Q.scoped = true) (hGround : r15SoundGround Q = true)
    {g : Tm} (hg : GinT g Con) (M env : Nat → Tm)
    (hM : ∀ f, GinT (M f) (TmS g (gskNN g)))
    (he : ∀ i, GinT (env i) (TmS g (giNatTy g)))
    {Γ : Ctx} {t u : Tm} {A : Srt} (d : Deriv) {sourceSteps morphismSteps regularSteps : Nat}
    (source : Tree.EvalC gxCheckT (gtEnc P (.tmEq Γ t u A) d) Tree.tt sourceSteps)
    (morphism : Tree.EvalC guCheckT (guEncM P Q F ds) Tree.tt morphismSteps)
    (regular : Tree.EvalC guRegT (guEncR P ds) Tree.tt regularSteps) :
    gsa14NatImp g (r15SoundValid g M env Q)
      (r15SoundEval g M env (gmTm F t)) (r15SoundEval g M env (gmTm F u)) :=
  r15SoundChecked hGround hg M env hM he (gmD P Q F ds (.tmEq Γ t u A) d)
    (gmD_ok hP hQ (guCheckT_tt.1 morphism.eval) (guRegT_tt.1 regular.eval) d
      (gxCheckT_tt.1 source.eval) trivial)

/-- The concrete target has a newly admitted binary operation, at index six. -/
def r15SoundTargetP : Pres := r15SoundExampleP ++ [.op [r15SoundSort, r15SoundSort] r15SoundSort]

theorem r15SoundTarget_ground : r15SoundGround r15SoundTargetP = true := by decide +kernel
theorem r15SoundTarget_scoped : r15SoundTargetP.scoped = true := by decide +kernel
theorem r15SoundTarget_wfCheck : checkPres r15SoundTargetP (autoPres r15SoundTargetP) = true := by decide +kernel

/-- A nonidentity language map: r(x) becomes r(r(x)). -/
def r15SoundForeignF : GmMorph :=
  [.sort r15SoundSort, .op r15SoundZero, .op r15SoundOne, .op (r15SoundR (r15SoundR (v 0))), .none, .none]

def r15SoundTargetD0 : Deriv := .trans (r15SoundR r15SoundZero)
  (.opCong (eqsD r15SoundTargetP [] [axD r15SoundTargetP [] 4 []])) (axD r15SoundTargetP [] 4 [])

def r15SoundTargetD1 : Deriv := .trans (r15SoundR r15SoundZero)
  (.opCong (eqsD r15SoundTargetP [] [axD r15SoundTargetP [] 5 []])) (axD r15SoundTargetP [] 4 [])

def r15SoundForeignDs : List Deriv :=
  [sortD r15SoundTargetP [] r15SoundSort,
    tmD r15SoundTargetP [] r15SoundZero, tmD r15SoundTargetP [] r15SoundOne,
    tmD r15SoundTargetP [r15SoundSort] (r15SoundR (r15SoundR (v 0))), r15SoundTargetD0, r15SoundTargetD1]

theorem r15SoundForeign_checked : gmCheck r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs = true := by decide +kernel
theorem r15SoundForeign_regular : gmRegular r15SoundExampleP r15SoundForeignDs = true := by decide +kernel

def r15SoundReceivedJ : Judgement := gmJ r15SoundForeignF r15SoundExampleJ
def r15SoundReceivedD : Deriv := gmD r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs r15SoundExampleJ r15SoundExampleD

theorem r15SoundReceived_checked : check r15SoundTargetP r15SoundReceivedJ r15SoundReceivedD = true :=
  gmD_ok r15SoundExample_scoped r15SoundTarget_scoped r15SoundForeign_checked r15SoundForeign_regular
    r15SoundExampleD r15SoundExample_checked trivial

/-- The translated endpoint differs intensionally from its source. -/
theorem r15SoundReceived_endpoint : r15SoundReceivedJ =
    .tmEq [] (r15SoundR (r15SoundR (r15SoundR (r15SoundR r15SoundOne)))) r15SoundZero r15SoundSort := by rfl

theorem r15SoundReceived_changed : r15SoundReceivedJ ≠ r15SoundExampleJ := by
  rw [r15SoundReceived_endpoint]
  simp [r15SoundExampleJ, r15SoundR, r15SoundOne]

/-- A substituted endpoint cannot reuse the received proof's acceptance. -/
theorem r15SoundReceived_wrong_endpoint :
    check r15SoundTargetP r15SoundFalseJ r15SoundReceivedD = false := by decide +kernel

def r15SoundReceivedProof : gsa14NatImp Examples.TT.emp
    (r15SoundValid Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp) r15SoundTargetP)
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
      (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne))))
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
      (gmTm r15SoundForeignF r15SoundZero)) :=
  r15SoundChecked r15SoundTarget_ground ginT_emp _ _ (r15SoundExampleModel_typed ginT_emp false)
    (fun i => ginT_num ginT_emp i) r15SoundReceivedD r15SoundReceived_checked

def r15SoundReceivedPf : Tm := r15SoundReceivedProof.term

theorem r15SoundTarget_valid_compute {g : Tm} (hg : GinT g Con) :
    GinE (r15SoundValid g (r15SoundExampleModel g false) (r15SoundExampleEnv g) r15SoundTargetP)
      (ginTt g) (TmS g (ginBo g)) := by
  have hbs : ∀ b ∈ r15SoundExampleP.map (r15SoundAxiomGuard g (r15SoundExampleModel g false) (r15SoundExampleEnv g)),
      GinT b (TmS g (ginBo g)) := by
    intro b hb
    obtain ⟨D, _, rfl⟩ := List.mem_map.1 hb
    exact r15SoundAxiomGuard_typed hg _ _ (r15SoundExampleModel_typed hg false) (fun i => ginT_num hg i) D
  exact (r15SoundAnds_append_true hg _ hbs).trans (r15SoundExample_valid_compute hg false)

/-- Consume the displayed model-validity premise by an ACTUAL object proof.
The result is the transferred equation's internal identity, not just a
second conditional or a model-truth assertion. -/
def r15SoundReceivedIdentity : gsa14NatEq Examples.TT.emp
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
      (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne))))
    (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
      (gmTm r15SoundForeignF r15SoundZero)) := by
  have hV := r15SoundReceivedProof.guard
  have hp := ginConv ginT_emp (ginT_refl ginT_emp (ginT_bool ginT_emp) (ginT_true ginT_emp))
    (gsa14Truth_cong ginT_emp (r15SoundTarget_valid_compute ginT_emp)).symm
  exact gsa14NatImpApply ginT_emp r15SoundReceivedProof hp

/-- Actual check runs instantiate the generic interface on exactly the
data of the exported received proof; proof irrelevance removes only the
host proofs of the checks, not the translated syntax or certificate. -/
theorem r15SoundForeignAuthentication_sameData {s m r : Nat}
    (hs : Tree.EvalC gxCheckT (gtEnc r15SoundExampleP r15SoundExampleJ r15SoundExampleD) Tree.tt s)
    (hm : Tree.EvalC guCheckT (guEncM r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs) Tree.tt m)
    (hr : Tree.EvalC guRegT (guEncR r15SoundExampleP r15SoundForeignDs) Tree.tt r) :
    (r15SoundForeignAuthentication r15SoundExample_scoped r15SoundTarget_scoped r15SoundTarget_ground
      ginT_emp _ _ (r15SoundExampleModel_typed ginT_emp false) (fun i => ginT_num ginT_emp i)
      r15SoundExampleD hs hm hr).term = r15SoundReceivedPf := rfl

/-- A second exported internal sentence quantifies over the model and
assignment programs, and mentions the actual translated checker datum. -/
def r15SoundReceivedAllModelsPf : Tm :=
  r15SoundAllModelsPf r15SoundTarget_ground []
    (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne)))
    (gmTm r15SoundForeignF r15SoundZero) (gmSrt r15SoundForeignF r15SoundSort)
    r15SoundReceivedD (gskHt r15SoundReceivedD + 1) (Nat.lt_succ_self _)

theorem r15SoundReceivedAllModelsPf_typed : GinT r15SoundReceivedAllModelsPf
    (TmS Examples.TT.emp (r15SoundAllModelsTy r15SoundTargetP []
      (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne)))
      (gmTm r15SoundForeignF r15SoundZero) (gmSrt r15SoundForeignF r15SoundSort)
      r15SoundReceivedD (gskHt r15SoundReceivedD + 1))) :=
  r15SoundAllModelsPf_typed r15SoundTarget_ground [] _ _ _ r15SoundReceivedD _ (Nat.lt_succ_self _)

theorem r15SoundReceivedPf_typed : GinT r15SoundReceivedPf
    (TmS Examples.TT.emp (gsa14NatImpF Examples.TT.emp
      (r15SoundValid Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp) r15SoundTargetP)
      (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
        (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne))))
      (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
        (gmTm r15SoundForeignF r15SoundZero)))) := r15SoundReceivedProof.typed

/-- The internal soundness FUNCTION itself has an accepted original GAT
derivation. This checks its actual giPres typing judgement, not model truth. -/
theorem r15SoundReceivedPf_checkable : ∃ d : Deriv,
    check giPres (.tm [] r15SoundReceivedPf
      (TmS Examples.TT.emp (gsa14NatImpF Examples.TT.emp
        (r15SoundValid Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp) r15SoundTargetP)
        (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
          (gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne))))
        (r15SoundEval Examples.TT.emp (r15SoundExampleModel Examples.TT.emp false) (r15SoundExampleEnv Examples.TT.emp)
          (gmTm r15SoundForeignF r15SoundZero))))) d = true :=
  check_complete r15SoundReceivedPf_typed

def r15SoundReceivedCertificateSize : Nat := Tree.gcSz (gtDeriv r15SoundReceivedD)
def r15SoundReceivedCheckerBound : Nat := 437 * (gcChkB r15SoundTargetP r15SoundReceivedJ r15SoundReceivedD + 100) + 18

theorem r15SoundSource_height : gskHt r15SoundExampleD = 5 := by decide +kernel
theorem r15SoundReceived_height : gskHt r15SoundReceivedD = 10 := by decide +kernel
theorem r15SoundSource_certificate_size : Tree.gcSz (gtDeriv r15SoundExampleD) = 169 := by decide +kernel
theorem r15SoundReceived_certificate_size : r15SoundReceivedCertificateSize = 485 := by decide +kernel

/-- Two-argument congruence exercises arbitrary-arity list equality with
the ACTUAL received certificate as its first argument's evidence. -/
def r15SoundBinaryJ : Judgement := .tmEq []
  (.op 6 [gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne)), r15SoundOne])
  (.op 6 [r15SoundZero, r15SoundOne]) r15SoundSort

def r15SoundBinaryD : Deriv := .opCong
  (eqsD r15SoundTargetP [] [r15SoundReceivedD, reflD r15SoundTargetP [] r15SoundOne])

theorem r15SoundBinary_checked : check r15SoundTargetP r15SoundBinaryJ r15SoundBinaryD = true := by decide +kernel

def r15SoundBinaryAllModelsPf : Tm :=
  r15SoundAllModelsPf r15SoundTarget_ground []
    (.op 6 [gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne)), r15SoundOne])
    (.op 6 [r15SoundZero, r15SoundOne]) r15SoundSort r15SoundBinaryD (gskHt r15SoundBinaryD + 1) (Nat.lt_succ_self _)

theorem r15SoundBinaryAllModelsPf_typed : GinT r15SoundBinaryAllModelsPf
    (TmS Examples.TT.emp (r15SoundAllModelsTy r15SoundTargetP []
      (.op 6 [gmTm r15SoundForeignF (r15SoundR (r15SoundR r15SoundOne)), r15SoundOne])
      (.op 6 [r15SoundZero, r15SoundOne]) r15SoundSort r15SoundBinaryD (gskHt r15SoundBinaryD + 1))) :=
  r15SoundAllModelsPf_typed r15SoundTarget_ground [] _ _ _ r15SoundBinaryD _ (Nat.lt_succ_self _)

/-- An inhabited foreign transfer, with all stages executed by baseline
programs on the same syntax and derivation. Only checker time has the
displayed arithmetic upper bound; translation time is retained explicitly. -/
theorem r15SoundForeign_execution : ∃ sourceSteps morphismSteps regularSteps judgementSteps translationSteps receiverSteps : Nat,
    Tree.EvalC gxCheckT (gtEnc r15SoundExampleP r15SoundExampleJ r15SoundExampleD) Tree.tt sourceSteps ∧
    Tree.EvalC guCheckT (guEncM r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs) Tree.tt morphismSteps ∧
    Tree.EvalC guRegT (guEncR r15SoundExampleP r15SoundForeignDs) Tree.tt regularSteps ∧
    Tree.EvalC guJT (guEncJ r15SoundForeignF r15SoundExampleJ) (gtJ r15SoundReceivedJ) judgementSteps ∧
    Tree.EvalC guTransT (guEncD r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs r15SoundExampleJ r15SoundExampleD)
      (gtDeriv r15SoundReceivedD) translationSteps ∧
    Tree.EvalC gxCheckT (gtEnc r15SoundTargetP r15SoundReceivedJ r15SoundReceivedD) Tree.tt receiverSteps ∧
    receiverSteps ≤ r15SoundReceivedCheckerBound := by
  obtain ⟨s, hs⟩ := (gxCheckT_tt.2 r15SoundExample_checked).cost
  obtain ⟨m, hm⟩ := (guCheckT_tt.2 r15SoundForeign_checked).cost
  obtain ⟨r, hr⟩ := (guRegT_tt.2 r15SoundForeign_regular).cost
  obtain ⟨j, hj⟩ := ((guJT_spec r15SoundForeignF r15SoundExampleJ (gtJ r15SoundReceivedJ)).2 rfl).cost
  obtain ⟨t, ht⟩ := ((guTransT_spec r15SoundExampleP r15SoundTargetP r15SoundForeignF r15SoundForeignDs
    r15SoundExampleJ r15SoundExampleD (gtDeriv r15SoundReceivedD)).2 rfl).cost
  obtain ⟨c, hc, hbound⟩ := gcCheckT_upper r15SoundTargetP r15SoundReceivedJ r15SoundReceivedD
  rw [r15SoundReceived_checked] at hc
  exact ⟨s, m, r, j, t, c, hs, hm, hr, hj, ht, hc, hbound⟩

end Gat
end TreeCalculus
