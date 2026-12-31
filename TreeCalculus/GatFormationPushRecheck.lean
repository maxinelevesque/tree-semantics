/-
Receiver-side rechecking before a paid signal. The receiver fixes the
expected sender presentation in its program. No answer bit is trusted.
This policy deliberately removes the capability triggered by invalid proofs.
-/
import TreeCalculus.GatFormationPushRetainedSession
import TreeCalculus.GatCostFO

set_option autoImplicit false
namespace TreeCalculus.Gat
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def gfpRecheck (P : Pres) :=
  gfbComp gxCheckT (gnpPairPrograms (.fork .leaf (gtPres P)) (gfbComp Tree.sndT Tree.fstT))

def gfpVerifiedPaid (P : Pres) := gfpcIf (gfpRecheck P) gfp5Paid

theorem gfpRecheck_run (P : Pres) (B : Tree) (K : Judgement) (e : Deriv) (R : Tree) :
    let I := Tree.fork (.fork B (r15NetProofPair K e)) R
    ∃ k, Tree.EvalC (gfpRecheck P) I (gtBool (check P K e)) k := by
  intro I
  obtain ⟨_, h, _⟩ := gcCheckT_upper P K e
  have get := r15NetCompose_cost (Tree.gcFst (.fork B (r15NetProofPair K e)) R)
    (Tree.gcSnd B (r15NetProofPair K e))
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec (Tree.EvalC.k (gtPres P) I) get) h⟩

/-- Even an arbitrary peer record or payload cannot bypass a failed check. -/
theorem gfpVerified_reject (P : Pres) (B : Tree) (K : Judgement) (e : Deriv) (R : Tree)
    (bad : check P K e = false) :
    let I := Tree.fork (.fork B (r15NetProofPair K e)) R
    ∃ k, Tree.EvalC (gfpVerifiedPaid P) I (.stem I) (k + 9) ∧
      ∀ Y n, Tree.EvalC (gfpVerifiedPaid P) I Y n → Y = .stem I ∧ n = k + 9 := by
  intro I
  obtain ⟨_, h⟩ := gfpRecheck_run P B K e R
  rw [bad] at h
  have run := gfpc_if_refuse (G := gfp5Paid) h
  exact ⟨_, run, fun _ _ h' => h'.det run⟩

/-- The receiver and sender check the same proof under the same presentation.
The guard is paid in EvalC. The funded protocol consumes its usual tokens. -/
theorem gfpVerified_serve (m n : Nat) (ea eb : gfpxData)
    (ha : gfpxInvariant ea) (hb : gfpxInvariant eb)
    (K : Judgement) (e : Deriv) (J : Judgement) (d : Deriv)
    (valid : check (gfptExt eb.choice eb.fresh) K e = true) :
    let P := gfptExt eb.choice eb.fresh
    let I := gfp5Input (gfpxCode (m+2) ea) (gfpxCode (n+1) eb)
      (r15NetProofPair K e) (r15NetProofPair J d)
    let O := gfp5Result m n ea eb true (check (gfpsExt2 ea.choice ea.fresh true) J d)
    ∃ k t, Tree.EvalC (gfpRecheck P) I Tree.tt k ∧ Tree.EvalC gfp5Paid I O t ∧
      Tree.EvalC (gfpVerifiedPaid P) I O (k+t+9) := by
  intro P I O
  obtain ⟨_, h⟩ := gfpRecheck_run (gfptExt eb.choice eb.fresh) (gfpxCode (n+1) eb) K e
    (.fork (gfpxCode (m+2) ea) (r15NetProofPair J d))
  obtain ⟨_, _, _, _, _, _, run⟩ := gfp5_served m n ea eb ha hb K e J d
  rw [valid] at h run
  exact ⟨_, _, h, run, gfpc_if_pass h run⟩

theorem gfpVerified_counterexample (eb : gfpxData) (B R : Tree) :
    let I := Tree.fork (.fork B (r15NetProofPair (gfptFreshJ eb.fresh) .teleNil)) R
    ∃ k, Tree.EvalC (gfpVerifiedPaid (gfptExt eb.choice eb.fresh)) I (.stem I) k := by
  obtain ⟨_, h, _⟩ := gfpVerified_reject (gfptExt eb.choice eb.fresh) B
    (gfptFreshJ eb.fresh) .teleNil R rfl
  exact ⟨_, h⟩

end TreeCalculus.Gat
