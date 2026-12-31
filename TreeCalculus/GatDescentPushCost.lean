/-
N3 push, F/E cost: exact EvalC counts of the actual tree programs used by
the controller (`GatDescentPushController`), on the same serialized source,
target and certificate.

All counts below are `Tree.EvalC` step counts of the accepted compiled trees
`r15NetTranslate` / `r15NetReceiver` (GatNetwork15Relay), obtained through the
accepted simulation layer of `GatCostSim`: a first-order run with `k` steps
and weight `w` (`gcRunC`) makes the compiled entry cost exactly `w + 18`
(`gcEntry_sim`). No host-side counter is used.

**Generic (every accepted input).** `n3pTranslate_linear` and
`n3pReceiver_linear`: the run exists, its EvalC count is `w + 18`, this count
is the only possible one (`EvalC.det`), and `k ≤ w ≤ n3pCW * k` with
`n3pCW = 2817`, from the accepted `gcRunC_le` and a kernel check that every
function of `guProg` uses variable indices at most `200`.

**Missing dependency, stated rather than assumed.** A closed bound on the
number of first-order steps `k` of `guProg`'s checker, morphism checker,
judgement translator and derivation translator in terms of the sizes of the
serialized presentation, morphism, obligations and certificate is not
available in the accepted library. The generic result is therefore linear in
`k`, not closed in input size.

**Concrete (controller instance).** For both updates of the N3 chain
`base → A → C`, the weighted interpreter `gcFOW` is evaluated by the kernel,
giving closed-term exact counts: the translator run, the receiver run, and
the whole controller update
`auth + (w_tr + 18) + (w_rc + 18) + package + 45`, and for the two-update
program the sum plus the unwrap/composition overhead `9`.
`n3pKTr1_ceiling` etc. give explicit numeric ceilings. The authentication and
packaging terms are closed but are not evaluated here: they scale with the
serialized state, which stores a whole compiled receiver tree.

Status: source draft, not compiled locally. Kernel evaluation size of the
concrete runs is a compile-time risk; each run is a separate theorem.
-/
import TreeCalculus.GatDescentPushController

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-! ## Variable bounds of the transfer program -/

def n3pCV : Nat := 200
def n3pCW : Nat := 14 * 200 + 17

theorem n3pQuote_vars (V : Nat) : ∀ t : Tree, Tree.gcVarsLe V (Tree.quoteFO t) = true
  | .leaf => rfl
  | .stem t => by
    simp only [Tree.quoteFO, Tree.gcVarsLe]
    exact n3pQuote_vars V t
  | .fork a b => by
    simp only [Tree.quoteFO, Tree.gcVarsLe, Bool.and_eq_true]
    exact ⟨n3pQuote_vars V a, n3pQuote_vars V b⟩

theorem n3pGuProg_vars : guProg.all (Tree.gcVarsLe n3pCV) = true := by decide +kernel

theorem n3pGuProg_length : guProg.length + 2 + 162 ≤ n3pCW := by decide +kernel

theorem n3pTranslateF_vars (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    Tree.gcVarsLe n3pCV (r15NetTranslateF P Q F ds) = true := by
  simp [r15NetTranslateF, Tree.gcVarsLe, n3pQuote_vars, n3pCV]

theorem n3pReceiverF_vars (Q : Pres) : Tree.gcVarsLe n3pCV (r15NetReceiverF Q) = true := by
  simp [r15NetReceiverF, Tree.gcVarsLe, n3pQuote_vars, n3pCV]

theorem n3pTransferProg_vars (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    ∀ (f : Nat) (body : Tree.FO), (r15NetTransferProg P Q F ds)[f]? = some body →
      Tree.gcVarsLe n3pCV body = true := by
  intro f body hf
  have hm := List.mem_of_getElem? hf
  unfold r15NetTransferProg at hm
  rcases List.mem_append.1 hm with hm | hm
  · exact List.all_eq_true.1 n3pGuProg_vars body hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact n3pTranslateF_vars P Q F ds
    · exact n3pReceiverF_vars Q

theorem n3pTransferProg_length (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    (r15NetTransferProg P Q F ds).length + 162 ≤ n3pCW := by
  have h := n3pGuProg_length
  unfold r15NetTransferProg
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem n3pReceiver_index (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    (r15NetTransferProg P Q F ds)[guProg.length + 1]? = some (r15NetReceiverF Q) := by
  unfold r15NetTransferProg
  rw [List.getElem?_append_right (by omega)]
  simp

/-! ## Generic: exact, unique and linear in first-order steps -/

/-- **Translator cost, every accepted input.** -/
theorem n3pTranslate_linear (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) :
    ∃ k w, Tree.gcRunC (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
        (r15NetTranslateF P Q F ds) (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) k w ∧
      Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
        (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) (w + 18) ∧
      k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r m, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d) r m → m = w + 18 := by
  obtain ⟨k, w, h⟩ := Tree.gcRunC_of_run (r15NetTranslate_run P Q F ds J d hc hF hR)
  have he := r15NetTranslate_cost P Q F ds J d h
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    (n3pTransferProg_length P Q F ds) (n3pTransferProg_vars P Q F ds) h
    (n3pTranslateF_vars P Q F ds)
  refine ⟨k, w, h, he, hb.1, hb.2, ?_⟩
  intro r m hm
  exact (hm.det he).2

/-- **Receiver cost, every input.** -/
theorem n3pReceiver_linear (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) :
    ∃ k w, Tree.gcRunC (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
        (r15NetReceiverF Q) (gtBool (check Q J d)) k w ∧
      Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair J d) (gtBool (check Q J d)) (w + 18) ∧
      k ≤ w ∧ w ≤ n3pCW * k ∧
      ∀ r m, Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair J d) r m → m = w + 18 := by
  have hc := r15NetTransfer_lift P Q F ds (guChk_run Q J d)
  have hrun : Tree.Run (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
      (r15NetReceiverF Q) (gtBool (check Q J d)) := by
    unfold r15NetReceiverF r15NetProofPair
    apply Tree.Run.caseFork (Tree.Run.var rfl)
    exact Tree.Run.call (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hc
  obtain ⟨k, w, h⟩ := Tree.gcRunC_of_run hrun
  have he : Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair J d)
      (gtBool (check Q J d)) (w + 18) := gcEntry_sim (n3pReceiver_index P Q F ds) h
  have hb := Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    (n3pTransferProg_length P Q F ds) (n3pTransferProg_vars P Q F ds) h (n3pReceiverF_vars Q)
  refine ⟨k, w, h, he, hb.1, hb.2, ?_⟩
  intro r m hm
  exact (hm.det he).2

/-! ## Concrete exact counts for the controller chain -/

/-- Fuel is a nesting-depth budget of the interpreter, not a cost. -/
def n3pCFuel : Nat := 100000

def n3pKTrRun1 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW (r15NetTransferProg n3pKP0 n3pKP1 n3pKF1 n3pKD1) n3pCFuel
    [r15NetProofPair n3pKJ0 n3pKC0] (r15NetTranslateF n3pKP0 n3pKP1 n3pKF1 n3pKD1)

def n3pKTrK1 : Nat := match n3pKTrRun1 with | some (_, k, _) => k | none => 0
def n3pKTrW1 : Nat := match n3pKTrRun1 with | some (_, _, w) => w | none => 0

theorem n3pKTrRun1_eq :
    n3pKTrRun1 = some (r15NetProofPair n3pKJ1 n3pKC1, n3pKTrK1, n3pKTrW1) := by decide +kernel

/-- **Exact EvalC count of the first translation.** -/
theorem n3pKTr1_exact :
    Tree.EvalC (r15NetTranslate n3pKP0 n3pKP1 n3pKF1 n3pKD1) (r15NetProofPair n3pKJ0 n3pKC0)
      (r15NetProofPair n3pKJ1 n3pKC1) (n3pKTrW1 + 18) :=
  r15NetTranslate_cost _ _ _ _ _ _ (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pKTrRun1_eq)

theorem n3pKTr1_linear : n3pKTrK1 ≤ n3pKTrW1 ∧ n3pKTrW1 ≤ n3pCW * n3pKTrK1 :=
  Tree.gcRunC_le (V := n3pCV) (W := n3pCW) (by decide) (by decide)
    (n3pTransferProg_length _ _ _ _) (n3pTransferProg_vars _ _ _ _)
    (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pKTrRun1_eq) (n3pTranslateF_vars _ _ _ _)

theorem n3pKTr1_ceiling : n3pKTrW1 + 18 < 10 ^ 9 := by decide +kernel

def n3pKRcRun1 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW (r15NetTransferProg n3pKP0 n3pKP1 n3pKF1 n3pKD1) n3pCFuel
    [r15NetProofPair n3pKJ1 n3pKC1] (r15NetReceiverF n3pKP1)

def n3pKRcK1 : Nat := match n3pKRcRun1 with | some (_, k, _) => k | none => 0
def n3pKRcW1 : Nat := match n3pKRcRun1 with | some (_, _, w) => w | none => 0

theorem n3pKRcRun1_eq : n3pKRcRun1 = some (Tree.tt, n3pKRcK1, n3pKRcW1) := by decide +kernel

/-- **Exact EvalC count of the first receipt.** -/
theorem n3pKRc1_exact :
    Tree.EvalC (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1) (r15NetProofPair n3pKJ1 n3pKC1)
      Tree.tt (n3pKRcW1 + 18) :=
  gcEntry_sim (n3pReceiver_index _ _ _ _) (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pKRcRun1_eq)

theorem n3pKRc1_ceiling : n3pKRcW1 + 18 < 10 ^ 9 := by decide +kernel

def n3pKTrRun2 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW (r15NetTransferProg n3pKP1 n3pKP2 n3pKF2 n3pKD2) n3pCFuel
    [r15NetProofPair n3pKJ1 n3pKC1] (r15NetTranslateF n3pKP1 n3pKP2 n3pKF2 n3pKD2)

def n3pKTrK2 : Nat := match n3pKTrRun2 with | some (_, k, _) => k | none => 0
def n3pKTrW2 : Nat := match n3pKTrRun2 with | some (_, _, w) => w | none => 0

theorem n3pKTrRun2_eq :
    n3pKTrRun2 = some (r15NetProofPair n3pKJ2 n3pKC2, n3pKTrK2, n3pKTrW2) := by decide +kernel

/-- **Exact EvalC count of the second translation**, on the certificate
produced by the first. -/
theorem n3pKTr2_exact :
    Tree.EvalC (r15NetTranslate n3pKP1 n3pKP2 n3pKF2 n3pKD2) (r15NetProofPair n3pKJ1 n3pKC1)
      (r15NetProofPair n3pKJ2 n3pKC2) (n3pKTrW2 + 18) :=
  r15NetTranslate_cost _ _ _ _ _ _ (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pKTrRun2_eq)

theorem n3pKTr2_ceiling : n3pKTrW2 + 18 < 10 ^ 9 := by decide +kernel

def n3pKRcRun2 : Option (Tree × Nat × Nat) :=
  Tree.gcFOW (r15NetTransferProg n3pKP1 n3pKP2 n3pKF2 n3pKD2) n3pCFuel
    [r15NetProofPair n3pKJ2 n3pKC2] (r15NetReceiverF n3pKP2)

def n3pKRcK2 : Nat := match n3pKRcRun2 with | some (_, k, _) => k | none => 0
def n3pKRcW2 : Nat := match n3pKRcRun2 with | some (_, _, w) => w | none => 0

theorem n3pKRcRun2_eq : n3pKRcRun2 = some (Tree.tt, n3pKRcK2, n3pKRcW2) := by decide +kernel

theorem n3pKRc2_exact :
    Tree.EvalC (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2) (r15NetProofPair n3pKJ2 n3pKC2)
      Tree.tt (n3pKRcW2 + 18) :=
  gcEntry_sim (n3pReceiver_index _ _ _ _) (Tree.gcFOW_sound _ _ _ _ _ _ _ n3pKRcRun2_eq)

theorem n3pKRc2_ceiling : n3pKRcW2 + 18 < 10 ^ 9 := by decide +kernel

/-! ## Exact counts of the controller updates -/

/-- Closed exact count of the first update. -/
def n3pK1Cost : Nat :=
  n3pCtlAuthCost n3pKS0 n3pKS0 + (n3pKTrW1 + 18) + (n3pKRcW1 + 18) + n3pCtlPackageCost n3pKS1 + 45

def n3pK2Cost : Nat :=
  n3pCtlAuthCost n3pKS1 n3pKS1 + (n3pKTrW2 + 18) + (n3pKRcW2 + 18) + n3pCtlPackageCost n3pKS2 + 45

theorem n3pK1_exact :
    Tree.EvalC n3pK1 (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
      (.stem (.fork n3pKS1 (r15NetProofPair n3pKJ1 n3pKC1))) n3pK1Cost := by
  have hs := gnpCheckKeep_yes (n3pCtlAuth_yes n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact (r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp n3pKTr1_exact) (gnpCheckKeep_yes n3pKRc1_exact))
    (n3pCtlPackage_exec n3pKS1 _ _)).cast (by unfold n3pK1Cost; omega)

theorem n3pK2_exact :
    Tree.EvalC n3pK2 (.fork n3pKS1 (r15NetProofPair n3pKJ1 n3pKC1))
      (.stem (.fork n3pKS2 (r15NetProofPair n3pKJ2 n3pKC2))) n3pK2Cost := by
  have hs := gnpCheckKeep_yes (n3pCtlAuth_yes n3pKS1 (r15NetProofPair n3pKJ1 n3pKC1))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact (r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp n3pKTr2_exact) (gnpCheckKeep_yes n3pKRc2_exact))
    (n3pCtlPackage_exec n3pKS2 _ _)).cast (by unfold n3pK2Cost; omega)

/-- **The two-update program's exact count**, and it is the only count. -/
theorem n3pKChain_exact :
    Tree.EvalC (n3pController2 n3pK1 n3pK2) (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
        (.stem (.fork n3pKS2 (r15NetProofPair n3pKJ2 n3pKC2))) (n3pK1Cost + 5 + 2 + n3pK2Cost + 2) ∧
      ∀ r m, Tree.EvalC (n3pController2 n3pK1 n3pK2)
        (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0)) r m → m = n3pK1Cost + 5 + 2 + n3pK2Cost + 2 := by
  have h := n3pController2_exec n3pK1_exact n3pK2_exact
  exact ⟨h, fun r m hm => (hm.det h).2⟩

end TreeCalculus.Gat
