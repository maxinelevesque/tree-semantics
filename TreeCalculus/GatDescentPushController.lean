/-
N3 push, workstream F (controller): one executed admission/debit/installation
tree program for N3 presentations, and two chained updates.

The accepted Item02 `gnpInstall` (GatNetworkPushChange) is a single tree
program for one fixed presentation pair. Here the same construction is made
generic in the source/target presentations, morphism, obligation derivations
and the exact serialized states, from accepted components only:

* admission authenticates the exact current serialized state (presentation,
  allowance numeral and stored code) by the accepted finite table;
* the accepted tree-coded translator `r15NetTranslate` migrates the delivered
  certificate; the accepted receiver `r15NetReceiver` checks the result;
* packaging quotes the next serialized state (one unit less, target
  presentation, receiver code) and returns it with the produced certificate.

`n3pController_exec` gives the exact EvalC count of the whole update as
`authentication + translation + receipt + packaging + 45`; the translation and
receipt counts are the accepted runs' counts (shown to exist, not bounded in
closed form here). Wrong state (including any replay of a spent allowance),
malformed input and bad certificates all evaluate to `leaf`.

Concrete N3 instance, independent of the uncompiled Cert/Install drafts:
base presentation → A → C, with morphism and obligations checked by the
original `gmCheck`/`gmRegular` (`decide +kernel`), two controllers composed
with the accepted unwrap into one program that performs both updates (the
second reads the state and certificate returned by the first), allowance
2 → 1 → 0, and replay/out-of-order refusals.

Not proved here: a closed polynomial bound for translation, allocation or
peak space, physical time, authentication of identity, or strategic use.
Allowance numerals and EvalC counts are different resources.

Status: source draft, not compiled locally.
-/
import TreeCalculus.GatNetworkPushChange
import TreeCalculus.GatDescentPushPres

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## Generic controller -/

/-- Serialized state: presentation, allowance, stored code. -/
def n3pCtlState (P : Pres) (tokens : Nat) (code : Tree) : Tree :=
  .fork (gtPres P) (.fork (Tree.num tokens) code)

def n3pCtlRows (S0 : Tree) : List (Tree × Tree) := [(S0, Tree.tt)]

def n3pCtlAuth (S0 : Tree) : Tree := gfbComp (r15NetTableCode (n3pCtlRows S0)) Tree.fstT

def n3pCtlAuthCost (S0 state : Tree) : Nat := r15NetTableW (n3pCtlRows S0) state + 18

theorem n3pCtlAuth_yes (S0 payload : Tree) :
    Tree.EvalC (n3pCtlAuth S0) (.fork S0 payload) Tree.tt (n3pCtlAuthCost S0 S0 + 5) := by
  have ht := r15NetTable_evalC (n3pCtlRows S0) S0
  have hm : r15NetLookup (n3pCtlRows S0) S0 = Tree.tt := by
    simp only [n3pCtlRows, r15NetLookup, ite_true]
  rw [hm] at ht
  exact (r15NetCompose_cost (Tree.gcFst _ _) ht).cast (by
    unfold n3pCtlAuthCost
    omega)

theorem n3pCtlAuth_no (S0 state payload : Tree) (h : state ≠ S0) :
    Tree.EvalC (n3pCtlAuth S0) (.fork state payload) Tree.ff (n3pCtlAuthCost S0 state + 5) := by
  have ht := r15NetTable_evalC (n3pCtlRows S0) state
  have hm : r15NetLookup (n3pCtlRows S0) state = .leaf := by
    simp only [n3pCtlRows, r15NetLookup, h, ite_false]
  rw [hm] at ht
  exact (r15NetCompose_cost (Tree.gcFst _ _) ht).cast (by
    unfold n3pCtlAuthCost
    omega)

def n3pCtlPackageF (S1 : Tree) : Tree.FO :=
  .case (.var 0) .leaf .leaf (.stem (.fork (Tree.quoteFO S1) (.var 2)))

def n3pCtlPackage (S1 : Tree) : Tree := Tree.fxEntry [n3pCtlPackageF S1] 0

def n3pCtlPackageCost (S1 : Tree) : Nat := r15NetQuoteW S1 + 531

theorem n3pCtlPackage_exec (S1 a b : Tree) :
    Tree.EvalC (n3pCtlPackage S1) (.fork a b) (.stem (.fork S1 (.fork a b)))
      (n3pCtlPackageCost S1) := by
  obtain ⟨k, hq⟩ := r15NetQuote_run [n3pCtlPackageF S1] [b, a, .fork a b] S1
  have hs : Tree.gcRunC [n3pCtlPackageF S1] [.fork a b] (.var 0) (.fork a b) 1 17 := .var rfl
  have hv : Tree.gcRunC [n3pCtlPackageF S1] [b, a, .fork a b] (.var 2) (.fork a b) 1 45 :=
    .var rfl
  have hw := Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf)
    hs (Tree.gcRunC.stem (Tree.gcRunC.fork hq hv))
  exact (gcEntry_sim (P := [n3pCtlPackageF S1]) (f := 0) rfl hw).cast (by
    unfold n3pCtlPackageCost
    omega)

theorem n3pCtlPackage_leaf (S1 : Tree) : ∃ n, Tree.EvalC (n3pCtlPackage S1) .leaf .leaf n := by
  exact gnpEntry_exec (P := [n3pCtlPackageF S1]) (f := 0) (body := n3pCtlPackageF S1)
    rfl (Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf)

theorem n3pCtlTranslate_leaf (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    ∃ n, Tree.EvalC (r15NetTranslate P Q F ds) .leaf .leaf n := by
  apply gnpEntry_exec (P := r15NetTransferProg P Q F ds) (f := guProg.length)
    (body := r15NetTranslateF P Q F ds) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem n3pCtlReceiver_leaf (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    ∃ n, Tree.EvalC (r15NetReceiver P Q F ds) .leaf Tree.ff n := by
  apply gnpEntry_exec (P := r15NetTransferProg P Q F ds) (f := guProg.length + 1)
    (body := r15NetReceiverF Q) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (by omega)]
    simp)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem n3pCtlTranslate_bad (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) (hc : check P J d = false) :
    ∃ n, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d) .leaf n := by
  have hs := r15NetTransfer_lift P Q F ds (guChk_run P J d)
  rw [hc] at hs
  apply gnpEntry_exec (P := r15NetTransferProg P Q F ds) (f := guProg.length)
    (body := r15NetTranslateF P Q F ds) (by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp)
  unfold r15NetTranslateF r15NetProofPair
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.call
    (Tree.Run.fork (Tree.quoteFO_run _ _ _)
      (Tree.Run.fork (Tree.Run.var rfl) (Tree.Run.var rfl))) rfl hs) Tree.Run.leaf

/-- The controller: authenticate, translate, receive, package. -/
def n3pController (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree) : Tree :=
  gfbComp (n3pCtlPackage S1)
    (gfbComp (gnpCheckKeep (r15NetReceiver P Q F ds))
      (gfbComp (r15NetTranslate P Q F ds) (gfbComp Tree.sndT (gnpCheckKeep (n3pCtlAuth S0)))))

/-- **One executed update, with its exact EvalC count.** -/
theorem n3pController_exec (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree)
    (J : Judgement) (d : Deriv) (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) (hok : check Q (gmJ F J) (gmD P Q F ds J d) = true) :
    ∃ u v,
      Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
        (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) u ∧
      Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))
        Tree.tt v ∧
      Tree.EvalC (n3pController P Q F ds S0 S1) (.fork S0 (r15NetProofPair J d))
        (.stem (.fork S1 (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))))
        (n3pCtlAuthCost S0 S0 + u + v + n3pCtlPackageCost S1 + 45) := by
  obtain ⟨u, hu⟩ := r15NetTranslate_total P Q F ds J d hc hF hR
  obtain ⟨v, hv⟩ := r15NetReceiver_total P Q F ds (gmJ F J) (gmD P Q F ds J d)
  rw [hok] at hv
  have hs := gnpCheckKeep_yes (n3pCtlAuth_yes S0 (r15NetProofPair J d))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact ⟨u, v, hu, hv,
    (r15NetCompose_cost
      (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_yes hv))
      (n3pCtlPackage_exec S1 _ _)).cast (by omega)⟩

/-- Any state other than the exact authenticated one is refused; in
particular a replayed, already-debited state. -/
theorem n3pController_refuse (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree)
    (state payload : Tree) (h : state ≠ S0) :
    ∃ n, Tree.EvalC (n3pController P Q F ds S0 S1) (.fork state payload) .leaf n := by
  obtain ⟨u, hu⟩ := n3pCtlTranslate_leaf P Q F ds
  obtain ⟨v, hv⟩ := n3pCtlReceiver_leaf P Q F ds
  obtain ⟨w, hw⟩ := n3pCtlPackage_leaf S1
  have hs := gnpCheckKeep_no (n3pCtlAuth_no S0 state payload h)
  have hp := r15NetCompose_cost hs
    (show Tree.EvalC Tree.sndT .leaf .leaf 1 from .tleaf _ _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

/-- A certificate rejected by the source checker installs nothing. -/
theorem n3pController_bad (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree)
    (J : Judgement) (d : Deriv) (hc : check P J d = false) :
    ∃ n, Tree.EvalC (n3pController P Q F ds S0 S1) (.fork S0 (r15NetProofPair J d)) .leaf n := by
  obtain ⟨u, hu⟩ := n3pCtlTranslate_bad P Q F ds J d hc
  obtain ⟨v, hv⟩ := n3pCtlReceiver_leaf P Q F ds
  obtain ⟨w, hw⟩ := n3pCtlPackage_leaf S1
  have hs := gnpCheckKeep_yes (n3pCtlAuth_yes S0 (r15NetProofPair J d))
  have hp := r15NetCompose_cost hs (Tree.gcSnd _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

/-- Malformed (non-pair) payloads install nothing. -/
theorem n3pController_malformed (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree) :
    ∃ n, Tree.EvalC (n3pController P Q F ds S0 S1) (.fork S0 .leaf) .leaf n := by
  obtain ⟨u, hu⟩ := n3pCtlTranslate_leaf P Q F ds
  obtain ⟨v, hv⟩ := n3pCtlReceiver_leaf P Q F ds
  obtain ⟨w, hw⟩ := n3pCtlPackage_leaf S1
  have hp := r15NetCompose_cost (gnpCheckKeep_yes (n3pCtlAuth_yes S0 .leaf)) (Tree.gcSnd _ _)
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost (r15NetCompose_cost hp hu) (gnpCheckKeep_no hv)) hw⟩

/-- Two updates as one program: the second controller consumes the state and
certificate returned by the first, after the accepted unwrap. -/
def n3pController2 (K1 K2 : Tree) : Tree := gfbComp K2 (gfbComp gnpRouteUnwrap K1)

theorem n3pController2_exec {K1 K2 input mid out : Tree} {a b : Nat}
    (h1 : Tree.EvalC K1 input (.stem mid) a) (h2 : Tree.EvalC K2 mid out b) :
    Tree.EvalC (n3pController2 K1 K2) input out (a + 5 + 2 + b + 2) :=
  r15NetCompose_cost (r15NetCompose_cost h1 (gnpRoute_unwrap mid)) h2

/-! ## Concrete N3 instance -/

def n3pKLaws0 : List (List (Fin 1) × List (Fin 1)) := [([0, 0], [])]
def n3pKLaws1 : List (List (Fin 2) × List (Fin 2)) := [([1, 1], []), ([0], [0, 0])]
def n3pKLaws2 : List (List (Fin 2) × List (Fin 2)) := [([0, 0], []), ([1], [1, 1])]

def n3pKP0 : Pres := n3pPres 1 n3pKLaws0
def n3pKP1 : Pres := n3pPres 2 n3pKLaws1
def n3pKP2 : Pres := n3pPres 2 n3pKLaws2

def n3pKSig1 : Fin 1 → Fin 2 := fun _ => 1
def n3pKSig2 (i : Fin 2) : Fin 2 := if i.val = 0 then 1 else 0

def n3pKF1 : GmMorph := n3pMorph n3pKSig1 n3pKLaws0
def n3pKF2 : GmMorph := n3pMorph n3pKSig2 n3pKLaws1

def n3pKOpD : Deriv := .op (.argsCons (.var r15DescCtxD) (.argsNil r15DescCtxD))
def n3pKSortD : Deriv := .sortSym (.argsNil .teleNil)

/-- Obligation derivations: sort, operations, axiom instances at the target
positions of the translated laws. -/
def n3pKD1 : List Deriv := [n3pKSortD, n3pKOpD, r15DescAxD 3]
def n3pKD2 : List Deriv := [n3pKSortD, n3pKOpD, n3pKOpD, r15DescAxD 3, r15DescAxD 4]

theorem n3pKF1_checked : gmCheck n3pKP0 n3pKP1 n3pKF1 n3pKD1 = true := by decide +kernel
theorem n3pKF1_regular : gmRegular n3pKP0 n3pKD1 = true := by decide +kernel
theorem n3pKF2_checked : gmCheck n3pKP1 n3pKP2 n3pKF2 n3pKD2 = true := by decide +kernel
theorem n3pKF2_regular : gmRegular n3pKP1 n3pKD2 = true := by decide +kernel

def n3pKJ0 : Judgement :=
  .tmEq [r15DescSort] (n3pWord ([0, 0] : List (Fin 1))) (n3pWord ([] : List (Fin 1))) r15DescSort

def n3pKC0 : Deriv := r15DescAxD 2

theorem n3pKC0_checked : check n3pKP0 n3pKJ0 n3pKC0 = true := by decide +kernel

def n3pKJ1 : Judgement := gmJ n3pKF1 n3pKJ0
def n3pKC1 : Deriv := gmD n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKJ0 n3pKC0
def n3pKJ2 : Judgement := gmJ n3pKF2 n3pKJ1
def n3pKC2 : Deriv := gmD n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKJ1 n3pKC1

theorem n3pKC1_checked : check n3pKP1 n3pKJ1 n3pKC1 = true :=
  gmD_ok (Pres.scoped_of_WF (n3pPres_WF 1 n3pKLaws0)) (Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws1))
    n3pKF1_checked n3pKF1_regular n3pKC0 n3pKC0_checked trivial

theorem n3pKC2_checked : check n3pKP2 n3pKJ2 n3pKC2 = true :=
  gmD_ok (Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws1)) (Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws2))
    n3pKF2_checked n3pKF2_regular n3pKC1 n3pKC1_checked trivial

def n3pKS0 : Tree := n3pCtlState n3pKP0 2 (r15NetReceiver n3pKP0 n3pKP0 [] [])
def n3pKS1 : Tree := n3pCtlState n3pKP1 1 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)
def n3pKS2 : Tree := n3pCtlState n3pKP2 0 (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2)

def n3pK1 : Tree := n3pController n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKS0 n3pKS1
def n3pK2 : Tree := n3pController n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKS1 n3pKS2

/-- **Two chained executed updates in one program.** From the initial
state with allowance 2 and the base certificate, the composed program returns
the final state (allowance 0, presentation C, receiver code) and the
certificate produced by migrating the first update's output. -/
theorem n3pKChain_exec :
    ∃ n, Tree.EvalC (n3pController2 n3pK1 n3pK2) (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
      (.stem (.fork n3pKS2 (r15NetProofPair n3pKJ2 n3pKC2))) n := by
  obtain ⟨_, _, _, _, h1⟩ := n3pController_exec n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKS0 n3pKS1
    n3pKJ0 n3pKC0 n3pKC0_checked n3pKF1_checked n3pKF1_regular n3pKC1_checked
  obtain ⟨_, _, _, _, h2⟩ := n3pController_exec n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKS1 n3pKS2
    n3pKJ1 n3pKC1 n3pKC1_checked n3pKF2_checked n3pKF2_regular n3pKC2_checked
  exact ⟨_, n3pController2_exec h1 h2⟩

theorem n3pKS1_ne_S0 : n3pKS1 ≠ n3pKS0 := by decide +kernel
theorem n3pKS2_ne_S1 : n3pKS2 ≠ n3pKS1 := by decide +kernel
theorem n3pKS0_ne_S1 : n3pKS0 ≠ n3pKS1 := by decide +kernel

/-- **Replay is refused**: the first controller does not accept the state it
returned (its allowance is spent), and the second does not accept the final
state or the initial one. -/
theorem n3pK_replay (payload : Tree) :
    (∃ n, Tree.EvalC n3pK1 (.fork n3pKS1 payload) .leaf n) ∧
      (∃ n, Tree.EvalC n3pK2 (.fork n3pKS2 payload) .leaf n) ∧
      (∃ n, Tree.EvalC n3pK2 (.fork n3pKS0 payload) .leaf n) :=
  ⟨n3pController_refuse _ _ _ _ _ _ _ _ n3pKS1_ne_S0,
    n3pController_refuse _ _ _ _ _ _ _ _ n3pKS2_ne_S1,
    n3pController_refuse _ _ _ _ _ _ _ _ n3pKS0_ne_S1⟩

/-- Later use of the installed code, read out of the returned state by
actual tree projections: it accepts the final certificate and rejects a
wrong one (a nonconstant protected observation). -/
theorem n3pK_later_use :
    Tree.EvalC (gfbComp Tree.sndT Tree.sndT) n3pKS2 (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2)
        (6 + 6 + 2) ∧
      (∃ k, Tree.EvalC (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2)
        (r15NetProofPair n3pKJ2 n3pKC2) Tree.tt k) ∧
      (∃ k, Tree.EvalC (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2)
        (r15NetProofPair n3pKJ2 (r15DescAxD 1)) Tree.ff k) := by
  refine ⟨r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _), ?_, ?_⟩
  · obtain ⟨k, hk⟩ := r15NetReceiver_total n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKJ2 n3pKC2
    rw [n3pKC2_checked] at hk
    exact ⟨k, hk⟩
  · obtain ⟨k, hk⟩ := r15NetReceiver_total n3pKP1 n3pKP2 n3pKF2 n3pKD2 n3pKJ2 (r15DescAxD 1)
    have hbad : check n3pKP2 n3pKJ2 (r15DescAxD 1) = false := by decide +kernel
    rw [hbad] at hk
    exact ⟨k, hk⟩

/-- Changed private law: obligations for a target that lacks the image of a
source law are rejected by the original morphism checker. -/
theorem n3pK_changedLaw :
    gmCheck n3pKP1 (n3pPres 2 [([0, 0], [])]) n3pKF2 n3pKD2 = false := by decide +kernel

/-- Allowance numerals in the three serialized states. -/
theorem n3pK_allowance :
    n3pKS0 = n3pCtlState n3pKP0 2 (r15NetReceiver n3pKP0 n3pKP0 [] []) ∧
      n3pKS1 = n3pCtlState n3pKP1 1 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1) ∧
      n3pKS2 = n3pCtlState n3pKP2 0 (r15NetReceiver n3pKP1 n3pKP2 n3pKF2 n3pKD2) :=
  ⟨rfl, rfl, rfl⟩

end TreeCalculus.Gat
