/-
N3 push, workstream F (first operational endpoint): persistent installation
of migrated evidence and later use of the installed code.

A receiver state holds its current presentation, an installation allowance,
stored checker code and its current evidence (judgement and certificate).
`n3pInstall` debits one unit, runs the E pipeline (`n3pTranslate`: actual
`gmCheck`, `gmRegular`, source `check`, accepted `gmD`, target `check`) on the
state's own current evidence, and stores the target presentation, the actual
receiver tree program `r15NetReceiver` (accepted, GatNetwork15Relay) and the
produced certificate. Current evidence validity is derived by revalidation,
not by provenance.

The same input is also run through the accepted tree-coded translator:
`n3pTranslate_tree` proves that `r15NetTranslate` evaluates (EvalC) on the
serialized pair to the serialized produced certificate, and that the stored
receiver tree evaluates it to `tt`.

Concrete chain on N3's own models: base presentation → presentation A (a
noninjective-free symbol change into a richer signature) → a swapped
presentation, each step consuming one unit and the second step migrating the
certificate produced by the first (read from the returned state). A third step
is refused for lack of allowance. Controls: changed private law (missing
target law) refused; stale evidence refused; the stored code's observation is
nonconstant (accepts the current certificate, rejects a wrong one).

Scope: the control flow, allowance and state record are native Lean; the
translation and checking steps exist as actual tree executions, with step
counts only shown to exist (no closed bound here). This is not the Item02
tree-coded admission program, a game, an authentication scheme, or a
physical/heap cost account. Permission (allowance), semantic preservation
(soundness in every target model) and payment are separate statements.
-/
import TreeCalculus.GatDescentPushCert
import TreeCalculus.GatNetwork15Relay

set_option autoImplicit false

namespace TreeCalculus.Gat

/-! ## The pipeline as actual tree executions -/

theorem n3pTranslate_inv {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement}
    {d d' : Deriv} (h : n3pTranslate P Q F ds J d = some d') :
    gmCheck P Q F ds = true ∧ gmRegular P ds = true ∧ check P J d = true ∧
      d' = gmD P Q F ds J d := by
  unfold n3pTranslate at h
  split at h
  · next hc =>
    split at h
    · cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2, rfl⟩
    · cases h
  · cases h

/-- **Same input, same output, as tree programs.** The accepted tree-coded
translator maps the serialized source pair to the serialized produced
certificate, and the stored receiver accepts it. -/
theorem n3pTranslate_tree {P Q : Pres} {F : GmMorph} {ds : List Deriv} {J : Judgement}
    {d d' : Deriv} (h : n3pTranslate P Q F ds J d = some d') :
    (∃ k, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) d') k) ∧
    (∃ k, Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair (gmJ F J) d') Tree.tt k) := by
  have hok := n3pTranslate_sound h
  obtain ⟨hF, hR, hc, rfl⟩ := n3pTranslate_inv h
  refine ⟨r15NetTranslate_total P Q F ds J d hc hF hR, ?_⟩
  obtain ⟨k, hk⟩ := r15NetReceiver_total P Q F ds (gmJ F J) (gmD P Q F ds J d)
  rw [hok] at hk
  exact ⟨k, hk⟩

/-! ## Receiver states, installation and later use -/

structure n3pState where
  pres : Pres
  tokens : Nat
  code : Tree
  judgement : Judgement
  cert : Deriv

/-- Debit one unit, migrate the current evidence, install the target
presentation, the receiver program and the produced certificate. -/
def n3pInstall (s : n3pState) (Q : Pres) (F : GmMorph) (ds : List Deriv) : Option n3pState :=
  if 1 ≤ s.tokens then
    match n3pTranslate s.pres Q F ds s.judgement s.cert with
    | some d' => some ⟨Q, s.tokens - 1, r15NetReceiver s.pres Q F ds, gmJ F s.judgement, d'⟩
    | none => none
  else none

theorem n3pInstall_of {s : n3pState} {Q : Pres} {F : GmMorph} {ds : List Deriv} {d' : Deriv}
    (htok : 1 ≤ s.tokens) (ht : n3pTranslate s.pres Q F ds s.judgement s.cert = some d') :
    n3pInstall s Q F ds =
      some ⟨Q, s.tokens - 1, r15NetReceiver s.pres Q F ds, gmJ F s.judgement, d'⟩ := by
  unfold n3pInstall
  rw [ite_eq_left htok, ht]
  all_goals rfl

theorem n3pInstall_underfunded (s : n3pState) (h0 : s.tokens = 0) (Q : Pres) (F : GmMorph)
    (ds : List Deriv) : n3pInstall s Q F ds = none := by
  have h : ¬ 1 ≤ s.tokens := by omega
  unfold n3pInstall
  rw [ite_eq_right h]

theorem n3pInstall_rejected {s : n3pState} {Q : Pres} {F : GmMorph} {ds : List Deriv}
    (ht : n3pTranslate s.pres Q F ds s.judgement s.cert = none) : n3pInstall s Q F ds = none := by
  unfold n3pInstall
  split
  · rw [ht]
    all_goals rfl
  · rfl

/-- **Installation contract.** The returned state has the target
presentation, one unit less, current evidence revalidated by the target
checker, stored code that is the actual receiver tree program for that
presentation on every input, and that code accepts the current evidence. -/
theorem n3pInstall_spec {s s' : n3pState} {Q : Pres} {F : GmMorph} {ds : List Deriv}
    (h : n3pInstall s Q F ds = some s') :
    s'.pres = Q ∧ s'.tokens + 1 = s.tokens ∧ s'.judgement = gmJ F s.judgement ∧
      check Q s'.judgement s'.cert = true ∧
      (∀ J d, ∃ k, Tree.EvalC s'.code (r15NetProofPair J d) (gtBool (check Q J d)) k) ∧
      (∃ k, Tree.EvalC s'.code (r15NetProofPair s'.judgement s'.cert) Tree.tt k) ∧
      (∃ k, Tree.EvalC (r15NetTranslate s.pres Q F ds) (r15NetProofPair s.judgement s.cert)
        (r15NetProofPair s'.judgement s'.cert) k) := by
  unfold n3pInstall at h
  by_cases htok : 1 ≤ s.tokens
  · rw [ite_eq_left htok] at h
    cases ht : n3pTranslate s.pres Q F ds s.judgement s.cert with
    | none =>
      rw [ht] at h
      cases h
    | some d' =>
      rw [ht] at h
      cases h
      have htree := n3pTranslate_tree ht
      refine ⟨rfl, by show s.tokens - 1 + 1 = s.tokens; omega, rfl, n3pTranslate_sound ht,
        fun J d => r15NetReceiver_total s.pres Q F ds J d, htree.2, htree.1⟩
  · rw [ite_eq_right htok] at h
    cases h

/-- The current evidence of an installed state holds in every actual model
of its presentation. -/
theorem n3pInstall_meaning {V : Type} [Inhabited V] {m : Nat}
    {E' : List (List (Fin m) × List (Fin m))} {s s' : n3pState} {F : GmMorph}
    {ds : List Deriv} (h : n3pInstall s (n3pPres m E') F ds = some s') {N : SetModel V}
    (hN : N.IsModel (n3pPres m E')) : N.Holds s'.judgement := by
  obtain ⟨_, _, _, hc, _⟩ := n3pInstall_spec h
  exact SetModel.gat_sound_of_WF (n3pPres_WF m E') hN (check_sound _ hc)

/-! ## A concrete two-step chain on N3's models -/

/-- Swap of two unary symbols. -/
def n3pSwap (i : Fin 2) : Fin 2 := if i.val = 0 then 1 else 0

/-- The second target: the image of presentation A under the swap. -/
def n3pTgtC : List (List (Fin 2) × List (Fin 2)) := [([0, 0], []), ([1], [1, 1])]

theorem n3pTgtC_contain : ∀ q ∈ n3pTgtA, r15DescMapEq n3pSwap q ∈ n3pTgtC := by decide

def n3pP0 : Pres := n3pPres 1 n3pSrcLaws
def n3pP1 : Pres := n3pPres 2 n3pTgtA
def n3pP2 : Pres := n3pPres 2 n3pTgtC
def n3pF1 : GmMorph := n3pMorph n3pSig n3pSrcLaws
def n3pD1 : List Deriv := n3pOblD 1 2 n3pSig n3pSrcLaws n3pTgtA
def n3pF2 : GmMorph := n3pMorph n3pSwap n3pTgtA
def n3pD2 : List Deriv := n3pOblD 2 2 n3pSwap n3pTgtA n3pTgtC

/-- Initial state: base presentation, allowance 2, its own receiver code and
the accepted source certificate. -/
def n3pS0 : n3pState :=
  ⟨n3pP0, 2, r15NetReceiver n3pP0 n3pP0 [] [], n3pSrcJ, r15DescAxD 2⟩

def n3pJ1 : Judgement := gmJ n3pF1 n3pSrcJ
def n3pC1 : Deriv := gmD n3pP0 n3pP1 n3pF1 n3pD1 n3pSrcJ (r15DescAxD 2)
def n3pS1 : n3pState := ⟨n3pP1, 1, r15NetReceiver n3pP0 n3pP1 n3pF1 n3pD1, n3pJ1, n3pC1⟩

def n3pJ2 : Judgement := gmJ n3pF2 n3pJ1
def n3pC2 : Deriv := gmD n3pP1 n3pP2 n3pF2 n3pD2 n3pJ1 n3pC1
def n3pS2 : n3pState := ⟨n3pP2, 0, r15NetReceiver n3pP1 n3pP2 n3pF2 n3pD2, n3pJ2, n3pC2⟩

theorem n3pStep1_translate :
    n3pTranslate n3pP0 n3pP1 n3pF1 n3pD1 n3pSrcJ (r15DescAxD 2) = some n3pC1 := by
  have hacc := n3pOblD_accepted n3pSig n3pSrcLaws n3pTgtA n3pTgtA_contain
  exact n3pTranslate_complete (n3pPres_scoped 1 n3pSrcLaws) (n3pPres_scoped 2 n3pTgtA)
    hacc.1 hacc.2 n3pSrc_check trivial

theorem n3pStep1_checked : check n3pP1 n3pJ1 n3pC1 = true :=
  n3pTranslate_sound n3pStep1_translate

/-- The second step migrates the certificate produced by the first. -/
theorem n3pStep2_translate : n3pTranslate n3pP1 n3pP2 n3pF2 n3pD2 n3pJ1 n3pC1 = some n3pC2 := by
  have hacc := n3pOblD_accepted n3pSwap n3pTgtA n3pTgtC n3pTgtC_contain
  exact n3pTranslate_complete (n3pPres_scoped 2 n3pTgtA) (n3pPres_scoped 2 n3pTgtC)
    hacc.1 hacc.2 n3pStep1_checked trivial

theorem n3pChain_step1 : n3pInstall n3pS0 n3pP1 n3pF1 n3pD1 = some n3pS1 :=
  n3pInstall_of (s := n3pS0) (by decide) n3pStep1_translate

/-- **Second change from the returned state.** -/
theorem n3pChain_step2 : n3pInstall n3pS1 n3pP2 n3pF2 n3pD2 = some n3pS2 :=
  n3pInstall_of (s := n3pS1) (by decide) n3pStep2_translate

/-- The allowance is exhausted: any further installation is refused, even a
valid one. -/
theorem n3pChain_step3_refused (Q : Pres) (F : GmMorph) (ds : List Deriv) :
    n3pInstall n3pS2 Q F ds = none :=
  n3pInstall_underfunded n3pS2 rfl Q F ds

/-- Later use: the code installed by the second step, run as a tree program
on the final evidence, accepts it; the evidence holds in every model of the
final presentation. -/
theorem n3pChain_later_use :
    (∃ k, Tree.EvalC n3pS2.code (r15NetProofPair n3pS2.judgement n3pS2.cert) Tree.tt k) ∧
      ∀ {V : Type} [Inhabited V] (N : SetModel V), N.IsModel n3pP2 → N.Holds n3pJ2 := by
  obtain ⟨_, _, _, _, _, hrun, _⟩ := n3pInstall_spec n3pChain_step2
  refine ⟨hrun, ?_⟩
  intro V inst N hN
  exact n3pInstall_meaning (E' := n3pTgtC) n3pChain_step2 hN

/-- The stored code's observation is nonconstant: it rejects a wrong
certificate for the same judgement. -/
theorem n3pChain_observation_nonconstant :
    ∃ k, Tree.EvalC n3pS2.code (r15NetProofPair n3pS2.judgement (r15DescAxD 1)) Tree.ff k := by
  obtain ⟨k, hk⟩ := r15NetReceiver_total n3pP1 n3pP2 n3pF2 n3pD2 n3pJ2 (r15DescAxD 1)
  have hbad : check n3pP2 n3pJ2 (r15DescAxD 1) = false := by decide
  rw [hbad] at hk
  exact ⟨k, hk⟩

/-- Changed private law: a target missing the image of a law cannot receive
the migration; the actual morphism checker rejects, so nothing installs. -/
def n3pTgtBad : List (List (Fin 2) × List (Fin 2)) := [([0, 0], [])]

theorem n3pChain_changedLaw :
    n3pInstall n3pS1 (n3pPres 2 n3pTgtBad) (n3pMorph n3pSwap n3pTgtA)
      (n3pOblD 2 2 n3pSwap n3pTgtA n3pTgtBad) = none := by
  apply n3pInstall_rejected
  have hbad : gmCheck n3pP1 (n3pPres 2 n3pTgtBad) (n3pMorph n3pSwap n3pTgtA)
      (n3pOblD 2 2 n3pSwap n3pTgtA n3pTgtBad) = false := by decide
  show n3pTranslate n3pP1 (n3pPres 2 n3pTgtBad) (n3pMorph n3pSwap n3pTgtA)
      (n3pOblD 2 2 n3pSwap n3pTgtA n3pTgtBad) n3pJ1 n3pC1 = none
  unfold n3pTranslate
  rw [hbad]
  simp

/-- Stale evidence: a state whose stored certificate does not check against
its current presentation installs nothing. -/
theorem n3pChain_stale :
    n3pInstall ⟨n3pPres 1 [([0], [0])], 2, Tree.leaf, n3pSrcJ, r15DescAxD 2⟩
      n3pP1 n3pF1 n3pD1 = none := by
  apply n3pInstall_rejected
  have hbad : check (n3pPres 1 [([0], [0])]) n3pSrcJ (r15DescAxD 2) = false :=
    n3pReject_stale
  show n3pTranslate (n3pPres 1 [([0], [0])]) n3pP1 n3pF1 n3pD1 n3pSrcJ (r15DescAxD 2) = none
  unfold n3pTranslate
  rw [hbad]
  simp

/-- Allowance accounting along the chain: 2 → 1 → 0. -/
theorem n3pChain_tokens : n3pS0.tokens = 2 ∧ n3pS1.tokens = 1 ∧ n3pS2.tokens = 0 :=
  ⟨rfl, rfl, rfl⟩

end TreeCalculus.Gat
