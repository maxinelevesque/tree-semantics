/-
N3 push, workstream F after review r1 (F19, F21, F22, F23): a tree program
that reads its allowance and its installed code from the serialized input
state, computes the debit, runs the stored code, and returns a state that is
a function of the input.

State layout (shared with `GatDescentPushController`):
`state = fork pres (fork allowance code)` with `allowance = Tree.num n`;
input `fork state payload`.

`n3pC2` uses only tree-calculus rules (triage, S, K) and accepted projection
programs; nothing is baked in:

* allowance zero (`leaf`) or a top-level `fork u v`: returns
  `fork state leaf`, the entire input state unchanged, answer `leaf`
  (`n3pC2_refuse`, `n3pC2_refuse_malformed`);
* canonical allowance `Tree.num (n+1)`: fetches `code` from the state, runs it
  on the payload with the S rule, and returns
  `fork (fork pres (fork (num n) code)) result` (`n3pC2_admit`, exact EvalC
  count `k + 120` for a code run of `k`).

Boundary: the positivity test inspects only the outer constructor, so any
`stem t` passes, including a non-numeral tail such as `stem (fork u v)`; its
debit is then `t`. Only `leaf` and top-level `fork` are refused, not every
non-numeral allowance.

Composed after the compiled controller `n3pK1`, the program reads the
receiver that `n3pK1` installed in its returned state `n3pKS1` and runs it on
the certificate `n3pK1` returned; the allowance goes 1 → 0, and the next call
on the returned state is refused with the state preserved
(`n3pC2Chain_exec`, `n3pC2Chain_next_refused`). Target acceptance is derived
from the source/morphism checks (`n3pController_exec_derived`), and the
controller's handwritten obligations are proved equal to the Cert producer's
output (`n3pKD1_eq`, `n3pKD2_eq`).

Not established: `n3pC2` is a debited use of installed code; it does not
change the original installer `n3pK1`, which still installs a constant next
state (review F19 is not fixed for `n3pK1`). This is not authentication or
replay prevention. Any party
holding an older state tree (for instance `n3pKS1` itself) can run the
program on it again; nothing records spending. The admitting branch runs
whatever code the state carries; no check of that code is made here. The
original `n3pK1` still accepts every resubmission of its baked state.
-/
import TreeCalculus.GatDescentPushCost
import TreeCalculus.GatDescentPushCert

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## Building blocks -/

/-- `x ↦ fork (A x) (B x)`. -/
def n3pC2Pair (A B : Tree) : Tree := .fork (.stem (gfbComp .leaf A)) B

theorem n3pC2Pair_exec {A B x a b : Tree} {m n : Nat} (hA : Tree.EvalC A x a m)
    (hB : Tree.EvalC B x b n) : Tree.EvalC (n3pC2Pair A B) x (.fork a b) (m + n + 5) :=
  (Tree.EvalC.s (r15NetCompose_cost hA (Tree.EvalC.leaf a)) hB (Tree.EvalC.stem a b)).cast
    (by omega)

/-- Constant function `x ↦ t`. -/
theorem n3pC2K_exec (t x : Tree) : Tree.EvalC (.fork .leaf t) x t 1 := Tree.EvalC.k t x

/-- The state's middle field `fork allowance code`. -/
def n3pC2Mid : Tree := gfbComp Tree.sndT Tree.fstT
def n3pC2Pres : Tree := gfbComp Tree.fstT Tree.fstT
def n3pC2Allow : Tree := gfbComp Tree.fstT n3pC2Mid
def n3pC2Code : Tree := gfbComp Tree.sndT n3pC2Mid

section fetch

variable (pres a c p : Tree)

theorem n3pC2Mid_exec :
    Tree.EvalC n3pC2Mid (.fork (.fork pres (.fork a c)) p) (.fork a c) 11 :=
  r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _)

theorem n3pC2Pres_exec : Tree.EvalC n3pC2Pres (.fork (.fork pres (.fork a c)) p) pres 8 :=
  r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)

theorem n3pC2Allow_exec : Tree.EvalC n3pC2Allow (.fork (.fork pres (.fork a c)) p) a 16 :=
  r15NetCompose_cost (n3pC2Mid_exec pres a c p) (Tree.gcFst _ _)

theorem n3pC2Code_exec : Tree.EvalC n3pC2Code (.fork (.fork pres (.fork a c)) p) c 19 :=
  r15NetCompose_cost (n3pC2Mid_exec pres a c p) (Tree.gcSnd _ _)

end fetch

/-- Run the stored code on the payload (S rule): `x ↦ (code x) (payload x)`. -/
def n3pC2Run : Tree := .fork (.stem n3pC2Code) Tree.sndT

theorem n3pC2Run_exec (pres a c p r : Tree) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Run (.fork (.fork pres (.fork a c)) p) r (k + 26) :=
  (Tree.EvalC.s (n3pC2Code_exec pres a c p) (Tree.gcSnd _ _) h).cast (by omega)

/-- Predecessor by triage: `stem u ↦ u`. -/
def n3pC2Pred : Tree := .fork (.fork .leaf Tree.idT) Tree.idT

theorem n3pC2Pred_exec (u : Tree) : Tree.EvalC n3pC2Pred (.stem u) u 5 :=
  Tree.EvalC.tstem (gtiI_run u)

def n3pC2Debit : Tree := gfbComp n3pC2Pred n3pC2Allow

theorem n3pC2Debit_exec (pres c p u : Tree) :
    Tree.EvalC n3pC2Debit (.fork (.fork pres (.fork (.stem u) c)) p) u 23 :=
  r15NetCompose_cost (n3pC2Allow_exec pres (.stem u) c p) (n3pC2Pred_exec u)

/-- The admitting branch: returned state and the code's answer. -/
def n3pC2Build : Tree :=
  n3pC2Pair (n3pC2Pair n3pC2Pres (n3pC2Pair n3pC2Debit n3pC2Code)) n3pC2Run

theorem n3pC2Build_exec (pres c p u r : Tree) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Build (.fork (.fork pres (.fork (.stem u) c)) p)
      (.fork (.fork pres (.fork u c)) r) (k + 91) :=
  (n3pC2Pair_exec
    (n3pC2Pair_exec (n3pC2Pres_exec pres (.stem u) c p)
      (n3pC2Pair_exec (n3pC2Debit_exec pres c p u) (n3pC2Code_exec pres (.stem u) c p)))
    (n3pC2Run_exec pres (.stem u) c p r h)).cast (by omega)

/-- The refusing branch: entire state preserved, answer `leaf`. -/
def n3pC2Keep : Tree := n3pC2Pair Tree.fstT (.fork .leaf .leaf)

theorem n3pC2Keep_exec (s p : Tree) : Tree.EvalC n3pC2Keep (.fork s p) (.fork s .leaf) 9 :=
  (n3pC2Pair_exec (Tree.gcFst s p) (n3pC2K_exec .leaf (.fork s p))).cast (by omega)

/-- Positive allowance test by triage: `leaf ↦ ff`, `stem _ ↦ tt`, `fork _ _ ↦ ff`. -/
def n3pC2IsPos : Tree := .fork (.fork .leaf (.fork .leaf Tree.tt)) (.fork .leaf (.fork .leaf .leaf))

def n3pC2Pos : Tree := gfbComp n3pC2IsPos n3pC2Allow

theorem n3pC2Pos_stem (pres c p u : Tree) :
    Tree.EvalC n3pC2Pos (.fork (.fork pres (.fork (.stem u) c)) p) Tree.tt 20 :=
  r15NetCompose_cost (n3pC2Allow_exec pres (.stem u) c p)
    (Tree.EvalC.tstem (n3pC2K_exec Tree.tt u))

theorem n3pC2Pos_leaf (pres c p : Tree) :
    Tree.EvalC n3pC2Pos (.fork (.fork pres (.fork .leaf c)) p) .leaf 19 :=
  r15NetCompose_cost (n3pC2Allow_exec pres .leaf c p) (Tree.EvalC.tleaf _ _ _)

theorem n3pC2Pos_fork (pres c p u v : Tree) :
    Tree.EvalC n3pC2Pos (.fork (.fork pres (.fork (.fork u v) c)) p) .leaf 21 :=
  r15NetCompose_cost (n3pC2Allow_exec pres (.fork u v) c p)
    (Tree.EvalC.tfork (n3pC2K_exec (.fork .leaf .leaf) u) (n3pC2K_exec .leaf v))

/-- Select the branch from the test: `tt ↦ Build`, `ff ↦ Keep`. -/
def n3pC2Sel : Tree := .fork (.fork n3pC2Keep (.fork .leaf n3pC2Build)) .leaf

/-- **The controller.** `x ↦ (Sel (Pos x)) x`. -/
def n3pC2Ctl : Tree := .fork (.stem (gfbComp n3pC2Sel n3pC2Pos)) Tree.idT

/-! ## Contracts -/

/-- **Admission computes the debit and runs the stored code.** -/
theorem n3pC2_admit (pres c p r : Tree) (t : Nat) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (Tree.num (t + 1)) c)) p)
      (.fork (.fork pres (.fork (Tree.num t) c)) r) (k + 120) := by
  have hsel : Tree.EvalC (gfbComp n3pC2Sel n3pC2Pos)
      (.fork (.fork pres (.fork (.stem (Tree.num t)) c)) p) n3pC2Build 24 :=
    r15NetCompose_cost (n3pC2Pos_stem pres c p (Tree.num t))
      (Tree.EvalC.tstem (n3pC2K_exec n3pC2Build .leaf))
  exact (Tree.EvalC.s hsel (gtiI_run _) (n3pC2Build_exec pres c p (Tree.num t) r h)).cast
    (by omega)

/-- **Zero allowance is refused**, whatever the code and payload; the entire
input state is returned unchanged. -/
theorem n3pC2_refuse (pres c p : Tree) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (Tree.num 0) c)) p)
      (.fork (.fork pres (.fork (Tree.num 0) c)) .leaf) 36 := by
  have hsel : Tree.EvalC (gfbComp n3pC2Sel n3pC2Pos)
      (.fork (.fork pres (.fork .leaf c)) p) n3pC2Keep 22 :=
    r15NetCompose_cost (n3pC2Pos_leaf pres c p) (Tree.EvalC.tleaf _ _ _)
  exact (Tree.EvalC.s hsel (gtiI_run _) (n3pC2Keep_exec _ p)).cast (by omega)

/-- An allowance with top-level `fork` is refused the same way. A `stem t`
with non-numeral tail `t` is not covered: it passes positivity. -/
theorem n3pC2_refuse_malformed (pres c p u v : Tree) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (.fork u v) c)) p)
      (.fork (.fork pres (.fork (.fork u v) c)) .leaf) 38 := by
  have hsel : Tree.EvalC (gfbComp n3pC2Sel n3pC2Pos)
      (.fork (.fork pres (.fork (.fork u v) c)) p) n3pC2Keep 24 :=
    r15NetCompose_cost (n3pC2Pos_fork pres c p u v) (Tree.EvalC.tleaf _ _ _)
  exact (Tree.EvalC.s hsel (gtiI_run _) (n3pC2Keep_exec _ p)).cast (by omega)

/-- From a canonical admitted allowance, every run returns exactly the
debited state (the output is a function of the input for this program; the
original installer `n3pController` is unchanged). -/
theorem n3pC2_unique (pres c p r : Tree) (t : Nat) {k : Nat} (h : Tree.EvalC c p r k)
    {out : Tree} {m : Nat}
    (hm : Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (Tree.num (t + 1)) c)) p) out m) :
    out = .fork (.fork pres (.fork (Tree.num t) c)) r ∧ m = k + 120 :=
  hm.det (n3pC2_admit pres c p r t h)

/-! ## Review follow-ups on the existing controller -/

/-- Target acceptance derived from the source and morphism checks (F22). -/
theorem n3pController_exec_derived (P Q : Pres) (F : GmMorph) (ds : List Deriv) (S0 S1 : Tree)
    (J : Judgement) (d : Deriv) (hP : P.scoped = true) (hQ : Q.scoped = true)
    (hJ : gmArgsOK J) (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) :
    ∃ u v,
      Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
        (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) u ∧
      Tree.EvalC (r15NetReceiver P Q F ds) (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))
        Tree.tt v ∧
      Tree.EvalC (n3pController P Q F ds S0 S1) (.fork S0 (r15NetProofPair J d))
        (.stem (.fork S1 (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))))
        (n3pCtlAuthCost S0 S0 + u + v + n3pCtlPackageCost S1 + 45) :=
  n3pController_exec P Q F ds S0 S1 J d hc hF hR (gmD_ok hP hQ hF hR d hc hJ)

/-- The controller's handwritten obligations are the Cert producer's output (F23). -/
theorem n3pKD1_eq : n3pKD1 = n3pOblD 1 2 n3pKSig1 n3pKLaws0 n3pKLaws1 := by rfl

theorem n3pKD2_eq : n3pKD2 = n3pOblD 2 2 n3pKSig2 n3pKLaws1 n3pKLaws2 := by rfl

/-- Hence the Cert host pipeline returns the controller's first certificate. -/
theorem n3pK_cert_pipeline :
    n3pTranslate n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKJ0 n3pKC0 = some n3pKC1 :=
  n3pTranslate_complete (Pres.scoped_of_WF (n3pPres_WF 1 n3pKLaws0))
    (Pres.scoped_of_WF (n3pPres_WF 2 n3pKLaws1)) n3pKF1_checked n3pKF1_regular n3pKC0_checked
    trivial

/-! ## Executed install, then use of the installed code from the returned state -/

/-- One program: the compiled controller `n3pK1` installs, the unwrap exposes
its returned state and certificate, and `n3pC2` fetches the receiver
installed in that state and runs it on that certificate. -/
def n3pC2Chain : Tree := gfbComp n3pC2Ctl (gfbComp gnpRouteUnwrap n3pK1)

theorem n3pKS1_layout :
    n3pKS1 = .fork (gtPres n3pKP1)
      (.fork (Tree.num (0 + 1)) (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) := rfl

/-- **Install and later use in one executed program**, with an exact count:
the installed receiver accepts the installed certificate, and the allowance
in the returned state goes from 1 to 0. -/
theorem n3pC2Chain_exec :
    Tree.EvalC n3pC2Chain (.fork n3pKS0 (r15NetProofPair n3pKJ0 n3pKC0))
      (.fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) Tree.tt)
      (n3pK1Cost + 5 + 2 + (n3pKRcW1 + 18 + 120) + 2) := by
  have h2 := n3pC2_admit (gtPres n3pKP1) (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)
    (r15NetProofPair n3pKJ1 n3pKC1) Tree.tt 0 n3pKRc1_exact
  rw [← n3pKS1_layout] at h2
  exact r15NetCompose_cost (r15NetCompose_cost n3pK1_exact (gnpRoute_unwrap _)) h2

/-- The next call on the returned state is refused; the state is preserved. -/
theorem n3pC2Chain_next_refused (payload : Tree) :
    Tree.EvalC n3pC2Ctl
      (.fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) payload)
      (.fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) .leaf) 36 :=
  n3pC2_refuse _ _ payload

/-- The stored code's answer is not constant: on a wrong certificate, from the
same returned state with allowance, it answers `ff` (still debiting). -/
theorem n3pC2_wrong_certificate :
    ∃ m, Tree.EvalC n3pC2Ctl (.fork n3pKS1 (r15NetProofPair n3pKJ1 (r15DescAxD 1)))
      (.fork (n3pCtlState n3pKP1 0 (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)) Tree.ff) m := by
  obtain ⟨k, hk⟩ := r15NetReceiver_total n3pKP0 n3pKP1 n3pKF1 n3pKD1 n3pKJ1 (r15DescAxD 1)
  have hbad : check n3pKP1 n3pKJ1 (r15DescAxD 1) = false := by decide +kernel
  rw [hbad] at hk
  have h := n3pC2_admit (gtPres n3pKP1) (r15NetReceiver n3pKP0 n3pKP1 n3pKF1 n3pKD1)
    (r15NetProofPair n3pKJ1 (r15DescAxD 1)) Tree.ff 0 hk
  rw [← n3pKS1_layout] at h
  exact ⟨_, h⟩

/-- Allowance arithmetic is computed: from allowance 5 the returned state
carries 4, for any stored code run. -/
theorem n3pC2_allowance_computed (pres c p r : Tree) {k : Nat} (h : Tree.EvalC c p r k) :
    Tree.EvalC n3pC2Ctl (.fork (.fork pres (.fork (Tree.num 5) c)) p)
      (.fork (.fork pres (.fork (Tree.num 4) c)) r) (k + 120) :=
  n3pC2_admit pres c p r 4 h

end TreeCalculus.Gat
