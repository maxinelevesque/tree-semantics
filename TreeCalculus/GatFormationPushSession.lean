/-
# N5 push C/E: a fixed compiled driver for recurrent paid reciprocal formation

One fixed tree `gfpDriver` takes two peer states and a RUNTIME list of
request pairs `(a_j, b_j)` (A's and B's independent private requests for
round j, delivered to their owners as canonical source certificates).

* Round 1 (`gfpRound1`): each peer loads its own request through the accepted
  checked ingest; then the accepted `gnpSignalReciprocal` runs: A's request
  selects B's installation, B revalidates its retained request in B's NEW
  presentation and replies, and the reply selects A's installation.
* Every later round (`gfpRoundN`): a token guard reads both actual allowance
  fields; with at least two tokens each it runs the paid retraction of both
  installed states (GatFormationPushRetract), loads the new own requests,
  and runs the same reciprocal. Otherwise it REFUSES and returns the previous
  installed states unchanged (`gfp_roundN_exhausted_left/right`).
* `gfpLoop` is a self-applicative tree loop over the runtime list; its exact
  overhead is 33 rules at the end and 100 rules per round
  (`gfp_loop_body_exec`), with a malformed-list refusal.

All states are the literal returned states; nothing is reselected or reset.
`gfp_driver_exec` covers every finite session from valid base peers whose
allowances are `m + 2L + 1` and `n + 2L + 1` (L later rounds), ending at
exactly `m` and `n`. The final states are computed by `gfpFold`; each round
adds three checked history entries (`gfp_fold_history`).

Cost accounting (E) is in rule counts only: the loop recurrence
`gfp_session_cost`, the per-round cut decomposition
`gfp_round_core_exec` (rA+rB+cA+cB+u+106) and the guard (+64). The witnesses
rA, rB, cA, cB, u are the existential counts of the accepted retract/ingest/
reciprocal executions; no closed arithmetic bound for GAT checking/translation
is claimed. EvalC is not heap, allocation, wall time or physical payment.

Also here: `gfpSignalAdmit`, a failure-aware retaining wrapper around the
accepted Signal ingress (malformed/unlisted messages and exhaustion return
`fork receiver leaf`; success returns `stem output`).

Not proved here: authentication or replay prevention, convergence beyond the
supplied finite session, strategic cooperation, external communication correspondence, or a
timing-secrecy claim. New source; UNCOMPILED until a parent-granted check.
-/
import TreeCalculus.GatFormationPushAdmit
import TreeCalculus.GatFormationPushRetract

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## A fixed tree-level loop over a runtime-supplied finite list -/

def gfpLoopGetRest : Tree := gfbComp Tree.sndT Tree.sndT
def gfpLoopDone : Tree := gfbComp Tree.fstT Tree.sndT
def gfpLoopGetReq : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.sndT)
def gfpLoopGetTail : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT Tree.sndT)

def gfpLoopNewIn (R : Tree) : Tree :=
  gnpPairPrograms Tree.fstT
    (gnpPairPrograms (gfbComp R (gnpPairPrograms gfpLoopDone gfpLoopGetReq)) gfpLoopGetTail)

/-- Apply the actual self copy to the new state and remaining list. -/
def gfpLoopRec (R : Tree) : Tree := .fork (.stem Tree.fstT) (gfpLoopNewIn R)

def gfpLoopDispatch (R : Tree) : Tree :=
  .fork (.fork gfpLoopDone (.fork .leaf (.fork .leaf .leaf))) (.fork .leaf (.fork .leaf (gfpLoopRec R)))

/-- Input `fork self (fork state list)`; dispatch on the list's shape. -/
def gfpLoopBody (R : Tree) : Tree := .fork (.stem (gfbComp (gfpLoopDispatch R) gfpLoopGetRest)) Tree.idT

def gfpLoop (R : Tree) : Tree := gfbComp (gfpLoopBody R) (.stem (gfpLoopBody R))

/-- The executed session relation: each step is an actual run of `R` on the
previous actual output and the next runtime list element. -/
inductive gfpSession (R : Tree) : Tree → List Tree → Tree → Nat → Prop where
  | nil (s : Tree) : gfpSession R s [] s 33
  | cons {s req s' : Tree} {reqs : List Tree} {f : Tree} {n k : Nat} :
      Tree.EvalC R (.fork s req) s' n → gfpSession R s' reqs f k →
      gfpSession R s (req :: reqs) f (n + k + 100)

theorem gfp_loop_body_exec {R s f : Tree} {reqs : List Tree} {k : Nat}
    (h : gfpSession R s reqs f k) :
    Tree.EvalC (gfpLoopBody R) (.fork (gfpLoopBody R) (.fork s (Tree.encEnv reqs))) f k := by
  induction h with
  | nil s =>
    have hr : Tree.EvalC gfpLoopGetRest (.fork (gfpLoopBody R) (.fork s .leaf)) .leaf 14 :=
      r15NetCompose_cost (Tree.gcSnd (gfpLoopBody R) (.fork s .leaf)) (Tree.gcSnd s .leaf)
    have hd : Tree.EvalC (gfpLoopDispatch R) .leaf gfpLoopDone 1 :=
      Tree.EvalC.tleaf gfpLoopDone (.fork .leaf (.fork .leaf .leaf))
        (.fork .leaf (.fork .leaf (gfpLoopRec R)))
    have hdone : Tree.EvalC gfpLoopDone (.fork (gfpLoopBody R) (.fork s .leaf)) s 11 :=
      r15NetCompose_cost (Tree.gcSnd (gfpLoopBody R) (.fork s .leaf)) (Tree.gcFst s .leaf)
    exact (Tree.EvalC.s (r15NetCompose_cost hr hd)
      (gtiI_run (.fork (gfpLoopBody R) (.fork s .leaf))) hdone).cast (by omega)
  | @cons s req s' reqs f n k hR _ ih =>
    have hz := Tree.gcSnd (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs)))
    have hr : Tree.EvalC gfpLoopGetRest (.fork (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs))))
        (.fork req (Tree.encEnv reqs)) 14 :=
      r15NetCompose_cost hz (Tree.gcSnd s (.fork req (Tree.encEnv reqs)))
    have hd : Tree.EvalC (gfpLoopDispatch R) (.fork req (Tree.encEnv reqs)) (gfpLoopRec R) 3 :=
      Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf (gfpLoopRec R)) req)
        (Tree.EvalC.k (gfpLoopRec R) (Tree.encEnv reqs))
    have hS : Tree.EvalC gfpLoopDone (.fork (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs)))) s 11 :=
      r15NetCompose_cost hz (Tree.gcFst s (.fork req (Tree.encEnv reqs)))
    have hq : Tree.EvalC gfpLoopGetReq (.fork (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs))))
        req 19 :=
      r15NetCompose_cost hr (Tree.gcFst req (Tree.encEnv reqs))
    have ht : Tree.EvalC gfpLoopGetTail (.fork (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs))))
        (Tree.encEnv reqs) 22 :=
      r15NetCompose_cost hr (Tree.gcSnd req (Tree.encEnv reqs))
    have hround := r15NetCompose_cost (gnpPairPrograms_exec hS hq) hR
    have hinner := gnpPairPrograms_exec hround ht
    have hnew := gnpPairPrograms_exec
      (Tree.gcFst (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs)))) hinner
    have hrec := Tree.EvalC.s
      (Tree.gcFst (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs)))) hnew ih
    exact (Tree.EvalC.s (r15NetCompose_cost hr hd)
      (gtiI_run (.fork (gfpLoopBody R) (.fork s (.fork req (Tree.encEnv reqs))))) hrec).cast (by omega)

theorem gfp_loop_exec {R s f : Tree} {reqs : List Tree} {k : Nat}
    (h : gfpSession R s reqs f k) :
    Tree.EvalC (gfpLoop R) (.fork s (Tree.encEnv reqs)) f (k + 3) :=
  (r15NetCompose_cost (Tree.EvalC.stem (gfpLoopBody R) (.fork s (Tree.encEnv reqs)))
    (gfp_loop_body_exec h)).cast (by omega)

/-- A malformed runtime list (a stem) is refused with `leaf`. -/
theorem gfp_loop_body_malformed (R s u : Tree) :
    Tree.EvalC (gfpLoopBody R) (.fork (gfpLoopBody R) (.fork s (.stem u))) .leaf 24 := by
  have hr : Tree.EvalC gfpLoopGetRest (.fork (gfpLoopBody R) (.fork s (.stem u))) (.stem u) 14 :=
    r15NetCompose_cost (Tree.gcSnd (gfpLoopBody R) (.fork s (.stem u))) (Tree.gcSnd s (.stem u))
  have hd : Tree.EvalC (gfpLoopDispatch R) (.stem u) (.fork .leaf .leaf) 2 :=
    Tree.EvalC.tstem (Tree.EvalC.k (.fork .leaf .leaf) u)
  exact (Tree.EvalC.s (r15NetCompose_cost hr hd)
    (gtiI_run (.fork (gfpLoopBody R) (.fork s (.stem u))))
    (Tree.EvalC.k .leaf (.fork (gfpLoopBody R) (.fork s (.stem u))))).cast (by omega)

/-- E: the loop's rule count is 33 + 100 per round plus the actual round runs. -/
theorem gfp_session_cost {R s f : Tree} {reqs : List Tree} {k : Nat}
    (h : gfpSession R s reqs f k) :
    ∃ costs : List Nat, costs.length = reqs.length ∧ k = 33 + 100 * reqs.length + costs.sum := by
  induction h with
  | nil s => exact ⟨[], rfl, by simp⟩
  | @cons s req s' reqs f n k _ _ ih =>
    obtain ⟨cs, hl, hk⟩ := ih
    refine ⟨n :: cs, by simp [hl], ?_⟩
    rw [hk]
    simp only [List.length_cons, List.sum_cons]
    omega

/-! ## An executed allowance guard with a retaining refusal branch -/

def gfpSelBX (yes : Tree) : Tree :=
  .fork (.fork Tree.fstT (.fork .leaf yes)) (.fork .leaf (.fork .leaf Tree.fstT))

def gfpSelB (yes : Tree) : Tree :=
  .fork (.fork Tree.fstT (gfpSelBX yes)) (.fork .leaf (.fork .leaf Tree.fstT))

def gfpSelXA (yes : Tree) : Tree :=
  .fork (.fork (.fork .leaf Tree.fstT) (.fork .leaf (gfpSelB yes)))
    (.fork .leaf (.fork .leaf (.fork .leaf Tree.fstT)))

def gfpSelY (yes : Tree) : Tree :=
  .fork (.fork (.fork .leaf Tree.fstT) (gfpSelXA yes))
    (.fork .leaf (.fork .leaf (.fork .leaf Tree.fstT)))

/-- On `fork tokA tokB`: `yes` iff both unary allowances are at least two;
otherwise the retaining projection `fstT`. -/
def gfpSelector (yes : Tree) : Tree := .fork (.fork .leaf .leaf) (gfpSelY yes)

theorem gfp_selector_yes (yes u v : Tree) :
    Tree.EvalC (gfpSelector yes) (.fork (.stem (.stem u)) (.stem (.stem v))) yes 7 :=
  Tree.EvalC.tfork (Tree.EvalC.tstem (Tree.EvalC.tstem (Tree.EvalC.k (gfpSelB yes) u)))
    (Tree.EvalC.tstem (Tree.EvalC.tstem (Tree.EvalC.k yes v)))

theorem gfp_selector_left_zero (yes tokB : Tree) :
    Tree.EvalC (gfpSelector yes) (.fork .leaf tokB) Tree.fstT 3 :=
  Tree.EvalC.tfork (Tree.EvalC.tleaf (.fork .leaf Tree.fstT) (gfpSelXA yes)
      (.fork .leaf (.fork .leaf (.fork .leaf Tree.fstT))))
    (Tree.EvalC.k Tree.fstT tokB)

theorem gfp_selector_left_one (yes tokB : Tree) :
    Tree.EvalC (gfpSelector yes) (.fork (.stem .leaf) tokB) Tree.fstT 4 :=
  Tree.EvalC.tfork (Tree.EvalC.tstem (Tree.EvalC.tleaf (.fork .leaf Tree.fstT) (.fork .leaf (gfpSelB yes))
      (.fork .leaf (.fork .leaf (.fork .leaf Tree.fstT)))))
    (Tree.EvalC.k Tree.fstT tokB)

theorem gfp_selector_right_zero (yes u : Tree) :
    Tree.EvalC (gfpSelector yes) (.fork (.stem (.stem u)) .leaf) Tree.fstT 5 :=
  Tree.EvalC.tfork (Tree.EvalC.tstem (Tree.EvalC.tstem (Tree.EvalC.k (gfpSelB yes) u)))
    (Tree.EvalC.tleaf Tree.fstT (gfpSelBX yes) (.fork .leaf (.fork .leaf Tree.fstT)))

theorem gfp_selector_right_one (yes u : Tree) :
    Tree.EvalC (gfpSelector yes) (.fork (.stem (.stem u)) (.stem .leaf)) Tree.fstT 6 :=
  Tree.EvalC.tfork (Tree.EvalC.tstem (Tree.EvalC.tstem (Tree.EvalC.k (gfpSelB yes) u)))
    (Tree.EvalC.tstem (Tree.EvalC.tleaf Tree.fstT (.fork .leaf yes) (.fork .leaf (.fork .leaf Tree.fstT))))

def gfpGetTokA : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT))
def gfpGetTokB : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT))

/-- Read both actual allowance fields from the current state pair. -/
def gfpProbe : Tree := gnpPairPrograms gfpGetTokA gfpGetTokB

theorem gfp_probe_exec (metaA restA metaB restB tokA tokB req : Tree) :
    Tree.EvalC gfpProbe
      (.fork (.fork (.fork (.fork metaA tokA) restA) (.fork (.fork metaB tokB) restB)) req)
      (.fork tokA tokB) 50 :=
  gnpPairPrograms_exec
    (r15NetCompose_cost
      (r15NetCompose_cost
        (r15NetCompose_cost
          (Tree.gcFst (.fork (.fork (.fork metaA tokA) restA) (.fork (.fork metaB tokB) restB)) req)
          (Tree.gcFst (.fork (.fork metaA tokA) restA) (.fork (.fork metaB tokB) restB)))
        (Tree.gcFst (.fork metaA tokA) restA))
      (Tree.gcSnd metaA tokA))
    (r15NetCompose_cost
      (r15NetCompose_cost
        (r15NetCompose_cost
          (Tree.gcFst (.fork (.fork (.fork metaA tokA) restA) (.fork (.fork metaB tokB) restB)) req)
          (Tree.gcSnd (.fork (.fork metaA tokA) restA) (.fork (.fork metaB tokB) restB)))
        (Tree.gcFst (.fork metaB tokB) restB))
      (Tree.gcSnd metaB tokB))

theorem gfp_probe_signal (sA sB : gnpSignalData) (tA tB : Nat) (req : Tree) :
    Tree.EvalC gfpProbe (.fork (.fork (gnpSignalDataCode tA sA) (gnpSignalDataCode tB sB)) req)
      (.fork (Tree.num tA) (Tree.num tB)) 50 :=
  gfp_probe_exec (gnpSignalMeta sA.choice)
    (.fork (r15NetProofPair (gnpReceivedJ sA.bit) sA.certificate) (gnpRepeatHistoryCode sA.history))
    (gnpSignalMeta sB.choice)
    (.fork (r15NetProofPair (gnpReceivedJ sB.bit) sB.certificate) (gnpRepeatHistoryCode sB.history))
    (Tree.num tA) (Tree.num tB) req

/-- Input `fork state request`. The selected branch is applied to the input. -/
def gfpGuard (yes : Tree) : Tree := .fork (.stem (gfbComp (gfpSelector yes) gfpProbe)) Tree.idT

theorem gfp_guard_yes {yes z r u v : Tree} {k : Nat}
    (hp : Tree.EvalC gfpProbe z (.fork (.stem (.stem u)) (.stem (.stem v))) 50)
    (hy : Tree.EvalC yes z r k) : Tree.EvalC (gfpGuard yes) z r (k + 64) :=
  (Tree.EvalC.s (r15NetCompose_cost hp (gfp_selector_yes yes u v)) (gtiI_run z) hy).cast (by omega)

theorem gfp_guard_no {yes S req tokens : Tree} {s : Nat}
    (hp : Tree.EvalC gfpProbe (.fork S req) tokens 50)
    (hs : Tree.EvalC (gfpSelector yes) tokens Tree.fstT s) :
    Tree.EvalC (gfpGuard yes) (.fork S req) S (s + 60) :=
  (Tree.EvalC.s (r15NetCompose_cost hp hs) (gtiI_run (.fork S req)) (Tree.gcFst S req)).cast (by omega)

/-! ## One paid reciprocal round on literal returned states -/

/-- The two independent own requests of one round. -/
def gfpReq (a b : Bool) : Tree := .fork (gnpSourcePair a) (gnpSourcePair b)

def gfpRetractBoth : Tree :=
  gnpPairPrograms
    (gnpPairPrograms (gfbComp gfpRetract (gfbComp Tree.fstT Tree.fstT))
      (gfbComp gfpRetract (gfbComp Tree.sndT Tree.fstT)))
    Tree.sndT

def gfpLoadBoth : Tree :=
  gnpPairPrograms
    (gfbComp gnpRepeatIngest (gnpPairPrograms (gfbComp Tree.fstT Tree.fstT) (gfbComp Tree.fstT Tree.sndT)))
    (gfbComp gnpRepeatIngest (gnpPairPrograms (gfbComp Tree.sndT Tree.fstT) (gfbComp Tree.sndT Tree.sndT)))

def gfpRound1 : Tree := gfbComp gnpSignalReciprocal gfpLoadBoth

def gfpRoundCore : Tree := gfbComp gfpRound1 gfpRetractBoth

def gfpRoundN : Tree := gfpGuard gfpRoundCore

theorem gfp_load_both_exec (pA pB : gnpSignalPeer) (tA tB : Nat) (a b : Bool) :
    ∃ cA cB,
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode tA pA) (gnpSourcePair a))
        (gnpSignalPeerCode tA (gfpLoadPeer pA a)) cA ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode tB pB) (gnpSourcePair b))
        (gnpSignalPeerCode tB (gfpLoadPeer pB b)) cB ∧
      Tree.EvalC gfpLoadBoth
        (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (gfpReq a b))
        (.fork (gnpSignalPeerCode tA (gfpLoadPeer pA a)) (gnpSignalPeerCode tB (gfpLoadPeer pB b)))
        (cA + cB + 63) := by
  obtain ⟨cA, hcA⟩ := gfp_load_exec pA tA a
  obtain ⟨cB, hcB⟩ := gfp_load_exec pB tB b
  have hbA := r15NetCompose_cost
    (Tree.gcFst (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (gfpReq a b))
    (Tree.gcFst (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB))
  have hqA := r15NetCompose_cost
    (Tree.gcSnd (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (gfpReq a b))
    (Tree.gcFst (gnpSourcePair a) (gnpSourcePair b))
  have hbB := r15NetCompose_cost
    (Tree.gcFst (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (gfpReq a b))
    (Tree.gcSnd (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB))
  have hqB := r15NetCompose_cost
    (Tree.gcSnd (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) (gfpReq a b))
    (Tree.gcSnd (gnpSourcePair a) (gnpSourcePair b))
  refine ⟨cA, cB, hcA, hcB, ?_⟩
  exact (gnpPairPrograms_exec
    (r15NetCompose_cost (gnpPairPrograms_exec hbA hqA) hcA)
    (r15NetCompose_cost (gnpPairPrograms_exec hbB hqB) hcB)).cast (by omega)

theorem gfp_retract_both_exec (sA sB : gnpSignalData) (m n : Nat) (req : Tree)
    (hA : check (gnpSignalPres sA.choice) (gnpReceivedJ sA.bit) sA.certificate = true)
    (hB : check (gnpSignalPres sB.choice) (gnpReceivedJ sB.bit) sB.certificate = true) :
    ∃ rA rB,
      Tree.EvalC gfpRetract (gnpSignalDataCode (m + 1) sA) (gnpSignalPeerCode m (gfpRetractPeer sA)) rA ∧
      Tree.EvalC gfpRetract (gnpSignalDataCode (n + 1) sB) (gnpSignalPeerCode n (gfpRetractPeer sB)) rB ∧
      Tree.EvalC gfpRetractBoth
        (.fork (.fork (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB)) req)
        (.fork (.fork (gnpSignalPeerCode m (gfpRetractPeer sA)) (gnpSignalPeerCode n (gfpRetractPeer sB))) req)
        (rA + rB + 39) := by
  obtain ⟨rA, hrA⟩ := gfp_retract_data_exec sA m hA
  obtain ⟨rB, hrB⟩ := gfp_retract_data_exec sB n hB
  have hgA := r15NetCompose_cost
    (Tree.gcFst (.fork (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB)) req)
    (Tree.gcFst (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB))
  have hgB := r15NetCompose_cost
    (Tree.gcFst (.fork (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB)) req)
    (Tree.gcSnd (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB))
  refine ⟨rA, rB, hrA, hrB, ?_⟩
  exact (gnpPairPrograms_exec
    (gnpPairPrograms_exec (r15NetCompose_cost hgA hrA) (r15NetCompose_cost hgB hrB))
    (Tree.gcSnd (.fork (gnpSignalDataCode (m + 1) sA) (gnpSignalDataCode (n + 1) sB)) req)).cast (by omega)

/-- E: every cut of one later round is an actual execution inside the same
run, and the round's count is the sum of these witnesses plus 106. -/
theorem gfp_round_core_exec (sA sB : gnpSignalData) (m n : Nat) (a b : Bool)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) :
    ∃ rA rB cA cB u,
      Tree.EvalC gfpRetract (gnpSignalDataCode (m + 1 + 1) sA)
        (gnpSignalPeerCode (m + 1) (gfpRetractPeer sA)) rA ∧
      Tree.EvalC gfpRetract (gnpSignalDataCode (n + 1 + 1) sB)
        (gnpSignalPeerCode (n + 1) (gfpRetractPeer sB)) rB ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode (m + 1) (gfpRetractPeer sA)) (gnpSourcePair a))
        (gnpSignalPeerCode (m + 1) (gfpLoadPeer (gfpRetractPeer sA) a)) cA ∧
      Tree.EvalC gnpRepeatIngest (.fork (gnpSignalPeerCode (n + 1) (gfpRetractPeer sB)) (gnpSourcePair b))
        (gnpSignalPeerCode (n + 1) (gfpLoadPeer (gfpRetractPeer sB) b)) cB ∧
      Tree.EvalC gnpSignalReciprocal
        (.fork (gnpSignalPeerCode (m + 1) (gfpLoadPeer (gfpRetractPeer sA) a))
          (gnpSignalPeerCode (n + 1) (gfpLoadPeer (gfpRetractPeer sB) b)))
        (.fork (gnpSignalDataCode m (gfpAdvance sA a b)) (gnpSignalDataCode n (gfpAdvance sB b a))) u ∧
      Tree.EvalC gfpRoundCore
        (.fork (.fork (gnpSignalDataCode (m + 1 + 1) sA) (gnpSignalDataCode (n + 1 + 1) sB)) (gfpReq a b))
        (.fork (gnpSignalDataCode m (gfpAdvance sA a b)) (gnpSignalDataCode n (gfpAdvance sB b a)))
        (rA + rB + cA + cB + u + 106) := by
  obtain ⟨rA, rB, hrA, hrB, hRB⟩ := gfp_retract_both_exec sA sB (m + 1) (n + 1) (gfpReq a b) hA.1 hB.1
  obtain ⟨cA, cB, hcA, hcB, hL⟩ := gfp_load_both_exec (gfpRetractPeer sA) (gfpRetractPeer sB)
    (m + 1) (n + 1) a b
  obtain ⟨u, v, _, _, hrec, _, _⟩ := gnpSignal_reciprocal_exec (gfpLoadPeer (gfpRetractPeer sA) a)
    (gfpLoadPeer (gfpRetractPeer sB) b) m n
    (gfp_load_valid _ (gfp_retract_peer_valid sA hA) a) (gfp_load_valid _ (gfp_retract_peer_valid sB hB) b)
  refine ⟨rA, rB, cA, cB, u + v + 2, hrA, hrB, hcA, hcB, hrec, ?_⟩
  exact (r15NetCompose_cost hRB (r15NetCompose_cost hL hrec)).cast (by omega)

theorem gfp_roundN_exec (sA sB : gnpSignalData) (m n : Nat) (a b : Bool)
    (hA : gnpSignalInvariant sA) (hB : gnpSignalInvariant sB) :
    ∃ k, Tree.EvalC gfpRoundN
      (.fork (.fork (gnpSignalDataCode (m + 2) sA) (gnpSignalDataCode (n + 2) sB)) (gfpReq a b))
      (.fork (gnpSignalDataCode m (gfpAdvance sA a b)) (gnpSignalDataCode n (gfpAdvance sB b a))) k := by
  obtain ⟨rA, rB, cA, cB, u, _, _, _, _, _, hcore⟩ := gfp_round_core_exec sA sB m n a b hA hB
  exact ⟨_, gfp_guard_yes (u := Tree.num m) (v := Tree.num n)
    (gfp_probe_signal sA sB (m + 2) (n + 2) (gfpReq a b)) hcore⟩

/-- Exhaustion is an executed refusal that retains both installed states. -/
theorem gfp_roundN_exhausted_left (sA sB : gnpSignalData) (tA tB : Nat) (req : Tree) (h : tA < 2) :
    ∃ k, Tree.EvalC gfpRoundN (.fork (.fork (gnpSignalDataCode tA sA) (gnpSignalDataCode tB sB)) req)
      (.fork (gnpSignalDataCode tA sA) (gnpSignalDataCode tB sB)) k := by
  have hp := gfp_probe_signal sA sB tA tB req
  cases tA with
  | zero => exact ⟨_, gfp_guard_no hp (gfp_selector_left_zero gfpRoundCore (Tree.num tB))⟩
  | succ t =>
    cases t with
    | zero => exact ⟨_, gfp_guard_no hp (gfp_selector_left_one gfpRoundCore (Tree.num tB))⟩
    | succ t => exact absurd h (by omega)

theorem gfp_roundN_exhausted_right (sA sB : gnpSignalData) (m tB : Nat) (req : Tree) (h : tB < 2) :
    ∃ k, Tree.EvalC gfpRoundN
      (.fork (.fork (gnpSignalDataCode (m + 2) sA) (gnpSignalDataCode tB sB)) req)
      (.fork (gnpSignalDataCode (m + 2) sA) (gnpSignalDataCode tB sB)) k := by
  have hp := gfp_probe_signal sA sB (m + 2) tB req
  cases tB with
  | zero => exact ⟨_, gfp_guard_no hp (gfp_selector_right_zero gfpRoundCore (Tree.num m))⟩
  | succ t =>
    cases t with
    | zero => exact ⟨_, gfp_guard_no hp (gfp_selector_right_one gfpRoundCore (Tree.num m))⟩
    | succ t => exact absurd h (by omega)

/-- Exhaustion is absorbing for the whole remaining runtime session. -/
theorem gfp_session_exhausted (sA sB : gnpSignalData) (tA tB : Nat) (h : tA < 2) (reqs : List Tree) :
    ∃ k, gfpSession gfpRoundN (.fork (gnpSignalDataCode tA sA) (gnpSignalDataCode tB sB)) reqs
      (.fork (gnpSignalDataCode tA sA) (gnpSignalDataCode tB sB)) k := by
  induction reqs with
  | nil => exact ⟨33, gfpSession.nil _⟩
  | cons req reqs ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hj⟩ := gfp_roundN_exhausted_left sA sB tA tB req h
    exact ⟨j + k + 100, gfpSession.cons hj hk⟩

/-! ## The native session semantics and the funded session theorem -/

def gfpFold : gnpSignalData × gnpSignalData → List (Bool × Bool) → gnpSignalData × gnpSignalData
  | st, [] => st
  | st, r :: rs => gfpFold (gfpAdvance st.1 r.1 r.2, gfpAdvance st.2 r.2 r.1) rs

def gfpReqs (rs : List (Bool × Bool)) : List Tree := rs.map (fun r => gfpReq r.1 r.2)

theorem gfp_session_run (rs : List (Bool × Bool)) :
    ∀ (sA sB : gnpSignalData) (m n : Nat), gnpSignalInvariant sA → gnpSignalInvariant sB →
      ∃ k, gfpSession gfpRoundN
          (.fork (gnpSignalDataCode (m + 2 * rs.length) sA) (gnpSignalDataCode (n + 2 * rs.length) sB))
          (gfpReqs rs)
          (.fork (gnpSignalDataCode m (gfpFold (sA, sB) rs).1) (gnpSignalDataCode n (gfpFold (sA, sB) rs).2)) k ∧
        gnpSignalInvariant (gfpFold (sA, sB) rs).1 ∧ gnpSignalInvariant (gfpFold (sA, sB) rs).2 := by
  induction rs with
  | nil =>
    intro sA sB m n hA hB
    refine ⟨33, ?_, hA, hB⟩
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact gfpSession.nil _
  | cons r rs ih =>
    intro sA sB m n hA hB
    obtain ⟨a, b⟩ := r
    obtain ⟨k, hk, hiA, hiB⟩ := ih (gfpAdvance sA a b) (gfpAdvance sB b a) m n
      (gfp_advance_valid sA hA a b) (gfp_advance_valid sB hB b a)
    obtain ⟨j, hj⟩ := gfp_roundN_exec sA sB (m + 2 * rs.length) (n + 2 * rs.length) a b hA hB
    have e1 : m + 2 * ((a, b) :: rs).length = m + 2 * rs.length + 2 := by
      simp only [List.length_cons]
      omega
    have e2 : n + 2 * ((a, b) :: rs).length = n + 2 * rs.length + 2 := by
      simp only [List.length_cons]
      omega
    rw [e1, e2]
    exact ⟨j + k + 100, gfpSession.cons hj hk, hiA, hiB⟩

/-! ## The complete driver from two uninstalled base peers -/

def gfpFirstResult (p : gnpSignalPeer) (own received : Bool) : gnpSignalData :=
  gnpSignalPeerResult (gfpLoadPeer p own) received

theorem gfp_round1_exec (pA pB : gnpSignalPeer) (m n : Nat) (a b : Bool)
    (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB) :
    ∃ cA cB u,
      Tree.EvalC gfpLoadBoth
        (.fork (.fork (gnpSignalPeerCode (m + 1) pA) (gnpSignalPeerCode (n + 1) pB)) (gfpReq a b))
        (.fork (gnpSignalPeerCode (m + 1) (gfpLoadPeer pA a)) (gnpSignalPeerCode (n + 1) (gfpLoadPeer pB b)))
        (cA + cB + 63) ∧
      Tree.EvalC gnpSignalReciprocal
        (.fork (gnpSignalPeerCode (m + 1) (gfpLoadPeer pA a)) (gnpSignalPeerCode (n + 1) (gfpLoadPeer pB b)))
        (.fork (gnpSignalDataCode m (gfpFirstResult pA a b)) (gnpSignalDataCode n (gfpFirstResult pB b a))) u ∧
      Tree.EvalC gfpRound1
        (.fork (.fork (gnpSignalPeerCode (m + 1) pA) (gnpSignalPeerCode (n + 1) pB)) (gfpReq a b))
        (.fork (gnpSignalDataCode m (gfpFirstResult pA a b)) (gnpSignalDataCode n (gfpFirstResult pB b a)))
        (cA + cB + u + 65) ∧
      gnpSignalInvariant (gfpFirstResult pA a b) ∧ gnpSignalInvariant (gfpFirstResult pB b a) := by
  obtain ⟨cA, cB, _, _, hL⟩ := gfp_load_both_exec pA pB (m + 1) (n + 1) a b
  obtain ⟨u, v, _, _, hrec, hiA, hiB⟩ := gnpSignal_reciprocal_exec (gfpLoadPeer pA a) (gfpLoadPeer pB b)
    m n (gfp_load_valid pA hA a) (gfp_load_valid pB hB b)
  exact ⟨cA, cB, u + v + 2, hL, hrec, (r15NetCompose_cost hL hrec).cast (by omega), hiA, hiB⟩

/-- Input `fork states (fork firstRequest rest)`. -/
def gfpFirst : Tree :=
  gnpPairPrograms (gfbComp gfpRound1 (gnpPairPrograms Tree.fstT (gfbComp Tree.fstT Tree.sndT)))
    (gfbComp Tree.sndT Tree.sndT)

def gfpDriver : Tree := gfbComp (gfpLoop gfpRoundN) gfpFirst

def gfpSessionFinal (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) :
    gnpSignalData × gnpSignalData :=
  gfpFold (gfpFirstResult pA a1 b1, gfpFirstResult pB b1 a1) rs

theorem gfp_driver_exec (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) :
    ∃ r1 k,
      Tree.EvalC gfpRound1
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB)) (gfpReq a1 b1))
        (.fork (gnpSignalDataCode (m + 2 * rs.length) (gfpFirstResult pA a1 b1))
          (gnpSignalDataCode (n + 2 * rs.length) (gfpFirstResult pB b1 a1))) r1 ∧
      gfpSession gfpRoundN
        (.fork (gnpSignalDataCode (m + 2 * rs.length) (gfpFirstResult pA a1 b1))
          (gnpSignalDataCode (n + 2 * rs.length) (gfpFirstResult pB b1 a1)))
        (gfpReqs rs)
        (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) k ∧
      Tree.EvalC gfpDriver
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
        (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2))
        (r1 + k + 45) ∧
      gnpSignalInvariant (gfpSessionFinal pA pB a1 b1 rs).1 ∧
      gnpSignalInvariant (gfpSessionFinal pA pB a1 b1 rs).2 := by
  obtain ⟨cA, cB, u, _, _, h1, hiA, hiB⟩ :=
    gfp_round1_exec pA pB (m + 2 * rs.length) (n + 2 * rs.length) a1 b1 hA hB
  obtain ⟨k, hk, hfA, hfB⟩ := gfp_session_run rs (gfpFirstResult pA a1 b1) (gfpFirstResult pB b1 a1)
    m n hiA hiB
  have hl := gfp_loop_exec hk
  have hS0 := Tree.gcFst
    (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
    (.fork (gfpReq a1 b1) (Tree.encEnv (gfpReqs rs)))
  have hR1 := r15NetCompose_cost
    (Tree.gcSnd
      (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
      (.fork (gfpReq a1 b1) (Tree.encEnv (gfpReqs rs))))
    (Tree.gcFst (gfpReq a1 b1) (Tree.encEnv (gfpReqs rs)))
  have hT := r15NetCompose_cost
    (Tree.gcSnd
      (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
      (.fork (gfpReq a1 b1) (Tree.encEnv (gfpReqs rs))))
    (Tree.gcSnd (gfpReq a1 b1) (Tree.encEnv (gfpReqs rs)))
  have hfirst := gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hS0 hR1) h1) hT
  refine ⟨cA + cB + u + 65, k, h1, hk, ?_, hfA, hfB⟩
  exact (r15NetCompose_cost hfirst hl).cast (by omega)

/-! ## Accounting and terminal observations -/

theorem gfp_fold_history (rs : List (Bool × Bool)) : ∀ (sA sB : gnpSignalData),
    (gfpFold (sA, sB) rs).1.history.length = sA.history.length + 3 * rs.length ∧
    (gfpFold (sA, sB) rs).2.history.length = sB.history.length + 3 * rs.length := by
  induction rs with
  | nil => intro sA sB; exact ⟨by simp [gfpFold], by simp [gfpFold]⟩
  | cons r rs ih =>
    intro sA sB
    obtain ⟨h1, h2⟩ := ih (gfpAdvance sA r.1 r.2) (gfpAdvance sB r.2 r.1)
    have e1 := (gfp_advance_accounting sA r.1 r.2).2.2
    have e2 := (gfp_advance_accounting sB r.2 r.1).2.2
    have g1 : (gfpFold (sA, sB) (r :: rs)).1.history.length =
        (gfpFold (gfpAdvance sA r.1 r.2, gfpAdvance sB r.2 r.1) rs).1.history.length := rfl
    have g2 : (gfpFold (sA, sB) (r :: rs)).2.history.length =
        (gfpFold (gfpAdvance sA r.1 r.2, gfpAdvance sB r.2 r.1) rs).2.history.length := rfl
    simp only [List.length_cons]
    constructor <;> omega

/-- Each peer's final state depends only on its OWN start state, own requests
and received requests: the other peer's private state never enters. -/
def gfpLocalFold : gnpSignalData → List (Bool × Bool) → gnpSignalData
  | s, [] => s
  | s, r :: rs => gfpLocalFold (gfpAdvance s r.1 r.2) rs

theorem gfp_fold_local (rs : List (Bool × Bool)) : ∀ (sA sB : gnpSignalData),
    (gfpFold (sA, sB) rs).1 = gfpLocalFold sA rs ∧
    (gfpFold (sA, sB) rs).2 = gfpLocalFold sB (rs.map (fun r => (r.2, r.1))) := by
  induction rs with
  | nil => intro sA sB; exact ⟨rfl, rfl⟩
  | cons r rs ih => intro sA sB; exact ih (gfpAdvance sA r.1 r.2) (gfpAdvance sB r.2 r.1)

theorem gfp_local_fold_choice (rs : List (Bool × Bool)) (r : Bool × Bool) :
    ∀ s : gnpSignalData, (gfpLocalFold s (rs ++ [r])).choice = r.2 ∧ (gfpLocalFold s (rs ++ [r])).bit = r.2 := by
  induction rs with
  | nil => intro s; exact ⟨rfl, rfl⟩
  | cons q rs ih => intro s; exact ih (gfpAdvance s q.1 q.2)

def gfpSessionObserved : Tree := gfbComp gnpSignalInspectBoth gfpDriver

/-- One fixed program, every finite funded session: both final returned
checkers/capabilities are executed, and each serves the partner's LAST request. -/
theorem gfp_session_terminal (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) :
    ∃ k w,
      Tree.EvalC gfpDriver
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
        (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) k ∧
      Tree.EvalC gfpSessionObserved
        (.fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA)
          (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
          (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)))
        (.fork
          (.fork (gnpAnswer (gfpSessionFinal pA pB a1 b1 rs).1.bit)
            (gnpSignalPrivatePair (gfpSessionFinal pA pB a1 b1 rs).1.choice))
          (.fork (gnpAnswer (gfpSessionFinal pA pB a1 b1 rs).2.bit)
            (gnpSignalPrivatePair (gfpSessionFinal pA pB a1 b1 rs).2.choice))) (k + w + 2) ∧
      (∃ j, Tree.EvalC (gnpSignalRequest (gfpSessionFinal pA pB a1 b1 rs).1.choice)
        (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1) Tree.tt j) ∧
      (∃ j, Tree.EvalC (gnpSignalRequest (gfpSessionFinal pA pB a1 b1 rs).2.choice)
        (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) Tree.tt j) := by
  obtain ⟨r1, k, _, _, hd, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨w, hw⟩ := gnpSignal_inspect_both _ _ m n hfA hfB
  exact ⟨r1 + k + 45, w, hd, r15NetCompose_cost hd hw,
    (gnpSignal_request_iff _ m _).2 rfl, (gnpSignal_request_iff _ n _).2 rfl⟩

/-- Explicit two-round benchmark with DIFFERENT independent requests in the
two rounds: A's capability changes true → false and B's false → true. -/
theorem gfp_two_round_example (pA pB : gnpSignalPeer) :
    (gfpFirstResult pA false true).choice = true ∧
    (gfpFirstResult pB true false).choice = false ∧
    (gfpSessionFinal pA pB false true [(true, false)]).1.choice = false ∧
    (gfpSessionFinal pA pB false true [(true, false)]).2.choice = true ∧
    (gfpSessionFinal pA pB false true [(true, false)]).1.history.length = pA.history.length + 6 ∧
    (gfpSessionFinal pA pB false true [(true, false)]).2.history.length = pB.history.length + 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gfp_two_round_seed_run (a1 b1 a2 b2 : Bool) (m n : Nat) :
    ∃ k, Tree.EvalC gfpDriver
      (.fork (.fork (gnpSignalPeerCode (m + 2 * 1 + 1) (gnpSignalPeerSeed false))
        (gnpSignalPeerCode (n + 2 * 1 + 1) (gnpSignalPeerSeed false)))
        (Tree.encEnv [gfpReq a1 b1, gfpReq a2 b2]))
      (.fork (gnpSignalDataCode m (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed false)
          a1 b1 [(a2, b2)]).1)
        (gnpSignalDataCode n (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed false)
          a1 b1 [(a2, b2)]).2)) k ∧
      (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed false) a1 b1 [(a2, b2)]).1.choice = b2 ∧
      (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed false) a1 b1 [(a2, b2)]).2.choice = a2 := by
  obtain ⟨r1, k, _, _, hd, _, _⟩ := gfp_driver_exec (gnpSignalPeerSeed false) (gnpSignalPeerSeed false)
    (gnpSignal_peer_seed_valid false) (gnpSignal_peer_seed_valid false) a1 b1 [(a2, b2)] m n
  exact ⟨r1 + k + 45, hd, rfl, rfl⟩

/-! ## Failure-aware retaining wrapper for the accepted Signal ingress -/

def gfpRetainY : Tree :=
  gfbComp (.stem (.stem (.fork .leaf (.stem .leaf)))) (gfbComp (.stem (.stem (.fork .leaf .leaf))) .leaf)

theorem gfp_retain_y_exec (u v : Tree) :
    ∃ n, Tree.EvalC gfpRetainY u (gfbComp (.stem .leaf) (gfbComp .leaf (.stem u))) n ∧
      Tree.EvalC (gfbComp (.stem .leaf) (gfbComp .leaf (.stem u))) v
        (.fork .leaf (.stem (.fork u v))) 7 :=
  ⟨7, r15NetCompose_cost
      (r15NetCompose_cost (Tree.EvalC.leaf u) (Tree.EvalC.stem (.stem (.fork .leaf .leaf)) (.stem u)))
      (Tree.EvalC.stem (.stem (.fork .leaf (.stem .leaf))) (.fork (.stem (.fork .leaf .leaf)) (.stem u))),
    r15NetCompose_cost (r15NetCompose_cost (Tree.EvalC.stem u v) (Tree.EvalC.leaf (.fork u v)))
      (Tree.EvalC.stem .leaf (.stem (.fork u v)))⟩

/-- Leaf refuses, a stem output also refuses, a fork output succeeds. -/
def gfpRetainDispatch : Tree := .fork (.fork gfpRefuseFn (.fork .leaf gfpRefuseFn)) gfpRetainY

/-- Input `fork state message`; the component's refusal retains `state`. -/
def gfpRetain (W : Tree) : Tree := .fork (.stem (gfbComp gfpRetainDispatch W)) Tree.fstT

theorem gfp_retain_success {W state message u v : Tree} {k : Nat}
    (h : Tree.EvalC W (.fork state message) (.fork u v) k) :
    ∃ n, Tree.EvalC (gfpRetain W) (.fork state message) (.stem (.fork u v)) n := by
  obtain ⟨y, hy, hh⟩ := gfp_retain_y_exec u v
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost h (Tree.EvalC.tfork hy hh))
    (Tree.gcFst state message) (Tree.EvalC.k (.stem (.fork u v)) state)⟩

theorem gfp_retain_refusal {W state message : Tree} {k : Nat}
    (h : Tree.EvalC W (.fork state message) .leaf k) :
    Tree.EvalC (gfpRetain W) (.fork state message) (.fork state .leaf) (k + 11) :=
  (Tree.EvalC.s (r15NetCompose_cost h
      (Tree.EvalC.tleaf gfpRefuseFn (.fork .leaf gfpRefuseFn) gfpRetainY))
    (Tree.gcFst state message) (gfp_refuse_exec state)).cast (by omega)

def gfpSignalAdmit : Tree := gfpRetain gnpSignalIngress

theorem gfp_signal_admit_success (p : gnpSignalPeer) (n : Nat) (received : Bool) :
    Tree.Eval gfpSignalAdmit (.fork (gnpSignalPeerCode (n + 1) p) (gnpSourcePair received))
      (.stem (gnpSignalDataCode n (gnpSignalPeerResult p received))) := by
  obtain ⟨_, x, _, hx⟩ := gnpSignal_peer_receive p n received
  obtain ⟨k, hk⟩ := gfp_retain_success hx
  exact hk.eval

/-- Any message outside the two whitelisted request certificates is refused
with the receiver's state retained (contrast the bare ingress, which
returns `leaf` and discards the state). -/
theorem gfp_signal_admit_unlisted (receiver message : Tree)
    (hm : r15NetLookup gnpSignalIngressRows message = .leaf) :
    Tree.Eval gfpSignalAdmit (.fork receiver message) (.fork receiver .leaf) :=
  (gfp_retain_refusal (gnpSignal_ingress_missing receiver message hm)).eval

theorem gfp_signal_admit_no_allowance (p : gnpSignalPeer) (world : Bool) :
    Tree.Eval gfpSignalAdmit (.fork (gnpSignalPeerCode 0 p) (gnpSourcePair world))
      (.fork (gnpSignalPeerCode 0 p) .leaf) := by
  obtain ⟨c, hc⟩ := gnpRepeat_ingest_exec (gnpSignalPeerOld p) 0 world
  obtain ⟨k, hk⟩ := gnpSignal_select_no_allowance world (gnpRepeatReceivedD false world)
    ((false, p.request, p.certificate) :: p.history) (gnpRepeat_received_checked false world)
  obtain ⟨r, hr⟩ := gnpSignal_ingress_exec world (r15NetCompose_cost hc hk)
  exact (gfp_retain_refusal hr).eval

end Gat
end TreeCalculus
