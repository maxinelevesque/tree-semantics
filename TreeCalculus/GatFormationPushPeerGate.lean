/-
# N5 lane 2: an executed peer-validity gate before NumGate

Addresses NumGate review R1 finding NG1: on numeral fields, peer validity was
assumed on the pass path and checked by no program. This module adds a
DISTINCT program `gfpvGate`. NumGate, Gate and the frozen composite are
unchanged and run unmodified inside it.

## The original predicate (not weakened)

`gnpSignalPeerValid p` unfolds to `gnpRepeatInvariant (gnpSignalPeerOld p)`,
which has two parts:
- `check (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate = true`;
- `∀ e ∈ p.history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true`.

Both are decidable `check` calls. `gfpv_valid_iff` shows that the Boolean
`gfpvValidB p` is EXACTLY this predicate: `gfpvValidB p = true ↔
gnpSignalPeerValid p`.

## Serialized layout and what is executed

A peer record `gnpSignalPeerCode t p` is

  `fork (fork (gnpRepeatMeta false) (num t))
        (fork (fork (gtJ (gnpReceivedJ request)) (gtDeriv certificate))
              (encEnv [fork (gtBool phase) (fork (gtJ J) (gtDeriv d)), …]))`.

The program reads these SAME serialized slots and runs the accepted native
checker `gxCheckT` on each of them:
- the current pair, prefixed with the constant `gtPres (gnpRepeatPres false)`;
- every history entry, with `gtPres (gnpRepeatPres phase)` selected by an
  executed dispatch on the entry's own phase tag. The compiled fixed loop
  `gfpLoop` walks the history list.
The answers are combined by an executed Boolean AND, for both peers. Then:
- `tt` runs the UNCHANGED `gfpnNumGate` on the same whole input;
- `leaf` selects the program `leaf`, and the output is `stem (fork X N)`, the
  input verbatim.

Each `gxCheckT` run has the accepted bound
`m ≤ 437·(gcChkB P J d + 100) + 18` (`gcCheckT_upper`), and it is part of the
derivation. The current-certificate subrun is exported with its bound
(`gfpv_cur`). The whole check count is existential.

## Evidence

- `gfpv_check_exec`: on every encoded input, the executed check returns
  `gtBool (gfpvValidB pA && gfpvValidB pB)`.
- `gfpv_admits_iff`: the check returns `tt` iff BOTH peers satisfy the
  original `gnpSignalPeerValid`.
- `gfpv_gate_success` and `gfpv_gate_repair_refused`: the downstream
  contracts with validity DERIVED from an actual check run returning `tt`, not
  assumed. On success the output equals the frozen `gfpFormRepair` output.
- `gfpv_gate_refuses_invalid`: if either peer is invalid, the input is
  returned verbatim.
- Controls:
  - `gfpv_seed_success`: an inhabited canonical success from two seed peers;
  - `gfpv_bad_invalid`, `gfpv_bad_numeral_check_passes` and
    `gfpv_bad_refused`: a peer whose certificate is `.teleNil` is invalid,
    its numeral fields PASS the NumGate numeral check, and the new gate
    refuses it. Numeral validity alone does not give peer validity.

## Domain and remaining assumption (not claimed)

- Theorems are stated for inputs whose peer records are ENCODINGS
  `gnpSignalPeerCode t p` of SOME peer data `p`, valid or not. Membership in
  that encoding image is not executed: there is no decoder, and the checker's
  accept-soundness is available only for `gtEnc P J d` inputs. Raw records
  outside the image are uncharacterized. This is a structural assumption on
  the record encoding, not a validity assumption.
- Validity concerns the stored evidence only. Nothing here establishes
  provenance, authentication, replay protection, soundness of an arbitrary
  current checker, or anything about non-canonical networks.
- The canonical triangle, the precomputed table and G2 (selection trusts the
  current checker) are all unchanged.
- Theorems state outputs and counts, not whole-run event traces.

Imports only the compiled NumGate. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushNumGate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## The original predicate as a Boolean -/

def gfpvEvOk (e : gnpRepeatEvidence) : Bool := check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2

def gfpvValidB (p : gnpSignalPeer) : Bool :=
  check (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate && p.history.all gfpvEvOk

theorem gfpv_valid_iff (p : gnpSignalPeer) : gfpvValidB p = true ↔ gnpSignalPeerValid p := by
  show _ ↔ (check (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate = true ∧
    ∀ e ∈ p.history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true)
  simp [gfpvValidB, gfpvEvOk, List.all_eq_true]

/-! ## Executed pieces -/

/-- Boolean AND on `fork (gtBool a) (gtBool b)`. -/
def gfpvAnd : Tree := .fork (.fork .leaf .leaf) (.fork (.fork gfpgKL (.fork (.fork Tree.idT .leaf) .leaf)) .leaf)

theorem gfpv_and (a b : Bool) : ∃ c, Tree.EvalC gfpvAnd (.fork (gtBool a) (gtBool b)) (gtBool (a && b)) c := by
  cases a
  · exact ⟨_, Tree.EvalC.tfork (Tree.EvalC.tleaf gfpgKL (.fork (.fork Tree.idT .leaf) .leaf) .leaf)
      (gfpg_kl (gtBool b))⟩
  · exact ⟨_, Tree.EvalC.tfork (Tree.EvalC.tstem (Tree.EvalC.tleaf Tree.idT .leaf .leaf))
      (gtiI_run (gtBool b))⟩

def gfpvP0 : Tree := gtPres (gnpRepeatPres false)

def gfpvP1 : Tree := gtPres (gnpRepeatPres true)

/-- The explicit serialized form of a peer record. -/
theorem gfpv_code (t : Nat) (p : gnpSignalPeer) :
    gnpSignalPeerCode t p =
      .fork (.fork (gnpRepeatMeta false) (Tree.num t))
        (.fork (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history)) :=
  rfl

/-- Current pair: prefix the constant presentation and run the native checker. -/
def gfpvCur : Tree := gfbComp gxCheckT (gnpPairPrograms (.fork .leaf gfpvP0) (gfbComp Tree.fstT Tree.sndT))

theorem gfpv_cur (t : Nat) (p : gnpSignalPeer) :
    ∃ m, m ≤ 437 * (gcChkB (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate + 100) + 18 ∧
      Tree.EvalC gfpvCur (gnpSignalPeerCode t p)
        (gtBool (check (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate)) (m + 19) := by
  obtain ⟨m, hm, hb⟩ := gcCheckT_upper (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate
  rw [gfpv_code]
  have hx := gnpPairPrograms_exec
    (Tree.EvalC.k gfpvP0 (.fork (.fork (gnpRepeatMeta false) (Tree.num t))
      (.fork (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history))))
    (r15NetCompose_cost
      (Tree.gcSnd (.fork (gnpRepeatMeta false) (Tree.num t))
        (.fork (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history)))
      (Tree.gcFst (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history)))
  exact ⟨m, hb, (r15NetCompose_cost hx hm).cast (by omega)⟩

/-- Executed presentation selection on an entry's phase tag. -/
def gfpvPresOf : Tree := .fork (.fork gfpvP0 (.fork .leaf gfpvP1)) .leaf

theorem gfpv_pres_of (ph : Bool) : ∃ c, Tree.EvalC gfpvPresOf (gtBool ph) (gtPres (gnpRepeatPres ph)) c := by
  cases ph
  · exact ⟨1, Tree.EvalC.tleaf gfpvP0 (.fork .leaf gfpvP1) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k gfpvP1 .leaf)⟩

/-- One history entry `fork (gtBool phase) (fork (gtJ J) (gtDeriv d))`. -/
def gfpvEv : Tree := gfbComp gxCheckT (gnpPairPrograms (gfbComp gfpvPresOf Tree.fstT) Tree.sndT)

theorem gfpv_ev (e : gnpRepeatEvidence) :
    ∃ c, Tree.EvalC gfpvEv (gnpRepeatEvidenceCode e) (gtBool (gfpvEvOk e)) c := by
  obtain ⟨ph, b, d⟩ := e
  obtain ⟨cp, hp⟩ := gfpv_pres_of ph
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gnpRepeatPres ph) (gnpReceivedJ b) d
  have hx := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gtBool ph) (r15NetProofPair (gnpReceivedJ b) d)) hp)
    (Tree.gcSnd (gtBool ph) (r15NetProofPair (gnpReceivedJ b) d))
  exact ⟨_, r15NetCompose_cost hx hm⟩

/-- Loop step on `fork acc entry`: `acc && check(entry)`. -/
def gfpvHStep : Tree := gfbComp gfpvAnd (gnpPairPrograms Tree.fstT (gfbComp gfpvEv Tree.sndT))

theorem gfpv_hstep (acc : Bool) (e : gnpRepeatEvidence) :
    ∃ c, Tree.EvalC gfpvHStep (.fork (gtBool acc) (gnpRepeatEvidenceCode e)) (gtBool (acc && gfpvEvOk e)) c := by
  obtain ⟨c1, h1⟩ := gfpv_ev e
  obtain ⟨c2, h2⟩ := gfpv_and acc (gfpvEvOk e)
  exact ⟨_, r15NetCompose_cost
    (gnpPairPrograms_exec (Tree.gcFst (gtBool acc) (gnpRepeatEvidenceCode e))
      (r15NetCompose_cost (Tree.gcSnd (gtBool acc) (gnpRepeatEvidenceCode e)) h1)) h2⟩

theorem gfpv_hist_session (hs : List gnpRepeatEvidence) :
    ∀ acc : Bool, ∃ k, gfpSession gfpvHStep (gtBool acc) (hs.map gnpRepeatEvidenceCode)
      (gtBool (acc && hs.all gfpvEvOk)) k := by
  induction hs with
  | nil =>
    intro acc
    simp only [List.all_nil, Bool.and_true, List.map_nil]
    exact ⟨_, gfpSession.nil _⟩
  | cons e hs ih =>
    intro acc
    obtain ⟨c, hc⟩ := gfpv_hstep acc e
    obtain ⟨k, hk⟩ := ih (acc && gfpvEvOk e)
    have e1 : (acc && (e :: hs).all gfpvEvOk) = ((acc && gfpvEvOk e) && hs.all gfpvEvOk) := by
      simp only [List.all_cons, Bool.and_assoc]
    rw [e1]
    exact ⟨_, gfpSession.cons hc hk⟩

/-- The whole history: the compiled loop from `tt`. -/
def gfpvHist : Tree :=
  gfbComp (gfpLoop gfpvHStep) (gnpPairPrograms (.fork .leaf Tree.tt) (gfbComp Tree.sndT Tree.sndT))

theorem gfpv_hist (t : Nat) (p : gnpSignalPeer) :
    ∃ c, Tree.EvalC gfpvHist (gnpSignalPeerCode t p) (gtBool (p.history.all gfpvEvOk)) c := by
  obtain ⟨k, hk⟩ := gfpv_hist_session p.history true
  have hl := gfp_loop_exec hk
  rw [gfpv_code]
  have hx := gnpPairPrograms_exec
    (Tree.EvalC.k Tree.tt (.fork (.fork (gnpRepeatMeta false) (Tree.num t))
      (.fork (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history))))
    (r15NetCompose_cost
      (Tree.gcSnd (.fork (gnpRepeatMeta false) (Tree.num t))
        (.fork (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history)))
      (Tree.gcSnd (r15NetProofPair (gnpReceivedJ p.request) p.certificate) (gnpRepeatHistoryCode p.history)))
  exact ⟨_, r15NetCompose_cost hx hl⟩

def gfpvPeer : Tree := gfbComp gfpvAnd (gnpPairPrograms gfpvCur gfpvHist)

theorem gfpv_peer (t : Nat) (p : gnpSignalPeer) :
    ∃ c, Tree.EvalC gfpvPeer (gnpSignalPeerCode t p) (gtBool (gfpvValidB p)) c := by
  obtain ⟨m, _, hc⟩ := gfpv_cur t p
  obtain ⟨k, hh⟩ := gfpv_hist t p
  obtain ⟨a, ha⟩ := gfpv_and (check (gnpRepeatPres false) (gnpReceivedJ p.request) p.certificate)
    (p.history.all gfpvEvOk)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hc hh) ha⟩

def gfpvBoth : Tree := gfbComp gfpvAnd (gnpPairPrograms (gfbComp gfpvPeer Tree.fstT) (gfbComp gfpvPeer Tree.sndT))

/-- On `fork (fork (fork PA PB) L) N`. -/
def gfpvCheck : Tree := gfbComp gfpvBoth (gfbComp Tree.fstT Tree.fstT)

theorem gfpv_check_exec (pA pB : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    ∃ c, Tree.EvalC gfpvCheck
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N)
      (gtBool (gfpvValidB pA && gfpvValidB pB)) c := by
  obtain ⟨ca, ha⟩ := gfpv_peer tA pA
  obtain ⟨cb, hb⟩ := gfpv_peer tB pB
  obtain ⟨cn, hn⟩ := gfpv_and (gfpvValidB pA) (gfpvValidB pB)
  have hboth := r15NetCompose_cost
    (gnpPairPrograms_exec
      (r15NetCompose_cost (Tree.gcFst (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) ha)
      (r15NetCompose_cost (Tree.gcSnd (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) hb)) hn
  exact ⟨_, r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N)
      (Tree.gcFst (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L)) hboth⟩

/-- The executed check returns `tt` exactly when BOTH peers satisfy the
original `gnpSignalPeerValid`. -/
theorem gfpv_admits_iff (pA pB : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    (∃ c, Tree.EvalC gfpvCheck
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) Tree.tt c) ↔
      gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB := by
  obtain ⟨c0, h0⟩ := gfpv_check_exec pA pB tA tB L N
  constructor
  · rintro ⟨c, hc⟩
    have he := (Tree.EvalC.det hc h0).1
    have hb : true = (gfpvValidB pA && gfpvValidB pB) := gfp_gtBool_injective true _ he
    have hb' : (gfpvValidB pA && gfpvValidB pB) = true := hb.symm
    rw [Bool.and_eq_true] at hb'
    exact ⟨(gfpv_valid_iff pA).1 hb'.1, (gfpv_valid_iff pB).1 hb'.2⟩
  · rintro ⟨hA, hB⟩
    rw [(gfpv_valid_iff pA).2 hA, (gfpv_valid_iff pB).2 hB] at h0
    exact ⟨c0, h0⟩

/-! ## The peer-validity gate -/

/-- `tt` selects `gfpnNumGate`; `leaf` selects the program `leaf`. -/
def gfpvDisp : Tree :=
  .fork (.fork .leaf (.fork (.fork gfpnNumGate (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf))))
    (.fork .leaf (.fork .leaf .leaf))

def gfpvGate : Tree := .fork (.stem (gfbComp gfpvDisp gfpvCheck)) Tree.idT

theorem gfpv_gate_pass {Z R : Tree} {c k : Nat} (hc : Tree.EvalC gfpvCheck Z Tree.tt c)
    (hn : Tree.EvalC gfpnNumGate Z R k) : Tree.EvalC gfpvGate Z R (c + k + 9) := by
  have hd : Tree.EvalC gfpvDisp Tree.tt gfpnNumGate 2 :=
    Tree.EvalC.tstem (Tree.EvalC.tleaf gfpnNumGate (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) hn).cast (by omega)

theorem gfpv_gate_refuse {Z : Tree} {c : Nat} (hc : Tree.EvalC gfpvCheck Z .leaf c) :
    Tree.EvalC gfpvGate Z (.stem Z) (c + 9) := by
  have hd : Tree.EvalC gfpvDisp .leaf .leaf 1 :=
    Tree.EvalC.tleaf .leaf (.fork (.fork gfpnNumGate (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))
      (.fork .leaf (.fork .leaf .leaf))
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) (Tree.EvalC.leaf Z)).cast (by omega)

/-- Invalid peers (either one) are refused; the input is returned verbatim. -/
theorem gfpv_gate_refuses_invalid (pA pB : gnpSignalPeer) (tA tB : Nat) (L N : Tree)
    (h : ¬ (gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB)) :
    ∃ c, Tree.EvalC gfpvGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N)
      (.stem (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N)) c := by
  obtain ⟨c0, h0⟩ := gfpv_check_exec pA pB tA tB L N
  cases hv : (gfpvValidB pA && gfpvValidB pB) with
  | false =>
    rw [hv] at h0
    exact ⟨_, gfpv_gate_refuse h0⟩
  | true =>
    rw [Bool.and_eq_true] at hv
    exact absurd ⟨(gfpv_valid_iff pA).1 hv.1, (gfpv_valid_iff pB).1 hv.2⟩ h

/-- Valid peers pass to the unchanged NumGate on the same whole input. -/
theorem gfpv_gate_valid_pass (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (tA tB : Nat) (L N R : Tree) {k : Nat}
    (hn : Tree.EvalC gfpnNumGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) R k) :
    ∃ c, Tree.EvalC gfpvGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) R c := by
  obtain ⟨c, hc⟩ := (gfpv_admits_iff pA pB tA tB L N).2 ⟨hA, hB⟩
  exact ⟨_, gfpv_gate_pass hc hn⟩

/-! ## Downstream contracts with validity DERIVED from the executed check -/

/-- No validity hypothesis: validity comes from an actual check run returning
`tt`. On funded admitted inputs, the gate's output equals the frozen
program's output. -/
theorem gfpv_gate_success (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2))
    (hc : ∃ c, Tree.EvalC gfpvCheck (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      Tree.tt c) :
    gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
    Tree.Eval gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    Tree.Eval gfpvGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) := by
  obtain ⟨hA, hB⟩ := (gfpv_admits_iff pA pB (m + 2 * rs.length + 1) (n + 2 * rs.length + 1)
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)) (gfpNetCode f0 f1 f2 (t + 1))).1 hc
  obtain ⟨hf, hg⟩ := gfpn_numgate_success_agrees pA pB hA hB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel
  obtain ⟨k, hk⟩ := Tree.Eval.cost hg
  obtain ⟨c, hc'⟩ := hc
  exact ⟨hA, hB, hf, (gfpv_gate_pass hc' hk).eval⟩

/-- Repair refusal with validity derived from the executed check: the
original network is retained, and the peers have advanced. -/
theorem gfpv_gate_repair_refused (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool))
    (m n : Nat) (f0 f1 f2 : Bool) (t : Nat)
    (hout : gfpRepairOut (f0, f1, f2) t (gfpLastPair (a1, b1) rs).2 = .leaf)
    (hc : ∃ c, Tree.EvalC gfpvCheck (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t)) Tree.tt c) :
    gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
    ∃ k, Tree.EvalC gfpvGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 t))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 t) .leaf)) k := by
  obtain ⟨hA, hB⟩ := (gfpv_admits_iff pA pB (m + 2 * rs.length + 1) (n + 2 * rs.length + 1)
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)) (gfpNetCode f0 f1 f2 t)).1 hc
  obtain ⟨_, _, _, _, _, _, _, _, hg⟩ := gfpg_gate_repair_refused pA pB hA hB a1 b1 rs m n f0 f1 f2 t hout
  have hn := gfpn_lift (gfpg_peer_tok (m + 2 * rs.length + 1) pA) (gfpg_peer_tok (n + 2 * rs.length + 1) pB) hg
  obtain ⟨c, hc'⟩ := hc
  exact ⟨hA, hB, _, gfpv_gate_pass hc' hn⟩

/-! ## Controls -/

/-- Inhabited canonical success: seed peers, start (F,F,T), and B's request
`true` opening A–B. Validity is derived from the executed check. -/
theorem gfpv_seed_success (a1 : Bool) (m n t : Nat) :
    Tree.Eval gfpvGate
      (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (gfpNetCode false false true (t + 1)))
      (.fork (gfpFRSession (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (.fork (gfpNetCode true false true t) (gfpRealizeOut true false true))) := by
  have hc := (gfpv_admits_iff (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) (m + 2 * ([] : List (Bool × Bool)).length + 1)
    (n + 2 * ([] : List (Bool × Bool)).length + 1) (Tree.encEnv (gfpReq a1 true :: gfpReqs []))
    (gfpNetCode false false true (t + 1))).2 ⟨gnpSignal_peer_seed_valid false, gnpSignal_peer_seed_valid true⟩
  exact (gfpv_gate_success (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n false false true t
    true false true rfl hc).2.2.2

/-- An invalid peer: its current certificate is `.teleNil`. -/
def gfpvBadPeer (request : Bool) : gnpSignalPeer := ⟨request, .teleNil, []⟩

theorem gfpv_bad_check (request : Bool) :
    check (gnpRepeatPres false) (gnpReceivedJ request) .teleNil = false := by
  cases request <;> rfl

theorem gfpv_bad_invalid (request : Bool) : ¬ gnpSignalPeerValid (gfpvBadPeer request) := by
  intro h
  have h1 : check (gnpRepeatPres false) (gnpReceivedJ request) Deriv.teleNil = true := h.1
  rw [gfpv_bad_check] at h1
  cases h1

/-- Numeral fields alone do not give validity: the bad peer's allowance fields
pass the NumGate numeral check (both results `tt`). -/
theorem gfpv_bad_numeral_check_passes (request : Bool) (q : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    ∃ c, Tree.EvalC (gfbComp gfpnCheck (gfbComp gfpProbe Tree.fstT))
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer request)) (gnpSignalPeerCode tB q)) L) N)
      (.fork Tree.tt Tree.tt) c := by
  rw [gfpv_code, gfpv_code]
  have hp := r15NetCompose_cost (Tree.gcFst _ N)
    (gfp_probe_exec (gnpRepeatMeta false)
      (.fork (r15NetProofPair (gnpReceivedJ (gfpvBadPeer request).request) (gfpvBadPeer request).certificate)
        (gnpRepeatHistoryCode (gfpvBadPeer request).history))
      (gnpRepeatMeta false)
      (.fork (r15NetProofPair (gnpReceivedJ q.request) q.certificate) (gnpRepeatHistoryCode q.history))
      (Tree.num tA) (Tree.num tB) L)
  have hc := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (Tree.num tA) (Tree.num tB)) (gfpn_is_num tA))
    (r15NetCompose_cost (Tree.gcSnd (Tree.num tA) (Tree.num tB)) (gfpn_is_num tB))
  exact ⟨_, r15NetCompose_cost hp hc⟩

/-- ... and the peer-validity gate refuses that input verbatim. -/
theorem gfpv_bad_refused (request : Bool) (q : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    ∃ c, Tree.EvalC gfpvGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer request)) (gnpSignalPeerCode tB q)) L) N)
      (.stem (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer request)) (gnpSignalPeerCode tB q)) L) N)) c :=
  gfpv_gate_refuses_invalid (gfpvBadPeer request) q tA tB L N (fun h => gfpv_bad_invalid request h.1)

end Gat
end TreeCalculus
