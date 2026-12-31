/-
# N5 lane 2: ExtRound → history-selected second installation → stored-receipt use, as ONE composed tree

SecondInstall R1's next obligation. Prefix `gfph`. It imports the compiled
SecondInstall and reuses its record family, tables, admission and use
unchanged.

## 1. Acceptance fact (what A's ORIGINAL receipt must accept)

- **Cross-arity counterexample (retained).** Proof preservation across
  DIFFERENT private arities is false: `gfph_arity_counterexample` (from the
  compiled `gfpt_private_ext_check`) gives a pair accepted under
  `gfptExt true c'` and refused under `gfptExt false c'`.
- **Narrower sufficient fact (kernel table).** `gfph_seed_accept`: for every
  `(cA, c'A, r)`, A's original extension check accepts the CANONICAL source
  certificate `gnpRepeatReceivedD false r` for `gnpReceivedJ r`. This covers
  peers whose stored certificate is that canonical one (`gfphPeer r H`, any
  valid history `H`).
- **Left open.** Acceptance of an ARBITRARY peer-valid certificate (it would
  follow from a prefix-monotonicity lemma for `check`, which is not built
  here), the stronger gate-3 redundancy, and translation necessity. For
  general peers acceptance stays an explicit gate condition (`hacc`), checked
  at run time.

## 2. History-selected installer `gfphInstall` (on `fork (fork EA EB) Q`)

Gates, in order, through CertGate's `If`; a refusal returns `stem input`:
1. `gfpxAdmit EA`.
2. `gfpxAdmit EB`.
3. B's stored history has at least three entries (`gfphHas3G`; executed
   positional test).
4. A's ORIGINAL stored receipt (`gfpxAnswer`) accepts B's THIRD stored history
   pair (`gfphAccept`).
5. A's counter is at least 1.

Build: SecondInstall's tables and parts, except that the key's `c''` is read
from the THIRD HISTORY pair's judgement (`gfphSel`), not from B's current
pair. The selected translator is EXECUTED on A's actual current pair. The
output is `fork (fork (gfpiCode ka (gfpsOf ea r)) EB) Q`, where `r` is that
entry's request:
- EB is returned verbatim; B's current pair is NOT rewritten;
- Q, which carries the round evidence in the composite, is returned verbatim.

At `rs = []` the third history entry of the session's B is
`(false, pB.request, pB.certificate)` (Second's `gfps_B_fields`), and A does
not depend on `pB` (`gfph_A_indep`).

## 3. One composed tree `gfphAll` (on `fork (fork EA EB) Q`)

`round` → shape gate → `gfphInstall` on the round's ACTUAL output (with the
round evidence as its passthrough) → shape gate → `gfpiUse` on the installed A
paired with the host request `Q`. The output is
`fork useOut (fork EB' EV)`: the round-debited B and the round evidence are
kept.
- `gfph_all_served`: ONE EvalC.
- `gfph_all_stages`: the three stage EvalCs, with A going
  `m+3 → m+2 → m+1 → m` and B going `n+1 → n`.
- Controls on the valid domain:
  - `gfph_all_zero`: round refusal at A = 0.
  - `gfph_all_one`: the round is served, then install refuses for shortage.
  - `gfph_all_two`: the round and install are served, then the use refuses
    at 0.
- No all-raw totality of the composite is claimed.

## 4. Reachable counterfactual at `rs = []` (`gfph_counterfactual`)

- Held fixed: `pA`, `a1`, `b1`, `c'`, the counters, the later query and
  `pB.history = H`.
- Varied: ONLY `pB.request = r`, with its canonical valid certificate.
- A before installation (indeed after the round) is literally identical.
- Both entire composed programs run. The persistent key and metadata differ,
  and the later answer on `gfpsQ6` is `tt` for `r = false` and `leaf` for
  `r = true`.
- The gain is one-sided on `gfpsQ6`: the pre-install answer
  `check (gfptExt …) gfpsJ6 gfpsD6` is `false`.
- `gfph_counterfactual_unary` uses a separate request `gfphQ6u` (`op 6 [zero]`)
  on which the `r = true` branch gains instead. No single Boolean request can
  make BOTH branches differ from the same pre-install answer.

## Not claimed

- No B-emitted message: the selection is a stored B field. The peers and
  certificates are host inputs, with no authentication.
- No reciprocity: ExtRound's constant messages do not carry this field.
- No RP2-strong; no retained old capability tree; no reinstallation or
  recurrence.
- The later answer does not depend on the installed certificate. The tables
  are prebuilt, counters and copies are forgeable, replay is served, and B is
  uncharged after the round.
- Work and size are unpriced; counts are existential.
- No axiom audit. All SV, SI, SR, SC, YR, XS, TR, IK, RA, CG, NW and ER limits
  stand.

Imports only the compiled SecondInstall. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushSecondInstall

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## 1. Acceptance facts -/

/-- Proof preservation across DIFFERENT private arities fails. -/
theorem gfph_arity_counterexample (c' : Bool) :
    check (gfptExt true c') (gnpSignalPrivateJ true) (gnpSignalPrivateD true) = true ∧
    check (gfptExt false c') (gnpSignalPrivateJ true) (gnpSignalPrivateD true) = false := by
  rw [gfpt_private_ext_check, gfpt_private_ext_check]
  exact ⟨rfl, rfl⟩

/-- A's ORIGINAL extension check accepts the canonical source certificate. -/
theorem gfph_seed_accept (cA c'A r : Bool) :
    check (gfptExt cA c'A) (gnpReceivedJ r) (gnpRepeatReceivedD false r) = true := by
  cases cA <;> cases c'A <;> cases r <;> decide +kernel

/-- Peers with the canonical stored certificate and a given history. -/
def gfphPeer (r : Bool) (H : List gnpRepeatEvidence) : gnpSignalPeer := ⟨r, gnpRepeatReceivedD false r, H⟩

theorem gfph_peer_valid (r : Bool) (H : List gnpRepeatEvidence)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) :
    gnpSignalPeerValid (gfphPeer r H) :=
  ⟨gnpRepeat_received_checked false r, hH⟩

/-- At `rs = []`, A's installed extended state does not depend on `pB`. -/
abbrev gfphA (pA : gnpSignalPeer) (a1 b1 c' : Bool) : gfpxData := gfpxOf (gfpFirstResult pA a1 b1) c'

theorem gfph_A_indep (pA pB : gnpSignalPeer) (a1 b1 c' : Bool) :
    gfpxOf (gfpSessionFinal pA pB a1 b1 []).1 c' = gfphA pA a1 b1 c' := rfl

/-! ## 2. Reading B's third stored history pair -/

def gfphHistB : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT gfpsEB)
def gfphE3 : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.sndT gfphHistB))
def gfphPairH : Tree := gfbComp Tree.sndT gfphE3

def gfphLong : List gnpRepeatEvidence → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | _ :: _ :: _ :: _ => true

theorem gfph_long_sound : ∀ (hs : List gnpRepeatEvidence), gfphLong hs = true →
    ∃ e1 e2 e3 rest, hs = e1 :: e2 :: e3 :: rest
  | [], h => by simp [gfphLong] at h
  | [_], h => by simp [gfphLong] at h
  | [_, _], h => by simp [gfphLong] at h
  | e1 :: e2 :: e3 :: rest, _ => ⟨e1, e2, e3, rest, rfl⟩

/-- Executed test: at least three list cells. -/
def gfphHas3 : Tree :=
  gfprIfFork (gfbComp (gfprIfFork (gfbComp (gfprIfFork (.fork .leaf Tree.tt)) Tree.sndT)) Tree.sndT)

def gfphHas3G : Tree := gfbComp gfphHas3 gfphHistB

theorem gfph_has3_list (hs : List gnpRepeatEvidence) :
    ∃ n, Tree.EvalC gfphHas3 (gnpRepeatHistoryCode hs) (gtBool (gfphLong hs)) n := by
  match hs with
  | [] =>
    show ∃ n, Tree.EvalC gfphHas3 .leaf .leaf n
    exact ⟨_, gfpr_if_leaf _⟩
  | [e1] =>
    show ∃ n, Tree.EvalC gfphHas3 (.fork (gnpRepeatEvidenceCode e1) .leaf) .leaf n
    exact ⟨_, gfpr_if_fork (r15NetCompose_cost (Tree.gcSnd (gnpRepeatEvidenceCode e1) .leaf) (gfpr_if_leaf _))⟩
  | [e1, e2] =>
    show ∃ n, Tree.EvalC gfphHas3
      (.fork (gnpRepeatEvidenceCode e1) (.fork (gnpRepeatEvidenceCode e2) .leaf)) .leaf n
    exact ⟨_, gfpr_if_fork (r15NetCompose_cost
      (Tree.gcSnd (gnpRepeatEvidenceCode e1) (.fork (gnpRepeatEvidenceCode e2) .leaf))
      (gfpr_if_fork (r15NetCompose_cost (Tree.gcSnd (gnpRepeatEvidenceCode e2) .leaf) (gfpr_if_leaf _))))⟩
  | e1 :: e2 :: e3 :: rest =>
    show ∃ n, Tree.EvalC gfphHas3
      (.fork (gnpRepeatEvidenceCode e1) (.fork (gnpRepeatEvidenceCode e2)
        (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest)))) Tree.tt n
    exact ⟨_, gfpr_if_fork (r15NetCompose_cost
      (Tree.gcSnd (gnpRepeatEvidenceCode e1) (.fork (gnpRepeatEvidenceCode e2)
        (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest))))
      (gfpr_if_fork (r15NetCompose_cost
        (Tree.gcSnd (gnpRepeatEvidenceCode e2) (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest)))
        (gfpr_if_fork (Tree.EvalC.k Tree.tt
          (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest)))))))⟩

theorem gfph_histB (EA Q : Tree) (kb : Nat) (eb : gfpxData) :
    ∃ n, Tree.EvalC gfphHistB (.fork (.fork EA (gfpxCode kb eb)) Q) (gnpRepeatHistoryCode eb.history) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork EA (gfpxCode kb eb)) Q) (Tree.gcSnd EA (gfpxCode kb eb))
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (.fork (gfpxMeta eb.choice eb.fresh) (Tree.num kb)) (gfpyBody eb))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcSnd (r15NetProofPair (gnpReceivedJ eb.bit) eb.certificate) (gnpRepeatHistoryCode eb.history))⟩

theorem gfph_has3 (EA Q : Tree) (kb : Nat) (eb : gfpxData) :
    ∃ n, Tree.EvalC gfphHas3G (.fork (.fork EA (gfpxCode kb eb)) Q) (gtBool (gfphLong eb.history)) n := by
  obtain ⟨_, h1⟩ := gfph_histB EA Q kb eb
  obtain ⟨_, h2⟩ := gfph_has3_list eb.history
  exact ⟨_, r15NetCompose_cost h1 h2⟩

theorem gfph_hist_code (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence)
    (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    gnpRepeatHistoryCode eb.history =
      .fork (gnpRepeatEvidenceCode e1) (.fork (gnpRepeatEvidenceCode e2)
        (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest))) := by
  rw [hh]
  try rfl

/-- B's THIRD stored history pair, read positionally. -/
theorem gfph_pairH (EA Q : Tree) (kb : Nat) (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence)
    (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    ∃ n, Tree.EvalC gfphPairH (.fork (.fork EA (gfpxCode kb eb)) Q)
      (r15NetProofPair (gnpReceivedJ e3.2.1) e3.2.2) n := by
  obtain ⟨_, h3⟩ := gfph_histB EA Q kb eb
  rw [gfph_hist_code eb e1 e2 e3 rest hh] at h3
  have h4 := r15NetCompose_cost h3 (Tree.gcSnd (gnpRepeatEvidenceCode e1)
    (.fork (gnpRepeatEvidenceCode e2) (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest))))
  have h5 := r15NetCompose_cost h4 (Tree.gcSnd (gnpRepeatEvidenceCode e2)
    (.fork (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest)))
  have h6 := r15NetCompose_cost h5 (Tree.gcFst (gnpRepeatEvidenceCode e3) (gnpRepeatHistoryCode rest))
  exact ⟨_, r15NetCompose_cost h6 (Tree.gcSnd (gtBool e3.1) (r15NetProofPair (gnpReceivedJ e3.2.1) e3.2.2))⟩

/-- A's ORIGINAL stored receipt on B's third history pair. -/
def gfphAccept : Tree := gfbComp gfpxAnswer (gnpPairPrograms gfpsEA gfphPairH)

theorem gfph_accept (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    ∃ n, Tree.EvalC gfphAccept (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gtBool (check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2)) n := by
  have hEA := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
    (Tree.gcFst (gfpxCode ka ea) (gfpxCode kb eb))
  obtain ⟨_, hP⟩ := gfph_pairH (gfpxCode ka ea) Q kb eb e1 e2 e3 rest hh
  obtain ⟨_, hans⟩ := gfpx_answer ka ea (gnpReceivedJ e3.2.1) e3.2.2
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hEA hP) hans⟩

/-- `c''` read from the third history pair's judgement. -/
def gfphSel : Tree := gfbComp gfpsIsFork (gfbComp gfpsArgsOf gfphPairH)

theorem gfph_sel (EA Q : Tree) (kb : Nat) (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence)
    (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    ∃ n, Tree.EvalC gfphSel (.fork (.fork EA (gfpxCode kb eb)) Q) (gtBool e3.2.1) n := by
  obtain ⟨_, h1⟩ := gfph_pairH EA Q kb eb e1 e2 e3 rest hh
  obtain ⟨_, h2⟩ := gfps_args e3.2.1 e3.2.2
  obtain ⟨_, h3⟩ := gfps_isfork e3.2.1
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost h1 h2) h3⟩

/-! ## 2. The history-selected installer -/

def gfphKeyP : Tree := gnpPairPrograms gfpsTagA gfphSel
def gfphSelMeta : Tree := gfbComp (r15NetTableCode gfpiMetaRows) gfphKeyP
def gfphTrSelP : Tree := gfbComp (r15NetTableCode gfpiTrRows) gfphKeyP
def gfphRunTr : Tree := .fork (.stem gfphTrSelP) gfpiPairA

def gfphNewInner : Tree :=
  gnpPairPrograms (gnpPairPrograms gfphSelMeta gfpiPredTok) (gnpPairPrograms gfphRunTr gfpiHistA)
def gfphNewA : Tree := gnpPairPrograms gfphNewInner gfpiOldCert
def gfphBuild : Tree := gnpPairPrograms (gnpPairPrograms gfphNewA gfpsEB) Tree.sndT

def gfphInstall : Tree :=
  gfpcIf (gfbComp gfpxAdmit gfpsEA)
    (gfpcIf (gfbComp gfpxAdmit gfpsEB)
      (gfpcIf gfphHas3G
        (gfpcIf gfphAccept (gfpcIf (gfbComp gfpkPos (gfbComp gfpxTokOf Tree.fstT)) gfphBuild))))

theorem gfph_key (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    ∃ n, Tree.EvalC gfphKeyP (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gfpiKey ea.choice ea.fresh e3.2.1) n := by
  obtain ⟨_, h1⟩ := gfps_tagA ka ea (gfpxCode kb eb) Q
  obtain ⟨_, h2⟩ := gfph_sel (gfpxCode ka ea) Q kb eb e1 e2 e3 rest hh
  exact ⟨_, gnpPairPrograms_exec h1 h2⟩

theorem gfph_build (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData) (Q : Tree)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest) :
    ∃ n, Tree.EvalC gfphBuild (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode ka (gfpsOf ea e3.2.1)) (gfpxCode kb eb)) Q) n := by
  obtain ⟨_, hk⟩ := gfph_key (ka + 1) ea kb eb Q e1 e2 e3 rest hh
  have htm := r15NetTable_evalC gfpiMetaRows (gfpiKey ea.choice ea.fresh e3.2.1)
  rw [gfpi_meta_lookup] at htm
  have hM := r15NetCompose_cost hk htm
  have htt := r15NetTable_evalC gfpiTrRows (gfpiKey ea.choice ea.fresh e3.2.1)
  rw [gfpi_tr_lookup] at htt
  have hTr := r15NetCompose_cost hk htt
  obtain ⟨_, hPA⟩ := gfpi_pairA (ka + 1) ea (gfpxCode kb eb) Q
  obtain ⟨_, hX⟩ := gfpi_translate ea.choice ea.fresh e3.2.1 ea.bit ea.certificate hea.1
  have hR := Tree.EvalC.s hTr hPA hX
  obtain ⟨_, hT⟩ := gfpi_predtok ka ea (gfpxCode kb eb) Q
  obtain ⟨_, hH⟩ := gfpi_histA (ka + 1) ea (gfpxCode kb eb) Q
  obtain ⟨_, hO⟩ := gfpi_oldcert (ka + 1) ea (gfpxCode kb eb) Q
  have hI1 := Tree.gcFst (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  have hQ := Tree.gcSnd (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec (gnpPairPrograms_exec
    (gnpPairPrograms_exec (gnpPairPrograms_exec hM hT) (gnpPairPrograms_exec hR hH)) hO) hEB) hQ⟩

/-- Gates 1–4 passed (A at any counter `k`), as one bundle. -/
theorem gfph_gates (k : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (heb : gfpxInvariant eb) (Q : Tree)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) :
    (∃ n, Tree.EvalC (gfbComp gfpxAdmit gfpsEA) (.fork (.fork (gfpxCode k ea) (gfpxCode kb eb)) Q) Tree.tt n) ∧
    (∃ n, Tree.EvalC (gfbComp gfpxAdmit gfpsEB) (.fork (.fork (gfpxCode k ea) (gfpxCode kb eb)) Q) Tree.tt n) ∧
    (∃ n, Tree.EvalC gfphHas3G (.fork (.fork (gfpxCode k ea) (gfpxCode kb eb)) Q) Tree.tt n) ∧
    (∃ n, Tree.EvalC gfphAccept (.fork (.fork (gfpxCode k ea) (gfpxCode kb eb)) Q) Tree.tt n) := by
  have hI1 := Tree.gcFst (.fork (gfpxCode k ea) (gfpxCode kb eb)) Q
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode k ea) (gfpxCode kb eb))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode k ea) (gfpxCode kb eb))
  obtain ⟨_, hA⟩ := gfpx_admit_ok k ea hea
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb heb
  obtain ⟨_, h3⟩ := gfph_has3 (gfpxCode k ea) Q kb eb
  rw [hh] at h3
  obtain ⟨_, h4⟩ := gfph_accept k ea kb eb Q e1 e2 e3 rest hh
  rw [hacc] at h4
  exact ⟨⟨_, r15NetCompose_cost hEA hA⟩, ⟨_, r15NetCompose_cost hEB hB⟩, ⟨_, h3⟩, ⟨_, h4⟩⟩

theorem gfph_install_served (ka kb : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (Q : Tree) :
    ∃ n, Tree.EvalC gfphInstall (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode ka (gfpsOf ea e3.2.1)) (gfpxCode kb eb)) Q) n := by
  obtain ⟨⟨_, g1⟩, ⟨_, g2⟩, ⟨_, g3⟩, ⟨_, g4⟩⟩ := gfph_gates (ka + 1) ea hea kb eb heb Q e1 e2 e3 rest hh hacc
  have pT := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q)
    (gfpx_tok (ka + 1) ea (gfpxCode kb eb))
  have g5 := r15NetCompose_cost pT (gfpk_pos_succ ka)
  obtain ⟨_, hb⟩ := gfph_build ka ea hea kb eb Q e1 e2 e3 rest hh
  exact ⟨_, gfpc_if_pass g1 (gfpc_if_pass g2 (gfpc_if_pass g3 (gfpc_if_pass g4 (gfpc_if_pass g5 hb))))⟩

/-- Shortage: all of gates 1–4 pass, A at 0; the input is retained. -/
theorem gfph_install_zero (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (Q : Tree) :
    ∃ n, Tree.EvalC gfphInstall (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q)
      (.stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q)) n := by
  obtain ⟨⟨_, g1⟩, ⟨_, g2⟩, ⟨_, g3⟩, ⟨_, g4⟩⟩ := gfph_gates 0 ea hea kb eb heb Q e1 e2 e3 rest hh hacc
  have pT := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q)
    (gfpx_tok 0 ea (gfpxCode kb eb))
  have g5 := r15NetCompose_cost pT gfpk_pos_zero
  exact ⟨_, gfpc_if_pass g1 (gfpc_if_pass g2 (gfpc_if_pass g3 (gfpc_if_pass g4 (gfpc_if_refuse g5))))⟩

abbrev gfphInstalled (EA EB Q O : Tree) : Prop :=
  ∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence)
    (rest : List gnpRepeatEvidence),
    EA = gfpxCode (ka + 1) ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    eb.history = e1 :: e2 :: e3 :: rest ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true ∧
    O = .fork (.fork (gfpiCode ka (gfpsOf ea e3.2.1)) (gfpxCode kb eb)) Q

/-- The FIRST failing gate. -/
abbrev gfphRefused (EA EB : Tree) : Prop :=
  ¬ gfpxAdmitted EA ∨
  (gfpxAdmitted EA ∧ ¬ gfpxAdmitted EB) ∨
  (∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData),
    EA = gfpxCode ka ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    gfphLong eb.history = false) ∨
  (∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence)
    (rest : List gnpRepeatEvidence),
    EA = gfpxCode ka ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    eb.history = e1 :: e2 :: e3 :: rest ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = false) ∨
  (∃ (ea : gfpxData) (kb : Nat) (eb : gfpxData) (e1 e2 e3 : gnpRepeatEvidence)
    (rest : List gnpRepeatEvidence),
    EA = gfpxCode 0 ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    eb.history = e1 :: e2 :: e3 :: rest ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true)

/-- ALL-RAW classification of the history-selected installer on every
`fork (fork EA EB) Q`, with the input retained on refusal. -/
theorem gfph_install_allraw (EA EB Q : Tree) :
    ∃ O n, Tree.EvalC gfphInstall (.fork (.fork EA EB) Q) O n ∧
      (gfphInstalled EA EB Q O ∨ (O = .stem (.fork (.fork EA EB) Q) ∧ gfphRefused EA EB)) := by
  have hI1 := Tree.gcFst (.fork EA EB) Q
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst EA EB)
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd EA EB)
  obtain ⟨bA, cA, hA, iA⟩ := gfpx_admit_iff EA
  obtain ⟨bB, cB, hB, iB⟩ := gfpx_admit_iff EB
  have gA := r15NetCompose_cost hEA hA
  have gB := r15NetCompose_cost hEB hB
  cases bA with
  | false =>
    exact ⟨_, _, gfpc_if_refuse gA, Or.inr ⟨rfl, Or.inl (fun h => absurd (iA.2 h) (by decide))⟩⟩
  | true =>
    have admA : gfpxAdmitted EA := iA.1 rfl
    cases bB with
    | false =>
      exact ⟨_, _, gfpc_if_pass gA (gfpc_if_refuse gB),
        Or.inr ⟨rfl, Or.inr (Or.inl ⟨admA, fun h => absurd (iB.2 h) (by decide)⟩)⟩⟩
    | true =>
      obtain ⟨ka, ea, rfl, hea⟩ := admA
      obtain ⟨kb, eb, rfl, heb⟩ := iB.1 rfl
      obtain ⟨_, g3⟩ := gfph_has3 (gfpxCode ka ea) Q kb eb
      have hcase : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> decide
      rcases hcase (gfphLong eb.history) with hl | hl
      · obtain ⟨e1, e2, e3, rest, hh⟩ := gfph_long_sound eb.history hl
        rw [hl] at g3
        obtain ⟨_, g4⟩ := gfph_accept ka ea kb eb Q e1 e2 e3 rest hh
        rcases hcase (check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2) with hv | hv
        · rw [hv] at g4
          cases ka with
          | zero =>
            have g5 := r15NetCompose_cost (r15NetCompose_cost hI1 (gfpx_tok 0 ea (gfpxCode kb eb))) gfpk_pos_zero
            exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass g3 (gfpc_if_pass g4 (gfpc_if_refuse g5)))),
              Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨ea, kb, eb, e1, e2, e3, rest, rfl, hea, rfl, heb, hh, hv⟩)))⟩⟩
          | succ ka =>
            obtain ⟨_, hs⟩ := gfph_install_served ka kb ea eb hea heb e1 e2 e3 rest hh hv Q
            exact ⟨_, _, hs, Or.inl ⟨ka, ea, kb, eb, e1, e2, e3, rest, rfl, hea, rfl, heb, hh, hv, rfl⟩⟩
        · rw [hv] at g4
          exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass g3 (gfpc_if_refuse g4))),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨ka, ea, kb, eb, e1, e2, e3, rest, rfl, hea, rfl, heb, hh, hv⟩)))⟩⟩
      · rw [hl] at g3
        exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_refuse g3)),
          Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨ka, ea, kb, eb, rfl, hea, rfl, heb, hl⟩))⟩⟩

theorem gfph_install_det {I O O' : Tree} {n n' : Nat} (h : Tree.EvalC gfphInstall I O n)
    (h' : Tree.EvalC gfphInstall I O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

/-! ## 3. One composed tree: round → install → use -/

/-- Stage 1: the round on `fork EA EB`; `Q` kept. -/
def gfphS1 : Tree := gnpPairPrograms (gfbComp gfpyRound Tree.fstT) Tree.sndT
/-- Stage 2: install on the round's ACTUAL output; `Q` kept. -/
def gfphS2 : Tree := gnpPairPrograms (gfbComp gfphInstall Tree.fstT) Tree.sndT
/-- Stage 3: use on the installed A paired with `Q`; returned B and round evidence kept. -/
def gfphS3 : Tree :=
  gnpPairPrograms (gfbComp gfpiUse (gnpPairPrograms (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)) Tree.sndT))
    (gnpPairPrograms (gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)) (gfbComp Tree.sndT Tree.fstT))

def gfphAll : Tree :=
  gfbComp (gfpcIf gfpqShape (gfbComp (gfpcIf gfpqShape gfphS3) gfphS2)) gfphS1

theorem gfph_s1 {EA EB R Q : Tree} {k : Nat} (h : Tree.EvalC gfpyRound (.fork EA EB) R k) :
    ∃ n, Tree.EvalC gfphS1 (.fork (.fork EA EB) Q) (.fork R Q) n :=
  ⟨_, gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst (.fork EA EB) Q) h) (Tree.gcSnd (.fork EA EB) Q)⟩

theorem gfph_s2 {R O Q : Tree} {k : Nat} (h : Tree.EvalC gfphInstall R O k) :
    ∃ n, Tree.EvalC gfphS2 (.fork R Q) (.fork O Q) n :=
  ⟨_, gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst R Q) h) (Tree.gcSnd R Q)⟩

theorem gfph_s3 {D EB EV Q U : Tree} {k : Nat} (h : Tree.EvalC gfpiUse (.fork D Q) U k) :
    ∃ n, Tree.EvalC gfphS3 (.fork (.fork (.fork D EB) EV) Q) (.fork U (.fork EB EV)) n := by
  have hK := Tree.gcFst (.fork (.fork D EB) EV) Q
  have hQ := Tree.gcSnd (.fork (.fork D EB) EV) Q
  have hDB := r15NetCompose_cost hK (Tree.gcFst (.fork D EB) EV)
  have hD := r15NetCompose_cost hDB (Tree.gcFst D EB)
  have hB := r15NetCompose_cost hDB (Tree.gcSnd D EB)
  have hV := r15NetCompose_cost hK (Tree.gcSnd (.fork D EB) EV)
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost (gnpPairPrograms_exec hD hQ) h)
    (gnpPairPrograms_exec hB hV)⟩

/-- The three stage facts of one served run, with the counter chain. -/
theorem gfph_all_stages (m n : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (J : Judgement) (d : Deriv) :
    (∃ k, Tree.EvalC gfpyRound (.fork (gfpxCode (m + 1 + 1 + 1) ea) (gfpxCode (n + 1) eb))
      (.fork (.fork (gfpxCode (m + 1 + 1) ea) (gfpxCode n eb)) (gfpyEv ea eb)) k) ∧
    (∃ k, Tree.EvalC gfphInstall (.fork (.fork (gfpxCode (m + 1 + 1) ea) (gfpxCode n eb)) (gfpyEv ea eb))
      (.fork (.fork (gfpiCode (m + 1) (gfpsOf ea e3.2.1)) (gfpxCode n eb)) (gfpyEv ea eb)) k) ∧
    (∃ k, Tree.EvalC gfpiUse (.fork (gfpiCode (m + 1) (gfpsOf ea e3.2.1)) (r15NetProofPair J d))
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh e3.2.1) J d)) (gfpiCode m (gfpsOf ea e3.2.1))) k) :=
  ⟨gfpy_round_served (m + 1 + 1) n ea eb hea heb,
   gfph_install_served (m + 1) n ea eb hea heb e1 e2 e3 rest hh hacc (gfpyEv ea eb),
   gfpi_use_served m (gfpsOf ea e3.2.1) (gfps_of_invariant ea hea e3.2.1) J d⟩

/-- ONE EvalC of the composed tree on the actual extended records. -/
theorem gfph_all_served (m n : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (J : Judgement) (d : Deriv) :
    ∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) ea) (gfpxCode (n + 1) eb)) (r15NetProofPair J d))
      (.fork (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh e3.2.1) J d)) (gfpiCode m (gfpsOf ea e3.2.1)))
        (.fork (gfpxCode n eb) (gfpyEv ea eb))) N := by
  obtain ⟨⟨_, hr⟩, ⟨_, hi⟩, ⟨_, hu⟩⟩ := gfph_all_stages m n ea eb hea heb e1 e2 e3 rest hh hacc J d
  obtain ⟨_, s1⟩ := gfph_s1 (Q := r15NetProofPair J d) hr
  obtain ⟨_, s2⟩ := gfph_s2 (Q := r15NetProofPair J d) hi
  obtain ⟨_, s3⟩ := gfph_s3 (EB := gfpxCode n eb) (EV := gfpyEv ea eb) hu
  have g2 := gfpc_if_pass (G := gfphS3)
    (gfpq_shape_fork (.fork (gfpiCode (m + 1) (gfpsOf ea e3.2.1)) (gfpxCode n eb)) (gfpyEv ea eb)
      (r15NetProofPair J d)) s3
  have g1 := gfpc_if_pass (G := gfbComp (gfpcIf gfpqShape gfphS3) gfphS2)
    (gfpq_shape_fork (.fork (gfpxCode (m + 1 + 1) ea) (gfpxCode n eb)) (gfpyEv ea eb) (r15NetProofPair J d))
    (r15NetCompose_cost s2 g2)
  exact ⟨_, r15NetCompose_cost s1 g1⟩

/-- Control, A = 0: the round refuses; nothing later runs. -/
theorem gfph_all_zero (n : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb) (Q : Tree) :
    ∃ N, Tree.EvalC gfphAll (.fork (.fork (gfpxCode 0 ea) (gfpxCode (n + 1) eb)) Q)
      (.stem (.fork (.stem (.fork (gfpxCode 0 ea) (gfpxCode (n + 1) eb))) Q)) N := by
  obtain ⟨_, hr⟩ := gfpy_round_zeroA ea hea (n + 1) eb heb
  obtain ⟨_, s1⟩ := gfph_s1 (Q := Q) hr
  have g1 := gfpc_if_refuse (G := gfbComp (gfpcIf gfpqShape gfphS3) gfphS2)
    (gfpq_shape_stem (.fork (gfpxCode 0 ea) (gfpxCode (n + 1) eb)) Q)
  exact ⟨_, r15NetCompose_cost s1 g1⟩

/-- Control, A = 1: the round is served (A → 0, B debited); install refuses
for shortage; the round's returned states and evidence are retained. -/
theorem gfph_all_one (n : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (Q : Tree) :
    ∃ N, Tree.EvalC gfphAll (.fork (.fork (gfpxCode 1 ea) (gfpxCode (n + 1) eb)) Q)
      (.stem (.fork (.stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode n eb)) (gfpyEv ea eb))) Q)) N := by
  obtain ⟨_, hr⟩ := gfpy_round_served 0 n ea eb hea heb
  obtain ⟨_, s1⟩ := gfph_s1 (Q := Q) hr
  obtain ⟨_, hi⟩ := gfph_install_zero ea hea n eb heb e1 e2 e3 rest hh hacc (gfpyEv ea eb)
  obtain ⟨_, s2⟩ := gfph_s2 (Q := Q) hi
  have g2 := gfpc_if_refuse (G := gfphS3)
    (gfpq_shape_stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode n eb)) (gfpyEv ea eb)) Q)
  have g1 := gfpc_if_pass (G := gfbComp (gfpcIf gfpqShape gfphS3) gfphS2)
    (gfpq_shape_fork (.fork (gfpxCode 0 ea) (gfpxCode n eb)) (gfpyEv ea eb) Q) (r15NetCompose_cost s2 g2)
  exact ⟨_, r15NetCompose_cost s1 g1⟩

theorem gfph_use_zero (e : gfpsData) (he : gfpsInvariant e) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode 0 e) (r15NetProofPair J d))
      (.stem (.fork (gfpiCode 0 e) (r15NetProofPair J d))) n := by
  obtain ⟨_, hA⟩ := gfpi_admit_ok 0 e he
  have g := r15NetCompose_cost (Tree.gcFst (gfpiCode 0 e) (r15NetProofPair J d)) hA
  obtain ⟨_, hT⟩ := gfpi_tok 0 e (r15NetProofPair J d)
  exact ⟨_, gfpc_if_pass g (gfpc_if_refuse (r15NetCompose_cost hT gfpk_pos_zero))⟩

/-- Control, A = 2: the round and the install are served (A → 1 → 0); the use
refuses at 0 (a paid dead end); B and the evidence are kept. -/
theorem gfph_all_two (n : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hacc : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true) (J : Judgement) (d : Deriv) :
    ∃ N, Tree.EvalC gfphAll (.fork (.fork (gfpxCode 2 ea) (gfpxCode (n + 1) eb)) (r15NetProofPair J d))
      (.fork (.stem (.fork (gfpiCode 0 (gfpsOf ea e3.2.1)) (r15NetProofPair J d)))
        (.fork (gfpxCode n eb) (gfpyEv ea eb))) N := by
  obtain ⟨_, hr⟩ := gfpy_round_served 1 n ea eb hea heb
  obtain ⟨_, s1⟩ := gfph_s1 (Q := r15NetProofPair J d) hr
  obtain ⟨_, hi⟩ := gfph_install_served 0 n ea eb hea heb e1 e2 e3 rest hh hacc (gfpyEv ea eb)
  obtain ⟨_, s2⟩ := gfph_s2 (Q := r15NetProofPair J d) hi
  obtain ⟨_, hu⟩ := gfph_use_zero (gfpsOf ea e3.2.1) (gfps_of_invariant ea hea e3.2.1) J d
  obtain ⟨_, s3⟩ := gfph_s3 (EB := gfpxCode n eb) (EV := gfpyEv ea eb) hu
  have g2 := gfpc_if_pass (G := gfphS3)
    (gfpq_shape_fork (.fork (gfpiCode 0 (gfpsOf ea e3.2.1)) (gfpxCode n eb)) (gfpyEv ea eb)
      (r15NetProofPair J d)) s3
  have g1 := gfpc_if_pass (G := gfbComp (gfpcIf gfpqShape gfphS3) gfphS2)
    (gfpq_shape_fork (.fork (gfpxCode 1 ea) (gfpxCode n eb)) (gfpyEv ea eb) (r15NetProofPair J d))
    (r15NetCompose_cost s2 g2)
  exact ⟨_, r15NetCompose_cost s1 g1⟩

/-! ## 4. Reachable counterfactual at `rs = []`: only `pB.request` varies -/

/-- A separate request on which the `r = true` branch gains. -/
def gfphJ6u : Judgement := .tm [] (.op 6 [gnpZero]) gnpSort
def gfphD6u : Deriv := tmD (gfpsExt2 false false true) [] (.op 6 [gnpZero])
abbrev gfphQ6u : Tree := r15NetProofPair gfphJ6u gfphD6u

theorem gfph_op6u_ext2 (c c' x : Bool) : check (gfpsExt2 c c' x) gfphJ6u gfphD6u = decide (x = true) := by
  cases c <;> cases c' <;> cases x <;> decide +kernel

theorem gfph_op6u_absent (c c' : Bool) : check (gfptExt c c') gfphJ6u gfphD6u = false := by
  cases c <;> cases c' <;> decide +kernel

/-- The composite instance on the session's installed records at `rs = []`. -/
theorem gfph_reach_run (pA : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (a1 b1 c' : Bool)
    (r : Bool) (H : List gnpRepeatEvidence)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true)
    (m n : Nat) (J : Judgement) (d : Deriv) :
    ∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA (gfphPeer r H) a1 b1 c'))) (r15NetProofPair J d))
      (.fork (.fork (gtBool (check (gfpsExt2 (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh r) J d))
          (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') r)))
        (.fork (gfpxCode n (gfpsB pA (gfphPeer r H) a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer r H) a1 b1 c')))) N := by
  have hB := gfph_peer_valid r H hH
  obtain ⟨_, _, _, _, _, hfA, _⟩ := gfp_driver_exec pA (gfphPeer r H) hA hB a1 b1 [] 0 0
  have hea : gfpxInvariant (gfphA pA a1 b1 c') := gfpx_of_invariant _ hfA c'
  have heb := gfps_B_valid pA (gfphPeer r H) hA hB a1 b1 c'
  have hh := (gfps_B_fields pA (gfphPeer r H) a1 b1 c').2.2.2.2
  exact gfph_all_served m n (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer r H) a1 b1 c') hea heb
    (false, a1, gnpRepeatReceivedD false a1) (false, b1, gnpRepeatReceivedD false b1)
    (false, r, gnpRepeatReceivedD false r) H hh
    (gfph_seed_accept (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh r) J d

/-- Fixed `pA`, `a1`, `b1`, `c'`, counters, `pB.history` and the later query;
ONLY `pB.request` varies. A is identical before installation; both composed
runs complete; the persistent key differs; the later answer on `gfpsQ6` is
`tt` vs `leaf` (one-sided: the pre-install answer is `false`). -/
theorem gfph_counterfactual (pA : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (a1 b1 c' : Bool)
    (H : List gnpRepeatEvidence)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) (m n : Nat) :
    gfpxOf (gfpSessionFinal pA (gfphPeer false H) a1 b1 []).1 c' =
      gfpxOf (gfpSessionFinal pA (gfphPeer true H) a1 b1 []).1 c' ∧
    check (gfptExt (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh) gfpsJ6 gfpsD6 = false ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA (gfphPeer false H) a1 b1 c'))) gfpsQ6)
      (.fork (.fork Tree.tt (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') false)))
        (.fork (gfpxCode n (gfpsB pA (gfphPeer false H) a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer false H) a1 b1 c')))) N) ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA (gfphPeer true H) a1 b1 c'))) gfpsQ6)
      (.fork (.fork .leaf (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') true)))
        (.fork (gfpxCode n (gfpsB pA (gfphPeer true H) a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer true H) a1 b1 c')))) N) ∧
    gfpiMeta (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh false ≠
      gfpiMeta (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh true := by
  obtain ⟨N0, h0⟩ := gfph_reach_run pA hA a1 b1 c' false H hH m n gfpsJ6 gfpsD6
  obtain ⟨N1, h1⟩ := gfph_reach_run pA hA a1 b1 c' true H hH m n gfpsJ6 gfpsD6
  rw [gfps_op6_nullary] at h0
  rw [gfps_op6_unary] at h1
  exact ⟨rfl, gfps_op6_absent _ _, ⟨N0, h0⟩, ⟨N1, h1⟩, gfpi_meta_ne _ _⟩

/-- The same two runs on the separate request `gfphQ6u`: here the `r = true`
branch gains (`tt`) and `r = false` answers `leaf`; the pre-install answer is
`false`. -/
theorem gfph_counterfactual_unary (pA : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (a1 b1 c' : Bool)
    (H : List gnpRepeatEvidence)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) (m n : Nat) :
    check (gfptExt (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh) gfphJ6u gfphD6u = false ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA (gfphPeer false H) a1 b1 c'))) gfphQ6u)
      (.fork (.fork .leaf (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') false)))
        (.fork (gfpxCode n (gfpsB pA (gfphPeer false H) a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer false H) a1 b1 c')))) N) ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA (gfphPeer true H) a1 b1 c'))) gfphQ6u)
      (.fork (.fork Tree.tt (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') true)))
        (.fork (gfpxCode n (gfpsB pA (gfphPeer true H) a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA (gfphPeer true H) a1 b1 c')))) N) := by
  obtain ⟨N0, h0⟩ := gfph_reach_run pA hA a1 b1 c' false H hH m n gfphJ6u gfphD6u
  obtain ⟨N1, h1⟩ := gfph_reach_run pA hA a1 b1 c' true H hH m n gfphJ6u gfphD6u
  rw [gfph_op6u_ext2] at h0 h1
  exact ⟨gfph_op6u_absent _ _, ⟨N0, h0⟩, ⟨N1, h1⟩⟩

end Gat
end TreeCalculus
