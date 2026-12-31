/-
# N5 lane 2: feasibility of a received-message-selected second installation; second-level transport; a verdict-gated, message-selected, paid selection step

ExtRound R1 (YR2) found the exchange causally inert. This layer settles
feasibility FIRST, from the actual definitions, and then builds ONE bounded
step. It is NOT a second installation: no new state family is laid out or
admitted, and nothing selected here is stored for a later run (see "Missing
installer contract").

## 1. Feasibility from the actual definitions (kernel-decided)

**The existing message family cannot select two slots.**
- `gfps_fresh_cross`: the ORIGINAL extension check of a stored-capability
  message is
  `check (gfptExt cA c'A) (gfptFreshJ c'B) (gfptFreshD cB c'B) = decide (c'A = c'B)`,
  for all 16 cases. With independent fresh tags, A's receipt REJECTS B's
  message whenever `c'A ≠ c'B`.
- `gfps_fresh_pair_choice`: the message does not depend on the sender's
  choice (`gfptFreshPair false c' = gfptFreshPair true c'`).
- `gfps_fresh_unique`: for a FIXED A, every accepted stored-capability message
  equals `gfptFreshPair cA c'A`. There is exactly one accepted message, so it
  cannot choose two next slots.
- `gfps_verdict_table`, `gfps_ev_const` (this settles YR3): ExtRound's verdict
  is `gtBool (decide (er.fresh = es.fresh))`. In ExtRound's composite both
  records carry the same `c'`, so the round evidence is the CONSTANT
  `fork (fork tt P) (fork tt P)` with `P = gfptFreshPair false c'`.

**A two-valued family the original checker accepts: the stored current
certificate pair.**
- Every reachable installed record carries the canonical current pair
  `r15NetProofPair (gnpReceivedJ b) (gfpsCanonD b c')`, where `b` is its
  received bit (`gfps_B_fields`).
- `gfps_cert_cross`: A's ORIGINAL extension check accepts that pair for ALL
  16 `(cA, c'A, b, c'B)`. `gfps_receipt_accepts` shows the same through A's
  stored receipt program.
- The two pairs (`b = false` and `b = true`) are distinct
  (`gfps_cert_pair_ne`). These are meaningful protected judgements (the
  received concept), not tags.

**Obstruction in the actual composite (echo).**
- `gfps_echo`: after the first formation, B's bit and choice are `a1`, A's OWN
  step-1 request. A's history records `a1`.
- `gfps_echo_ne`: varying `a1` changes A's state.
- So in the composite, B's only two-valued accepted content is A's own
  request echoed back. A field-isolated counterfactual (A, its request and the
  network fixed; only B's message varies) is IMPOSSIBLE inside the composite
  with this family. It is feasible only at the level of a pair of admitted
  records (§3), where B may come from a different run (YR5 already records
  that any two admitted records can be paired).

## 2. Second-level checked transport

- `gfpsExt2 c c' c'' = gfptExt c c' ++ [.op (gnpSignalArity c'') gnpSort]`:
  a pure append, so slot 6 is fresh.
- Inclusion morphism `gmIdM (gfptExt c c')` with `gmInclD` obligations.
  `gfps_ext2_scoped`, `gfps_checked2` and `gfps_regular2` are kernel-decided
  for all 8 cases.
- `gfpsD2_checked`: the CURRENT extended certificate transports (`gmD_ok`)
  to a certificate that checks in `gfpsExt2`. The judgement is fixed
  (`gfps_protected2`).
- Retention: `gfps_private_ext2` (the private query answers `decide (c = w)`,
  as before) and `gfps_fresh_ext2` (the fresh-5 query answers
  `decide (c' = x)`, as before).
- New slot: `gfps_op6_nullary`, `gfps_op6_unary`, `gfps_op6_absent`. The fixed
  request `gfpsQ6` (`op 6 []`) checks in `gfpsExt2 c c' false`, is refused in
  `gfpsExt2 c c' true`, and is refused in `gfptExt c c'`.
- **Archive contract (data level, roadmap B decision).** `gfpsData` keeps the
  REPLACED current certificate as an `archive` with the explicit presentation
  label `(choice, fresh)`, meaning `gfptExt choice fresh`. `gfpsInvariant`
  checks the new certificate in `gfpsExt2`, the archive under its label, and
  the history under its old Boolean labels. `gfps_of_invariant`: from any
  admitted extended state, every `c''` yields a valid second-level record.
  This is a Lean-level contract only. There is NO tree layout, admission,
  installer or stored receipt for `gfpsData`.

## 3. The step (`gfpsStep`, on `fork (fork EA EB) Q`)

Gates, in order, each through CertGate's `If`; a refusal returns
`stem input` verbatim:
1. `gfpxAdmit EA`.
2. `gfpxAdmit EB`.
3. **Verdict:** A's STORED receipt (`gfpxAnswer`) applied to B's STORED
   current pair (fetched positionally from EB) must return `tt`.
4. A's counter is at least 1.

Served output:
`fork (fork EA' EB) (fork pairB (fork (gtPres (gfpsExt2 cA c'A c'')) ans))`.
- `EA'` is EA debited by exactly 1. `EB` is unchanged; B is not charged.
- `c''` is computed INSIDE the program from the received checked content: it
  is whether the received judgement's term has an argument (`gfps_sel`). For
  `gnpReceivedJ b` this is exactly `b`, so the new slot's arity equals the
  received term's argument count (`gfps_arity_of_term`).
- The second-level presentation tree is ASSEMBLED from A's own tags (read
  from A's record) and `c''`, with no table keyed by the outcome (`gfps_pres2`).
- `ans` is the NATIVE checker `gxCheckT` on that presentation and `Q`
  (`gfps_ans`): `gtBool (check (gfpsExt2 cA c'A c'') J d)`.

Theorems:
- `gfps_step_served`.
- `gfps_step_allraw`: for EVERY `EA`, `EB` and encoded pair `(J, d)`, the
  step either serves, with the exact output, or returns `stem input`. The
  FIRST failing gate is stated:
  - A not admitted;
  - A admitted, B not admitted;
  - both admitted, verdict false;
  - verdict true, A at 0.
- Controls:
  - `gfps_step_zero`: shortage.
  - `gfps_step_exhaust`: `m = 1` is served to 0, and the next step is
    refused.
  - `gfps_step_old_installed`: a malformed A.
  - `gfps_step_badB`: a malformed B.

**Counterfactual (`gfps_counterfactual`): two ACCEPTED branches.**
- Held FIXED:
  - A's entire record (ANY admitted extended state `ea`) and its counter;
  - the request `gfpsQ6`;
  - B's peers, B's own request `y`, B's fresh tag `c'B` and B's counter.
- Varied: ONLY B's received bit `x`. The exact B variation (`gfps_B_fields`)
  is in B's choice, bit, certificate and metadata, plus the head history
  entry `(false, x, …)`.
- Both verdicts are `tt`. The selected presentation differs
  (`gfps_pres2_ne`), the received pair differs, and the answer is `tt` for
  `x = false` and `leaf` for `x = true`.
- This is NOT success versus refusal: both branches pass every gate and are
  served.

## Missing installer contract (not built; no causal or RP2 credit claimed)

A second INSTALLATION would still need:
- a disjoint tree layout for `gfpsData`, with an all-raw admission (an
  8-key metadata table, a second-level receipt and capability, and the
  archive slot with its label);
- an installer that stores the selected `gfpsExt2` receipt and the transported
  certificate (via a selected translator), archives the replaced certificate,
  and keeps the actual counter and history;
- a paid use that fetches the INSTALLED receipt in a LATER run;
- the composite after ExtRound's actual returned states.

In the composite, B's message is the echo of A's request (§1), so a
field-isolated composite counterfactual needs a different B-owned two-valued
field. None exists in the frozen formation.

## Limits

- Transient: the selection and answer exist only in this step's output;
  nothing is installed or re-admitted.
- The verdict gate (gate 3) has no refusing inhabitant on reachable records
  (`gfps_cert_cross`). Whether some admitted record could be refused there is
  not settled.
- The pairing of A and B is unbound (YR5): B may come from a different run.
  There is no authentication, replay protection or ledger. Counters are
  self-asserted, and B is not charged.
- The pair-B fetch and the presentation are recomputed: the presentation is
  built twice and A's tag is read twice. All new counts are existential; no
  cost bound.
- The request domain is encoded proof pairs. Only `gfpsQ6` is instantiated.
- No axiom audit. All YR, XS, TR, IK, RA, CG, NW and ER limits are carried.

Imports only the compiled ExtRound. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushExtRound

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## 1. Feasibility: the existing stored-capability messages -/

/-- ORIGINAL extension check of a stored-capability message: accepted iff the
fresh tags agree. -/
theorem gfps_fresh_cross (cA c'A cB c'B : Bool) :
    check (gfptExt cA c'A) (gfptFreshJ c'B) (gfptFreshD cB c'B) = decide (c'A = c'B) := by
  cases cA <;> cases c'A <;> cases cB <;> cases c'B <;> decide +kernel

/-- The message does not depend on the sender's choice. -/
theorem gfps_fresh_pair_choice (c' : Bool) : gfptFreshPair false c' = gfptFreshPair true c' := by
  cases c' <;> decide +kernel

theorem gfps_fresh_pair_any (c c' : Bool) : gfptFreshPair c c' = gfptFreshPair false c' := by
  cases c
  · rfl
  · exact (gfps_fresh_pair_choice c').symm

/-- The two fresh tags give distinct messages. -/
theorem gfps_fresh_pair_tag (c : Bool) : gfptFreshPair c false ≠ gfptFreshPair c true := by
  cases c <;> decide +kernel

/-- For a FIXED A, the accepted stored-capability message is unique. -/
theorem gfps_fresh_unique (cA c'A cB c'B : Bool)
    (h : check (gfptExt cA c'A) (gfptFreshJ c'B) (gfptFreshD cB c'B) = true) :
    gfptFreshPair cB c'B = gfptFreshPair cA c'A := by
  rw [gfps_fresh_cross] at h
  have h2 : c'A = c'B := of_decide_eq_true h
  subst h2
  rw [gfps_fresh_pair_any cB, gfps_fresh_pair_any cA]

/-- ExtRound's verdict, computed. -/
theorem gfps_verdict_table (er es : gfpxData) :
    gfpyVerdict er es = gtBool (decide (er.fresh = es.fresh)) := by
  show gtBool (check (gfptExt er.choice er.fresh) (gfptFreshJ es.fresh) (gfptFreshD es.choice es.fresh)) = _
  rw [gfps_fresh_cross]

/-- ExtRound's evidence at a common fresh tag is constant (settles YR3). -/
theorem gfps_ev_const (ea eb : gfpxData) (h : ea.fresh = eb.fresh) :
    gfpyEv ea eb =
      .fork (.fork Tree.tt (gfptFreshPair false eb.fresh)) (.fork Tree.tt (gfptFreshPair false eb.fresh)) := by
  show Tree.fork (Tree.fork (gfpyVerdict ea eb) (gfptFreshPair eb.choice eb.fresh))
    (Tree.fork (gfpyVerdict eb ea) (gfptFreshPair ea.choice ea.fresh)) = _
  rw [gfps_verdict_table, gfps_verdict_table, gfps_fresh_pair_any eb.choice, gfps_fresh_pair_any ea.choice, h,
    decide_eq_true (rfl : eb.fresh = eb.fresh)]
  try rfl

/-! ## 1. Feasibility: the stored current certificate pair -/

/-- The canonical current certificate of every reachable extended record. -/
abbrev gfpsCanonD (b c' : Bool) : Deriv := gfptD b c' b (gnpSignalD b b (gnpRepeatReceivedD false b))

/-- A's ORIGINAL extension check accepts BOTH received-bit pairs, at every
`(cA, c'A)` and every sender tag. -/
theorem gfps_cert_cross (cA c'A b c'B : Bool) :
    check (gfptExt cA c'A) (gnpReceivedJ b) (gfpsCanonD b c'B) = true := by
  cases cA <;> cases c'A <;> cases b <;> cases c'B <;> decide +kernel

theorem gfps_cert_pair_ne (c1 c2 : Bool) :
    r15NetProofPair (gnpReceivedJ false) (gfpsCanonD false c1) ≠
      r15NetProofPair (gnpReceivedJ true) (gfpsCanonD true c2) := by
  cases c1 <;> cases c2 <;> decide +kernel

/-- The same acceptance through A's stored receipt program. -/
theorem gfps_receipt_accepts (cA c'A b c'B : Bool) :
    ∃ n, Tree.EvalC (gfptReceipt cA c'A) (r15NetProofPair (gnpReceivedJ b) (gfpsCanonD b c'B)) Tree.tt n := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total (gnpSignalPres cA) (gfptExt cA c'A) (gfptMorph cA) (gfptDs cA c'A)
    (gnpReceivedJ b) (gfpsCanonD b c'B)
  rw [gfps_cert_cross] at hu
  exact ⟨u, hu⟩

/-- A reachable B record: the first formation's B output, installed at `c'B`.
`x` is B's received bit (A's step-1 request in the session). -/
abbrev gfpsB (pA pB : gnpSignalPeer) (x y c'B : Bool) : gfpxData :=
  gfpxOf (gfpSessionFinal pA pB x y []).2 c'B

/-- The exact fields of the reachable B record. -/
theorem gfps_B_fields (pA pB : gnpSignalPeer) (x y c'B : Bool) :
    (gfpsB pA pB x y c'B).bit = x ∧ (gfpsB pA pB x y c'B).choice = x ∧
    (gfpsB pA pB x y c'B).fresh = c'B ∧ (gfpsB pA pB x y c'B).certificate = gfpsCanonD x c'B ∧
    (gfpsB pA pB x y c'B).history =
      (false, x, gnpRepeatReceivedD false x) :: (false, y, gnpRepeatReceivedD false y) ::
        (false, pB.request, pB.certificate) :: pB.history :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem gfps_B_valid (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (x y c'B : Bool) : gfpxInvariant (gfpsB pA pB x y c'B) := by
  obtain ⟨_, _, _, _, _, _, hfB⟩ := gfp_driver_exec pA pB hA hB x y [] 0 0
  exact gfpx_of_invariant _ hfB c'B

/-! ## 1. Obstruction in the composite: B's received bit is A's own request -/

theorem gfps_echo (pA pB : gnpSignalPeer) (a1 b1 : Bool) :
    (gfpSessionFinal pA pB a1 b1 []).2.bit = a1 ∧ (gfpSessionFinal pA pB a1 b1 []).2.choice = a1 ∧
    (gfpSessionFinal pA pB a1 b1 []).1.history =
      (false, b1, gnpRepeatReceivedD false b1) :: (false, a1, gnpRepeatReceivedD false a1) ::
        (false, pA.request, pA.certificate) :: pA.history :=
  ⟨rfl, rfl, rfl⟩

/-- Varying B's received bit `a1` inside the composite changes A's state. -/
theorem gfps_echo_ne (pA pB : gnpSignalPeer) (b1 : Bool) :
    (gfpSessionFinal pA pB true b1 []).1 ≠ (gfpSessionFinal pA pB false b1 []).1 := by
  intro h
  have h2 := congrArg gnpSignalData.history h
  rw [(gfps_echo pA pB true b1).2.2, (gfps_echo pA pB false b1).2.2] at h2
  simp at h2

/-! ## 2. Second-level checked transport -/

def gfpsExt2 (c c' c'' : Bool) : Pres := gfptExt c c' ++ [.op (gnpSignalArity c'') gnpSort]

def gfpsMorph2 (c c' : Bool) : GmMorph := gmIdM (gfptExt c c')

def gfpsDs2 (c c' c'' : Bool) : List Deriv := gmInclD (gfpsExt2 c c' c'') (gfptExt c c')

theorem gfps_ext2_scoped (c c' c'' : Bool) : (gfpsExt2 c c' c'').scoped = true := by
  cases c <;> cases c' <;> cases c'' <;> decide +kernel

theorem gfps_checked2 (c c' c'' : Bool) :
    gmCheck (gfptExt c c') (gfpsExt2 c c' c'') (gfpsMorph2 c c') (gfpsDs2 c c' c'') = true := by
  cases c <;> cases c' <;> cases c'' <;> decide +kernel

theorem gfps_regular2 (c c' c'' : Bool) : gmRegular (gfptExt c c') (gfpsDs2 c c' c'') = true := by
  cases c <;> cases c' <;> cases c'' <;> decide +kernel

theorem gfps_protected2 (c c' bit : Bool) : gmJ (gfpsMorph2 c c') (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases c <;> cases c' <;> cases bit <;> first | rfl | decide +kernel

def gfpsD2 (c c' c'' bit : Bool) (d : Deriv) : Deriv :=
  gmD (gfptExt c c') (gfpsExt2 c c' c'') (gfpsMorph2 c c') (gfpsDs2 c c' c'') (gnpReceivedJ bit) d

/-- The current extended certificate transports to one that checks in `gfpsExt2`. -/
theorem gfpsD2_checked (c c' c'' bit : Bool) (d : Deriv)
    (hc : check (gfptExt c c') (gnpReceivedJ bit) d = true) :
    check (gfpsExt2 c c' c'') (gnpReceivedJ bit) (gfpsD2 c c' c'' bit d) = true := by
  have h := gmD_ok (gfpt_ext_scoped c c') (gfps_ext2_scoped c c' c'') (gfps_checked2 c c' c'')
    (gfps_regular2 c c' c'') d hc (show gmArgsOK (gnpReceivedJ bit) from by cases bit <;> trivial)
  rwa [gfps_protected2 c c' bit] at h

/-- Retention: the private query is answered exactly as before. -/
theorem gfps_private_ext2 (c c' c'' w : Bool) :
    check (gfpsExt2 c c' c'') (gnpSignalPrivateJ w) (gnpSignalPrivateD w) = decide (c = w) := by
  cases c <;> cases c' <;> cases c'' <;> cases w <;> decide +kernel

/-- Retention: the fresh-5 query is answered exactly as before. -/
theorem gfps_fresh_ext2 (c c' c'' x : Bool) :
    check (gfpsExt2 c c' c'') (gfptFreshJ x) (gfptFreshD c x) = decide (c' = x) := by
  cases c <;> cases c' <;> cases c'' <;> cases x <;> decide +kernel

/-- The fixed request at the new slot 6. -/
def gfpsJ6 : Judgement := .tm [] (.op 6 []) gnpSort

def gfpsD6 : Deriv := tmD (gfpsExt2 false false false) [] (.op 6 [])

abbrev gfpsQ6 : Tree := r15NetProofPair gfpsJ6 gfpsD6

theorem gfps_op6_nullary (c c' : Bool) : check (gfpsExt2 c c' false) gfpsJ6 gfpsD6 = true := by
  cases c <;> cases c' <;> decide +kernel

theorem gfps_op6_unary (c c' : Bool) : check (gfpsExt2 c c' true) gfpsJ6 gfpsD6 = false := by
  cases c <;> cases c' <;> decide +kernel

theorem gfps_op6_absent (c c' : Bool) : check (gfptExt c c') gfpsJ6 gfpsD6 = false := by
  cases c <;> cases c' <;> decide +kernel

/-- Archive contract: the replaced current certificate is kept with the
explicit presentation label `(choice, fresh)`, meaning `gfptExt choice fresh`. -/
structure gfpsData where
  choice : Bool
  fresh : Bool
  fresh2 : Bool
  bit : Bool
  certificate : Deriv
  archive : Deriv
  history : List gnpRepeatEvidence

def gfpsInvariant (e : gfpsData) : Prop :=
  check (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate = true ∧
  check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive = true ∧
  ∀ ev ∈ e.history, check (gnpRepeatPres ev.1) (gnpReceivedJ ev.2.1) ev.2.2 = true

def gfpsOf (e : gfpxData) (c'' : Bool) : gfpsData :=
  ⟨e.choice, e.fresh, c'', e.bit, gfpsD2 e.choice e.fresh c'' e.bit e.certificate, e.certificate, e.history⟩

theorem gfps_of_invariant (e : gfpxData) (h : gfpxInvariant e) (c'' : Bool) : gfpsInvariant (gfpsOf e c'') :=
  ⟨gfpsD2_checked e.choice e.fresh c'' e.bit e.certificate h.1, h.1, h.2⟩

theorem gfps_pres2_ne (c c' : Bool) : gtPres (gfpsExt2 c c' false) ≠ gtPres (gfpsExt2 c c' true) := by
  cases c <;> cases c' <;> decide +kernel

/-- The new slot's arity is the received term's argument count. -/
theorem gfps_arity_of_term (b : Bool) :
    gnpReceiverTerm b = .op (if b then 2 else 1) (if b then [gnpZero] else []) ∧
    (gnpSignalArity b).length = (if b then [gnpZero] else []).length := by
  cases b <;> exact ⟨rfl, rfl⟩

/-! ## 3. Programs of the step (on `fork (fork EA EB) Q`) -/

def gfpsEA : Tree := gfbComp Tree.fstT Tree.fstT
def gfpsEB : Tree := gfbComp Tree.sndT Tree.fstT

/-- B's STORED current pair. -/
def gfpsPairB : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT gfpsEB)

/-- On a proof pair: the argument list of the judgement's term. -/
def gfpsArgsOf : Tree :=
  gfbComp Tree.sndT (gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.sndT Tree.fstT)))

def gfpsIsFork : Tree := gfprIfFork (.fork .leaf Tree.tt)

/-- `c''`, read from the received content. -/
def gfpsSel : Tree := gfbComp gfpsIsFork (gfbComp gfpsArgsOf gfpsPairB)

/-- A's tag `fork (gtBool c) (gtBool c')`, from A's own metadata. -/
def gfpsTagA : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT (gfbComp Tree.fstT gfpsEA))
def gfpsCA : Tree := gfbComp Tree.fstT gfpsTagA
def gfpsCA' : Tree := gfbComp Tree.sndT gfpsTagA

def gfpsDeclSel : Tree :=
  .fork (.fork (gtDecl (.op (gnpSignalArity false) gnpSort))
    (.fork .leaf (gtDecl (.op (gnpSignalArity true) gnpSort)))) .leaf

/-- The second-level presentation, assembled from A's tags and `c''`. -/
def gfpsPres2 : Tree :=
  gnpPairPrograms (.fork .leaf (gtDecl (.sort [])))
    (gnpPairPrograms (.fork .leaf (gtDecl (.op [] gnpSort)))
      (gnpPairPrograms (.fork .leaf (gtDecl (.op [gnpSort] gnpSort)))
        (gnpPairPrograms (.fork .leaf (gtDecl (.op [gnpSort, gnpSort] gnpSort)))
          (gnpPairPrograms (gfbComp gfpsDeclSel gfpsCA)
            (gnpPairPrograms (gfbComp gfpsDeclSel gfpsCA')
              (gnpPairPrograms (gfbComp gfpsDeclSel gfpsSel) (.fork .leaf .leaf)))))))

/-- The native checker on the selected presentation and the request `Q`. -/
def gfpsAns : Tree := gfbComp gxCheckT (gnpPairPrograms gfpsPres2 Tree.sndT)

/-- A's STORED receipt on B's STORED current pair. -/
def gfpsVerdict : Tree := gfbComp gfpxAnswer (gnpPairPrograms gfpsEA gfpsPairB)

def gfpsServe : Tree :=
  gnpPairPrograms (gnpPairPrograms (gfbComp gfpxDebit Tree.fstT) gfpsEB)
    (gnpPairPrograms gfpsPairB (gnpPairPrograms gfpsPres2 gfpsAns))

def gfpsStep : Tree :=
  gfpcIf (gfbComp gfpxAdmit gfpsEA)
    (gfpcIf (gfbComp gfpxAdmit gfpsEB)
      (gfpcIf gfpsVerdict (gfpcIf (gfbComp gfpkPos (gfbComp gfpxTokOf Tree.fstT)) gfpsServe)))

/-! ## 3. Execution lemmas -/

theorem gfps_pairB (EA Q : Tree) (kb : Nat) (eb : gfpxData) :
    ∃ n, Tree.EvalC gfpsPairB (.fork (.fork EA (gfpxCode kb eb)) Q)
      (r15NetProofPair (gnpReceivedJ eb.bit) eb.certificate) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork EA (gfpxCode kb eb)) Q) (Tree.gcSnd EA (gfpxCode kb eb))
  have h2 := r15NetCompose_cost h1
    (Tree.gcSnd (.fork (gfpxMeta eb.choice eb.fresh) (Tree.num kb)) (gfpyBody eb))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcFst (r15NetProofPair (gnpReceivedJ eb.bit) eb.certificate) (gnpRepeatHistoryCode eb.history))⟩

theorem gfps_pair_code (b : Bool) (d : Deriv) :
    r15NetProofPair (gnpReceivedJ b) d =
      .fork (.fork (Tree.num 2) (.fork (gtCtx [])
        (.fork (.fork (Tree.num (if b then 2 else 1)) (gtTms (if b then [gnpZero] else []))) (gtSrt gnpSort))))
        (gtDeriv d) := by
  cases b <;> rfl

theorem gfps_args (b : Bool) (d : Deriv) :
    ∃ n, Tree.EvalC gfpsArgsOf (r15NetProofPair (gnpReceivedJ b) d) (gtTms (if b then [gnpZero] else [])) n := by
  rw [gfps_pair_code]
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost (r15NetCompose_cost (r15NetCompose_cost
    (Tree.gcFst _ _) (Tree.gcSnd _ _)) (Tree.gcSnd _ _)) (Tree.gcFst _ _)) (Tree.gcSnd _ _)⟩

theorem gfps_isfork (b : Bool) :
    ∃ n, Tree.EvalC gfpsIsFork (gtTms (if b then [gnpZero] else [])) (gtBool b) n := by
  cases b
  · exact ⟨_, gfpr_if_leaf _⟩
  · exact ⟨_, gfpr_if_fork (Tree.EvalC.k Tree.tt _)⟩

/-- `c''` is B's received bit, read from B's stored pair. -/
theorem gfps_sel (EA Q : Tree) (kb : Nat) (eb : gfpxData) :
    ∃ n, Tree.EvalC gfpsSel (.fork (.fork EA (gfpxCode kb eb)) Q) (gtBool eb.bit) n := by
  obtain ⟨_, h1⟩ := gfps_pairB EA Q kb eb
  obtain ⟨_, h2⟩ := gfps_args eb.bit eb.certificate
  obtain ⟨_, h3⟩ := gfps_isfork eb.bit
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost h1 h2) h3⟩

theorem gfps_tagA (ka : Nat) (ea : gfpxData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpsTagA (.fork (.fork (gfpxCode ka ea) EB) Q) (.fork (gtBool ea.choice) (gtBool ea.fresh)) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode ka ea) EB) Q) (Tree.gcFst (gfpxCode ka ea) EB)
  have h2 := r15NetCompose_cost h1 (Tree.gcFst (.fork (gfpxMeta ea.choice ea.fresh) (Tree.num ka)) (gfpyBody ea))
  have h3 := r15NetCompose_cost h2 (Tree.gcFst (gfpxMeta ea.choice ea.fresh) (Tree.num ka))
  exact ⟨_, r15NetCompose_cost h3 (Tree.gcFst (.fork (gtBool ea.choice) (gtBool ea.fresh))
    (.fork (gtPres (gfptExt ea.choice ea.fresh)) (.fork (gfptReceipt ea.choice ea.fresh) (gfpxCap ea.choice ea.fresh))))⟩

theorem gfps_decl_sel (b : Bool) :
    ∃ n, Tree.EvalC gfpsDeclSel (gtBool b) (gtDecl (.op (gnpSignalArity b) gnpSort)) n := by
  cases b
  · exact ⟨1, Tree.EvalC.tleaf (gtDecl (.op (gnpSignalArity false) gnpSort))
      (.fork .leaf (gtDecl (.op (gnpSignalArity true) gnpSort))) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k (gtDecl (.op (gnpSignalArity true) gnpSort)) .leaf)⟩

theorem gfps_pres2_code (c c' c'' : Bool) :
    gtPres (gfpsExt2 c c' c'') =
      .fork (gtDecl (.sort [])) (.fork (gtDecl (.op [] gnpSort)) (.fork (gtDecl (.op [gnpSort] gnpSort))
        (.fork (gtDecl (.op [gnpSort, gnpSort] gnpSort)) (.fork (gtDecl (.op (gnpSignalArity c) gnpSort))
          (.fork (gtDecl (.op (gnpSignalArity c') gnpSort)) (.fork (gtDecl (.op (gnpSignalArity c'') gnpSort))
            .leaf)))))) := by
  cases c <;> cases c' <;> cases c'' <;> rfl

theorem gfps_pres2 (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpsPres2 (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gtPres (gfpsExt2 ea.choice ea.fresh eb.bit)) n := by
  obtain ⟨_, hT⟩ := gfps_tagA ka ea (gfpxCode kb eb) Q
  have hC := r15NetCompose_cost hT (Tree.gcFst (gtBool ea.choice) (gtBool ea.fresh))
  have hC' := r15NetCompose_cost hT (Tree.gcSnd (gtBool ea.choice) (gtBool ea.fresh))
  obtain ⟨_, hS⟩ := gfps_sel (gfpxCode ka ea) Q kb eb
  obtain ⟨_, d1⟩ := gfps_decl_sel ea.choice
  obtain ⟨_, d2⟩ := gfps_decl_sel ea.fresh
  obtain ⟨_, d3⟩ := gfps_decl_sel eb.bit
  have e1 := r15NetCompose_cost hC d1
  have e2 := r15NetCompose_cost hC' d2
  have e3 := r15NetCompose_cost hS d3
  rw [gfps_pres2_code]
  exact ⟨_, gnpPairPrograms_exec (Tree.EvalC.k _ _) (gnpPairPrograms_exec (Tree.EvalC.k _ _)
    (gnpPairPrograms_exec (Tree.EvalC.k _ _) (gnpPairPrograms_exec (Tree.EvalC.k _ _)
      (gnpPairPrograms_exec e1 (gnpPairPrograms_exec e2 (gnpPairPrograms_exec e3 (Tree.EvalC.k _ _)))))))⟩

theorem gfps_ans (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpsAns (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) (r15NetProofPair J d))
      (gtBool (check (gfpsExt2 ea.choice ea.fresh eb.bit) J d)) n := by
  obtain ⟨_, hP⟩ := gfps_pres2 ka ea kb eb (r15NetProofPair J d)
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gfpsExt2 ea.choice ea.fresh eb.bit) J d
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hP
    (Tree.gcSnd (.fork (gfpxCode ka ea) (gfpxCode kb eb)) (r15NetProofPair J d))) hm⟩

theorem gfps_verdict (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpsVerdict (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gtBool (check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate)) n := by
  have hEA := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
    (Tree.gcFst (gfpxCode ka ea) (gfpxCode kb eb))
  obtain ⟨_, hB⟩ := gfps_pairB (gfpxCode ka ea) Q kb eb
  obtain ⟨_, hans⟩ := gfpx_answer ka ea (gnpReceivedJ eb.bit) eb.certificate
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hEA hB) hans⟩

/-! ## 3. The step: served, all-raw, controls -/

abbrev gfpsOut (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (J : Judgement) (d : Deriv) : Tree :=
  .fork (.fork (gfpxCode ka ea) (gfpxCode kb eb))
    (.fork (r15NetProofPair (gnpReceivedJ eb.bit) eb.certificate)
      (.fork (gtPres (gfpsExt2 ea.choice ea.fresh eb.bit))
        (gtBool (check (gfpsExt2 ea.choice ea.fresh eb.bit) J d))))

theorem gfps_step_served (ka kb : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true)
    (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpsStep (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) (r15NetProofPair J d))
      (gfpsOut ka ea kb eb J d) n := by
  have hI1 := Tree.gcFst (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) (r15NetProofPair J d)
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  obtain ⟨_, hA⟩ := gfpx_admit_ok (ka + 1) ea hea
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb heb
  have gA := r15NetCompose_cost hEA hA
  have gB := r15NetCompose_cost hEB hB
  obtain ⟨_, hver⟩ := gfps_verdict (ka + 1) ea kb eb (r15NetProofPair J d)
  rw [hv] at hver
  have pT := r15NetCompose_cost hI1 (gfpx_tok (ka + 1) ea (gfpxCode kb eb))
  have pA := r15NetCompose_cost pT (gfpk_pos_succ ka)
  obtain ⟨_, hD⟩ := gfpy_debit ka ea (gfpxCode kb eb)
  have hDA := r15NetCompose_cost hI1 hD
  obtain ⟨_, hPB⟩ := gfps_pairB (gfpxCode (ka + 1) ea) (r15NetProofPair J d) kb eb
  obtain ⟨_, hP2⟩ := gfps_pres2 (ka + 1) ea kb eb (r15NetProofPair J d)
  obtain ⟨_, hAns⟩ := gfps_ans (ka + 1) ea kb eb J d
  have hs := gnpPairPrograms_exec (gnpPairPrograms_exec hDA hEB)
    (gnpPairPrograms_exec hPB (gnpPairPrograms_exec hP2 hAns))
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass hver (gfpc_if_pass pA hs)))⟩

/-- Shortage: verdict `tt` but A at 0; the input is retained. -/
theorem gfps_step_zero (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData) (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true)
    (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpsStep (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) (r15NetProofPair J d))
      (.stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) (r15NetProofPair J d))) n := by
  have hI1 := Tree.gcFst (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) (r15NetProofPair J d)
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode 0 ea) (gfpxCode kb eb))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode 0 ea) (gfpxCode kb eb))
  obtain ⟨_, hA⟩ := gfpx_admit_ok 0 ea hea
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb heb
  obtain ⟨_, hver⟩ := gfps_verdict 0 ea kb eb (r15NetProofPair J d)
  rw [hv] at hver
  have pA := r15NetCompose_cost (r15NetCompose_cost hI1 (gfpx_tok 0 ea (gfpxCode kb eb))) gfpk_pos_zero
  exact ⟨_, gfpc_if_pass (r15NetCompose_cost hEA hA) (gfpc_if_pass (r15NetCompose_cost hEB hB)
    (gfpc_if_pass hver (gfpc_if_refuse pA)))⟩

/-- `m = 1`: served down to 0; the next step on the returned A is refused. -/
theorem gfps_step_exhaust (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true)
    (J : Judgement) (d : Deriv) :
    (∃ n, Tree.EvalC gfpsStep (.fork (.fork (gfpxCode 1 ea) (gfpxCode kb eb)) (r15NetProofPair J d))
      (gfpsOut 0 ea kb eb J d) n) ∧
    (∃ n, Tree.EvalC gfpsStep (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) (r15NetProofPair J d))
      (.stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) (r15NetProofPair J d))) n) :=
  ⟨gfps_step_served 0 kb ea eb hea heb hv J d, gfps_step_zero ea hea kb eb heb hv J d⟩

/-- Malformed A: an old installed record is refused before any dispatch. -/
theorem gfps_step_old_installed (t : Nat) (s : gnpSignalData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpsStep (.fork (.fork (gnpSignalDataCode t s) EB) Q)
      (.stem (.fork (.fork (gnpSignalDataCode t s) EB) Q)) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_old_installed t s
  have hEA := r15NetCompose_cost (Tree.gcFst (.fork (gnpSignalDataCode t s) EB) Q)
    (Tree.gcFst (gnpSignalDataCode t s) EB)
  exact ⟨_, gfpc_if_refuse (r15NetCompose_cost hEA hA)⟩

/-- Malformed B: a `.teleNil` extended record in the B slot is refused. -/
theorem gfps_step_badB (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (c c' b : Bool) (kb : Nat) (Q : Tree) :
    ∃ n, Tree.EvalC gfpsStep (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpxBad c c' b))) Q)
      (.stem (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpxBad c c' b))) Q)) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_ok ka ea hea
  obtain ⟨_, hB⟩ := gfpx_bad_refused c c' b kb
  have hI1 := Tree.gcFst (.fork (gfpxCode ka ea) (gfpxCode kb (gfpxBad c c' b))) Q
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode ka ea) (gfpxCode kb (gfpxBad c c' b)))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode ka ea) (gfpxCode kb (gfpxBad c c' b)))
  exact ⟨_, gfpc_if_pass (r15NetCompose_cost hEA hA) (gfpc_if_refuse (r15NetCompose_cost hEB hB))⟩

abbrev gfpsServed (EA EB : Tree) (J : Judgement) (d : Deriv) (O : Tree) : Prop :=
  ∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData),
    EA = gfpxCode (ka + 1) ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true ∧
    O = gfpsOut ka ea kb eb J d

/-- The FIRST failing gate. -/
abbrev gfpsRefused (EA EB : Tree) : Prop :=
  ¬ gfpxAdmitted EA ∨
  (gfpxAdmitted EA ∧ ¬ gfpxAdmitted EB) ∨
  (∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData),
    EA = gfpxCode ka ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = false) ∨
  (∃ (ea : gfpxData) (kb : Nat) (eb : gfpxData),
    EA = gfpxCode 0 ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true)

/-- ALL-RAW classification of the step, with the input retained on refusal. -/
theorem gfps_step_allraw (EA EB : Tree) (J : Judgement) (d : Deriv) :
    ∃ O n, Tree.EvalC gfpsStep (.fork (.fork EA EB) (r15NetProofPair J d)) O n ∧
      (gfpsServed EA EB J d O ∨
        (O = .stem (.fork (.fork EA EB) (r15NetProofPair J d)) ∧ gfpsRefused EA EB)) := by
  have hI1 := Tree.gcFst (.fork EA EB) (r15NetProofPair J d)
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
      obtain ⟨_, hver⟩ := gfps_verdict ka ea kb eb (r15NetProofPair J d)
      have hcase : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> decide
      rcases hcase (check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate) with hv | hv
      · rw [hv] at hver
        cases ka with
        | zero =>
          have pA := r15NetCompose_cost (r15NetCompose_cost hI1 (gfpx_tok 0 ea (gfpxCode kb eb))) gfpk_pos_zero
          exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass hver (gfpc_if_refuse pA))),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨ea, kb, eb, rfl, hea, rfl, heb, hv⟩))⟩⟩
        | succ ka =>
          obtain ⟨_, hs⟩ := gfps_step_served ka kb ea eb hea heb hv J d
          exact ⟨_, _, hs, Or.inl ⟨ka, ea, kb, eb, rfl, hea, rfl, heb, hv, rfl⟩⟩
      · rw [hv] at hver
        exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_refuse hver)),
          Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨ka, ea, kb, eb, rfl, hea, rfl, heb, hv⟩))⟩⟩

theorem gfps_step_det {I O O' : Tree} {n n' : Nat} (h : Tree.EvalC gfpsStep I O n)
    (h' : Tree.EvalC gfpsStep I O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

/-! ## 3. Counterfactual: A, the request and B's other inputs fixed; only B's received bit varies -/

theorem gfps_counterfactual (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea)
    (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (y c'B : Bool) (kb : Nat) :
    (∃ N, Tree.EvalC gfpsStep
      (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb (gfpsB pA pB false y c'B))) gfpsQ6)
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpsB pA pB false y c'B)))
        (.fork (r15NetProofPair (gnpReceivedJ false) (gfpsCanonD false c'B))
          (.fork (gtPres (gfpsExt2 ea.choice ea.fresh false)) Tree.tt))) N) ∧
    (∃ N, Tree.EvalC gfpsStep
      (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb (gfpsB pA pB true y c'B))) gfpsQ6)
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpsB pA pB true y c'B)))
        (.fork (r15NetProofPair (gnpReceivedJ true) (gfpsCanonD true c'B))
          (.fork (gtPres (gfpsExt2 ea.choice ea.fresh true)) .leaf))) N) ∧
    gtPres (gfpsExt2 ea.choice ea.fresh false) ≠ gtPres (gfpsExt2 ea.choice ea.fresh true) ∧
    r15NetProofPair (gnpReceivedJ false) (gfpsCanonD false c'B) ≠
      r15NetProofPair (gnpReceivedJ true) (gfpsCanonD true c'B) := by
  obtain ⟨n0, h0⟩ := gfps_step_served ka kb ea (gfpsB pA pB false y c'B) hea
    (gfps_B_valid pA pB hA hB false y c'B) (gfps_cert_cross ea.choice ea.fresh false c'B) gfpsJ6 gfpsD6
  obtain ⟨n1, h1⟩ := gfps_step_served ka kb ea (gfpsB pA pB true y c'B) hea
    (gfps_B_valid pA pB hA hB true y c'B) (gfps_cert_cross ea.choice ea.fresh true c'B) gfpsJ6 gfpsD6
  have h0' : Tree.EvalC gfpsStep
      (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb (gfpsB pA pB false y c'B))) gfpsQ6)
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpsB pA pB false y c'B)))
        (.fork (r15NetProofPair (gnpReceivedJ false) (gfpsCanonD false c'B))
          (.fork (gtPres (gfpsExt2 ea.choice ea.fresh false))
            (gtBool (check (gfpsExt2 ea.choice ea.fresh false) gfpsJ6 gfpsD6))))) n0 := h0
  have h1' : Tree.EvalC gfpsStep
      (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb (gfpsB pA pB true y c'B))) gfpsQ6)
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb (gfpsB pA pB true y c'B)))
        (.fork (r15NetProofPair (gnpReceivedJ true) (gfpsCanonD true c'B))
          (.fork (gtPres (gfpsExt2 ea.choice ea.fresh true))
            (gtBool (check (gfpsExt2 ea.choice ea.fresh true) gfpsJ6 gfpsD6))))) n1 := h1
  rw [gfps_op6_nullary] at h0'
  rw [gfps_op6_unary] at h1'
  exact ⟨⟨n0, h0'⟩, ⟨n1, h1'⟩, gfps_pres2_ne ea.choice ea.fresh, gfps_cert_pair_ne c'B c'B⟩

end Gat
end TreeCalculus
