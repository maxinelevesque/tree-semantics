/-
# N5 lane 2: a gated reciprocal round on still-installed EXTENDED states, then a paid use

ExtState R1's decisive obligation, delivered as ONE bounded layer, with the
obstruction to a full "second formation" stated explicitly (see the end of
this header).

## The round (`gfpyRound`, on `fork EA EB`)

- **Gates, in order, each through CertGate's `If`:** `gfpxAdmit EA`,
  `gfpxAdmit EB`, A's canonical counter `≥ 1`, B's counter `≥ 1`. Any failed
  gate returns `stem (fork EA EB)`, the input verbatim. No stored code of
  either record is dispatched before both admissions have run and passed.
  This holds by construction; there is no trace or no-call theorem.
- **Messages, produced by the STORED capability.** `msgA` is EA's capability
  fetched from EA's own metadata (`gnpSignalGetCapability`) and executed
  (`gnpSignalUseCapability`). It yields `gfptFreshPair cA cA'`, the
  fresh-slot pair; likewise `msgB`. (The stored capability produces the
  fresh pair, not the private pair; ExtState R1 XS4.)
- **Verdicts, by the STORED receipt.** `verdictA` is EA's receipt, fetched
  from EA, applied to `msgB`; likewise `verdictB`. The value is
  `gtBool (check (gfptExt cA cA') (gfptFreshJ cB') (gfptFreshD cB cB'))`.
- **Output:** `fork (fork EA' EB') (fork (fork verdictA msgB) (fork verdictB msgA))`.
  - `EA'` and `EB'` are the SAME records with their counters debited by
    exactly 1.
  - Metadata, receipt, capability, current certificate and history are
    unchanged.

## Evidence and history policy (explicit)

- The round evidence (each peer's verdict and the message it received) is
  EXPOSED as a separate output field. It is NOT written into history.
- The history keeps its old Boolean labels (`gnpRepeatPres phase`). Those
  labels cannot name `gfptExt c c'`, and no new label is introduced. The
  current certificate is unchanged by the round.
- Roadmap B's archive/revalidation obligation is NOT closed.

## Composition (`gfpyAll c'`, on `fork Z1 Q`, one tree)

1. The GATED first formation, `gfpwGate` (via Readmit's `gfpqFirst`), runs
   on `Z1`.
2. A shape gate checks that the step-1 output is a fork. Otherwise the
   result is `stem (fork R1 Q)`.
3. BOTH actual returned states are installed (`gfpxInstall c'`, admission
   first), and the round runs on them.
4. A shape gate checks that the round served. Otherwise the result is
   `stem (fork (stem (fork EA EB)) (fork (fork N2 X) Q))`, with everything
   retained.
5. One paid use (`gfpxUse`) reads the receipt FROM the post-round A state on
   request `Q`. The output is
   `fork useOut (fork EB' (fork roundEvidence (fork N2 X)))`: B's state, the
   round evidence and step 1's network are kept.

**Ledger.** If step 1 returns A at `M`: installation leaves it at `M`, the
round takes it to `M−1`, and the use takes it to `M−2`. B goes `N → N−1`.
Installation is unmetered.

## Theorems

- `gfpy_round_allraw`: for EVERY `EA`, `EB`, the round either serves, with
  the exact output and both debits, or returns `stem (fork EA EB)`. The
  reason is stated:
  - A not admitted;
  - B not admitted;
  - A at 0;
  - B at 0.
- `gfpy_all_allraw`: for EVERY `Z1` and every encoded proof-pair request
  `Q`, the outcome is one of:
  - a step-1 refusal, giving `stem`;
  - S/R from valid peers, after which both installed and the round is
    classified: either served, with the actual use run and the exact output,
    or a counter at 0, giving the nested `stem` with all data retained.
- `gfpy_all_funded`: valid peers with returned counters `m+1+1` and `n+1`.
  Step 1 S/R is derived, and the final output is exact. The answer is
  `gtBool (check (gfptExt cA c') J d)`, and the counters end at `m` and `n`.

## Controls

- `gfpy_seed_round`: a nonempty successful reciprocal round, with both
  verdicts `tt` when `a1 = b1`.
- `gfpy_round_zeroA`, `gfpy_round_zeroB`: a counter at 0 is refused.
- `gfpy_round_old_installed`: an old installed record in a slot is refused.
- `gfpy_round_bad`: a `.teleNil` extended record is refused.
- `gfpy_seed_counterfactual`: hold FIXED the network, `c'`, the allowances,
  `a1` and the paid request (`gnpSignalPrivatePair true`, the KEPT private
  capability, which is distinct from the migrated `ReceivedJ` certificate).
  Vary ONLY the step-1 input bit `b1`. Then the post-round paid use answers
  `tt` for `b1 = true` and `leaf` for `b1 = false`.

## Fields that also change under the counterfactual (not field-isolated)

`b1` is A's received bit and the step-1 selection bit, so the following also
change:
- A's choice, and hence A's extended metadata (`gfpy_seed_choice`);
- A's and B's certificates and histories, which contain `b1` entries;
- the S/R selection and the network `N2` and readout `X`, which may differ;
- A's round message, whose derivation is built in `gfptExt cA c'` and may
  differ.

No field-isolated, code-only counterfactual is claimed.

## Obstruction to a full "second formation" (missing bridge)

This round consumes the installed state's capability, receipt and counter,
but it installs NOTHING new. The frozen Signal grammar has one vacant slot,
which is used by step 1. The extension's fresh slot 5 is fixed at
installation by the host-chosen `c'`. A message-selected second
installation would need:
- a second-level checked transport `gfptExt c c'` → `gfptExt c c' ++ [op]`;
- a selection by the received message;
- a repair/realize stage reading it.
None of that exists here. So this is a reciprocal paid exchange round, not
RP2-strong.

## Limits

- No trace or no-call theorem.
- The request domain is encoded proof pairs.
- Verdict values are computed only for the seed with `a1 = b1`.
- `c'` is host-chosen, and the code is host-assembled.
- The counter is self-asserted per lineage; there is no replay protection.
- Costs are existential and repeated checks are unbounded.
- Installation is unmetered.
- No axiom audit.
- All XS, TR, IK, RA, CG, NW and ER limits are carried.

Imports only the compiled ExtState. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushExtState

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Positional facts on extended records -/

abbrev gfpyBody (e : gfpxData) : Tree :=
  .fork (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) (gnpRepeatHistoryCode e.history)

/-- B's allowance field, on `fork EA EB`. -/
def gfpyTokB : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT Tree.sndT)

theorem gfpy_tokB (k : Nat) (e : gfpxData) (EA : Tree) :
    ∃ n, Tree.EvalC gfpyTokB (.fork EA (gfpxCode k e)) (Tree.num k) n := by
  have h1 := r15NetCompose_cost (Tree.gcSnd EA (gfpxCode k e))
    (Tree.gcFst (.fork (gfpxMeta e.choice e.fresh) (Tree.num k)) (gfpyBody e))
  exact ⟨_, r15NetCompose_cost h1 (Tree.gcSnd (gfpxMeta e.choice e.fresh) (Tree.num k))⟩

/-- The STORED capability, fetched from the record's own metadata. -/
theorem gfpy_get_cap (t : Nat) (e : gfpxData) :
    ∃ n, Tree.EvalC gnpSignalGetCapability (gfpxCode t e) (gfpxCap e.choice e.fresh) n := by
  have hm := r15NetCompose_cost (Tree.gcFst (.fork (gfpxMeta e.choice e.fresh) (Tree.num t)) (gfpyBody e))
    (Tree.gcFst (gfpxMeta e.choice e.fresh) (Tree.num t))
  have h1 := Tree.gcSnd (.fork (gtBool e.choice) (gtBool e.fresh))
    (.fork (gtPres (gfptExt e.choice e.fresh)) (.fork (gfptReceipt e.choice e.fresh) (gfpxCap e.choice e.fresh)))
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (gtPres (gfptExt e.choice e.fresh))
    (.fork (gfptReceipt e.choice e.fresh) (gfpxCap e.choice e.fresh)))
  have h3 := r15NetCompose_cost h2 (Tree.gcSnd (gfptReceipt e.choice e.fresh) (gfpxCap e.choice e.fresh))
  exact ⟨_, r15NetCompose_cost hm h3⟩

/-- The stored capability EXECUTED on the record: the fresh-slot pair. -/
theorem gfpy_use_cap (t : Nat) (e : gfpxData) :
    ∃ n, Tree.EvalC gnpSignalUseCapability (gfpxCode t e) (gfptFreshPair e.choice e.fresh) n := by
  obtain ⟨n1, h1⟩ := gfpy_get_cap t e
  obtain ⟨u, hu⟩ := gfpx_cap_exec e.choice e.fresh (gfpxCode t e)
  exact ⟨_, Tree.EvalC.s h1 (gtiI_run (gfpxCode t e)) hu⟩

theorem gfpy_debit_gen {M u B W : Tree} :
    ∃ c, Tree.EvalC gfpxDebit (.fork (.fork (.fork M (.stem u)) B) W) (.fork (.fork M u) B) c := by
  have hD := Tree.gcFst (.fork (.fork M (.stem u)) B) W
  have hH := r15NetCompose_cost hD (Tree.gcFst (.fork M (.stem u)) B)
  have hM := r15NetCompose_cost hH (Tree.gcFst M (.stem u))
  have hT := r15NetCompose_cost hH (Tree.gcSnd M (.stem u))
  have hP := r15NetCompose_cost hT (gfpk_pred u)
  have hB := r15NetCompose_cost hD (Tree.gcSnd (.fork M (.stem u)) B)
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec hM hP) hB⟩

theorem gfpy_debit (k : Nat) (e : gfpxData) (W : Tree) :
    ∃ c, Tree.EvalC gfpxDebit (.fork (gfpxCode (k + 1) e) W) (gfpxCode k e) c := by
  obtain ⟨c, h⟩ := gfpy_debit_gen (M := gfpxMeta e.choice e.fresh) (u := Tree.num k) (B := gfpyBody e) (W := W)
  exact ⟨c, h⟩

/-! ## The round -/

def gfpyMsgA : Tree := gfbComp gnpSignalUseCapability Tree.fstT
def gfpyMsgB : Tree := gfbComp gnpSignalUseCapability Tree.sndT
def gfpyVerdictA : Tree := gfbComp gfpxAnswer (gnpPairPrograms Tree.fstT gfpyMsgB)
def gfpyVerdictB : Tree := gfbComp gfpxAnswer (gnpPairPrograms Tree.sndT gfpyMsgA)
def gfpyEvA : Tree := gnpPairPrograms gfpyVerdictA gfpyMsgB
def gfpyEvB : Tree := gnpPairPrograms gfpyVerdictB gfpyMsgA
def gfpySwap : Tree := gnpPairPrograms Tree.sndT Tree.fstT

def gfpyServe : Tree :=
  gnpPairPrograms (gnpPairPrograms gfpxDebit (gfbComp gfpxDebit gfpySwap)) (gnpPairPrograms gfpyEvA gfpyEvB)

/-- Both admissions, then both positive counters, then serve. -/
def gfpyRound : Tree :=
  gfpcIf (gfbComp gfpxAdmit Tree.fstT)
    (gfpcIf (gfbComp gfpxAdmit Tree.sndT)
      (gfpcIf (gfbComp gfpkPos gfpxTokOf) (gfpcIf (gfbComp gfpkPos gfpyTokB) gfpyServe)))

/-- `er`'s stored receipt on `es`'s capability message. -/
def gfpyVerdict (er es : gfpxData) : Tree :=
  gtBool (check (gfptExt er.choice er.fresh) (gfptFreshJ es.fresh) (gfptFreshD es.choice es.fresh))

/-- Round evidence: (A's verdict, message A received), (B's verdict, message B received). -/
def gfpyEv (ea eb : gfpxData) : Tree :=
  .fork (.fork (gfpyVerdict ea eb) (gfptFreshPair eb.choice eb.fresh))
    (.fork (gfpyVerdict eb ea) (gfptFreshPair ea.choice ea.fresh))

theorem gfpy_serve (ka kb : Nat) (ea eb : gfpxData) :
    ∃ n, Tree.EvalC gfpyServe (.fork (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb))
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) (gfpyEv ea eb)) n := by
  have hfa := Tree.gcFst (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb)
  have hsb := Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb)
  obtain ⟨_, hca⟩ := gfpy_use_cap (ka + 1) ea
  obtain ⟨_, hcb⟩ := gfpy_use_cap (kb + 1) eb
  have hmA := r15NetCompose_cost hfa hca
  have hmB := r15NetCompose_cost hsb hcb
  obtain ⟨_, hansA⟩ := gfpx_answer (ka + 1) ea (gfptFreshJ eb.fresh) (gfptFreshD eb.choice eb.fresh)
  obtain ⟨_, hansB⟩ := gfpx_answer (kb + 1) eb (gfptFreshJ ea.fresh) (gfptFreshD ea.choice ea.fresh)
  have hvA := r15NetCompose_cost (gnpPairPrograms_exec hfa hmB) hansA
  have hvB := r15NetCompose_cost (gnpPairPrograms_exec hsb hmA) hansB
  obtain ⟨_, hdA⟩ := gfpy_debit ka ea (gfpxCode (kb + 1) eb)
  obtain ⟨_, hdB⟩ := gfpy_debit kb eb (gfpxCode (ka + 1) ea)
  have hdB' := r15NetCompose_cost (gnpPairPrograms_exec hsb hfa) hdB
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec hdA hdB')
    (gnpPairPrograms_exec (gnpPairPrograms_exec hvA hmB) (gnpPairPrograms_exec hvB hmA))⟩

theorem gfpy_round_served (ka kb : Nat) (ea eb : gfpxData) (ha : gfpxInvariant ea) (hb : gfpxInvariant eb) :
    ∃ n, Tree.EvalC gfpyRound (.fork (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb))
      (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) (gfpyEv ea eb)) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_ok (ka + 1) ea ha
  obtain ⟨_, hB⟩ := gfpx_admit_ok (kb + 1) eb hb
  have gA := r15NetCompose_cost (Tree.gcFst (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb)) hA
  have gB := r15NetCompose_cost (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode (kb + 1) eb)) hB
  have pA := r15NetCompose_cost (gfpx_tok (ka + 1) ea (gfpxCode (kb + 1) eb)) (gfpk_pos_succ ka)
  obtain ⟨_, tB⟩ := gfpy_tokB (kb + 1) eb (gfpxCode (ka + 1) ea)
  have pB := r15NetCompose_cost tB (gfpk_pos_succ kb)
  obtain ⟨_, hs⟩ := gfpy_serve ka kb ea eb
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass pA (gfpc_if_pass pB hs)))⟩

theorem gfpy_round_zeroA (ea : gfpxData) (ha : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (hb : gfpxInvariant eb) :
    ∃ n, Tree.EvalC gfpyRound (.fork (gfpxCode 0 ea) (gfpxCode kb eb))
      (.stem (.fork (gfpxCode 0 ea) (gfpxCode kb eb))) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_ok 0 ea ha
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb hb
  have gA := r15NetCompose_cost (Tree.gcFst (gfpxCode 0 ea) (gfpxCode kb eb)) hA
  have gB := r15NetCompose_cost (Tree.gcSnd (gfpxCode 0 ea) (gfpxCode kb eb)) hB
  have pA := r15NetCompose_cost (gfpx_tok 0 ea (gfpxCode kb eb)) gfpk_pos_zero
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_refuse pA))⟩

theorem gfpy_round_zeroB (ka : Nat) (ea : gfpxData) (ha : gfpxInvariant ea) (eb : gfpxData)
    (hb : gfpxInvariant eb) :
    ∃ n, Tree.EvalC gfpyRound (.fork (gfpxCode (ka + 1) ea) (gfpxCode 0 eb))
      (.stem (.fork (gfpxCode (ka + 1) ea) (gfpxCode 0 eb))) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_ok (ka + 1) ea ha
  obtain ⟨_, hB⟩ := gfpx_admit_ok 0 eb hb
  have gA := r15NetCompose_cost (Tree.gcFst (gfpxCode (ka + 1) ea) (gfpxCode 0 eb)) hA
  have gB := r15NetCompose_cost (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode 0 eb)) hB
  have pA := r15NetCompose_cost (gfpx_tok (ka + 1) ea (gfpxCode 0 eb)) (gfpk_pos_succ ka)
  obtain ⟨_, tB⟩ := gfpy_tokB 0 eb (gfpxCode (ka + 1) ea)
  have pB := r15NetCompose_cost tB gfpk_pos_zero
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass pA (gfpc_if_refuse pB)))⟩

abbrev gfpyServed (EA EB O : Tree) : Prop :=
  ∃ (ka kb : Nat) (ea eb : gfpxData), EA = gfpxCode (ka + 1) ea ∧ gfpxInvariant ea ∧
    EB = gfpxCode (kb + 1) eb ∧ gfpxInvariant eb ∧
    O = .fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) (gfpyEv ea eb)

abbrev gfpyRefusal (EA EB : Tree) : Prop :=
  ¬ gfpxAdmitted EA ∨ ¬ gfpxAdmitted EB ∨
  (∃ ea : gfpxData, EA = gfpxCode 0 ea ∧ gfpxInvariant ea) ∨
  (∃ eb : gfpxData, EB = gfpxCode 0 eb ∧ gfpxInvariant eb)

/-- ALL-RAW round classification, with the input retained verbatim on refusal. -/
theorem gfpy_round_allraw (EA EB : Tree) :
    ∃ O n, Tree.EvalC gfpyRound (.fork EA EB) O n ∧
      (gfpyServed EA EB O ∨ (O = .stem (.fork EA EB) ∧ gfpyRefusal EA EB)) := by
  obtain ⟨bA, cA, hA, iA⟩ := gfpx_admit_iff EA
  obtain ⟨bB, cB, hB, iB⟩ := gfpx_admit_iff EB
  have gA := r15NetCompose_cost (Tree.gcFst EA EB) hA
  have gB := r15NetCompose_cost (Tree.gcSnd EA EB) hB
  cases bA with
  | false =>
    exact ⟨_, _, gfpc_if_refuse gA, Or.inr ⟨rfl, Or.inl (fun h => absurd (iA.2 h) (by decide))⟩⟩
  | true =>
    cases bB with
    | false =>
      exact ⟨_, _, gfpc_if_pass gA (gfpc_if_refuse gB),
        Or.inr ⟨rfl, Or.inr (Or.inl (fun h => absurd (iB.2 h) (by decide)))⟩⟩
    | true =>
      obtain ⟨ka, ea, rfl, hea⟩ := iA.1 rfl
      obtain ⟨kb, eb, rfl, heb⟩ := iB.1 rfl
      cases ka with
      | zero =>
        have pA := r15NetCompose_cost (gfpx_tok 0 ea (gfpxCode kb eb)) gfpk_pos_zero
        exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_refuse pA)),
          Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨ea, rfl, hea⟩))⟩⟩
      | succ ka =>
        cases kb with
        | zero =>
          have pA := r15NetCompose_cost (gfpx_tok (ka + 1) ea (gfpxCode 0 eb)) (gfpk_pos_succ ka)
          obtain ⟨_, tB⟩ := gfpy_tokB 0 eb (gfpxCode (ka + 1) ea)
          have pB := r15NetCompose_cost tB gfpk_pos_zero
          exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass pA (gfpc_if_refuse pB))),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨eb, rfl, heb⟩))⟩⟩
        | succ kb =>
          obtain ⟨_, hs⟩ := gfpy_round_served ka kb ea eb hea heb
          exact ⟨_, _, hs, Or.inl ⟨ka, kb, ea, eb, rfl, hea, rfl, heb, rfl⟩⟩

theorem gfpy_round_det {I O O' : Tree} {n n' : Nat} (h : Tree.EvalC gfpyRound I O n)
    (h' : Tree.EvalC gfpyRound I O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

/-- An old installed record in the A slot is refused before any dispatch. -/
theorem gfpy_round_old_installed (t : Nat) (s : gnpSignalData) (EB : Tree) :
    ∃ n, Tree.EvalC gfpyRound (.fork (gnpSignalDataCode t s) EB) (.stem (.fork (gnpSignalDataCode t s) EB)) n := by
  obtain ⟨_, hA⟩ := gfpx_admit_old_installed t s
  exact ⟨_, gfpc_if_refuse (r15NetCompose_cost (Tree.gcFst (gnpSignalDataCode t s) EB) hA)⟩

/-- A `.teleNil` extended record in the A slot is refused. -/
theorem gfpy_round_bad (c c' b : Bool) (k : Nat) (EB : Tree) :
    ∃ n, Tree.EvalC gfpyRound (.fork (gfpxCode k (gfpxBad c c' b)) EB)
      (.stem (.fork (gfpxCode k (gfpxBad c c' b)) EB)) n := by
  obtain ⟨_, hA⟩ := gfpx_bad_refused c c' b k
  exact ⟨_, gfpc_if_refuse (r15NetCompose_cost (Tree.gcFst (gfpxCode k (gfpxBad c c' b)) EB) hA)⟩

/-! ## Composition behind the gated first formation -/

/-- On `fork (fork (fork DA DB) T) Q`: install both, run the round, keep `T` and `Q`. -/
def gfpyMid (c' : Bool) : Tree :=
  gnpPairPrograms
    (gfbComp gfpyRound (gnpPairPrograms (gfbComp (gfpxInstall c') gfpqGetA) (gfbComp (gfpxInstall c') gfpqGetB)))
    (gnpPairPrograms (gfbComp Tree.sndT Tree.fstT) Tree.sndT)

def gfpyUseIn : Tree := gnpPairPrograms (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)) (gfbComp Tree.sndT Tree.sndT)

/-- On `fork (fork (fork EA EB) EV) (fork T Q)`: use from `EA` on `Q`; keep `EB`, `EV`, `T`. -/
def gfpyUseStage : Tree :=
  gnpPairPrograms (gfbComp gfpxUse gfpyUseIn)
    (gnpPairPrograms (gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT))
      (gnpPairPrograms (gfbComp Tree.sndT Tree.fstT) (gfbComp Tree.fstT Tree.sndT)))

def gfpyPost : Tree := gfpcIf gfpqShape gfpyUseStage

def gfpyAll (c' : Bool) : Tree := gfbComp (gfpcIf gfpqShape (gfbComp gfpyPost (gfpyMid c'))) gfpqFirst

theorem gfpy_mid {DA DB T Q IA IB RO : Tree} {na nb nr : Nat} (c' : Bool)
    (hia : Tree.EvalC (gfpxInstall c') DA IA na) (hib : Tree.EvalC (gfpxInstall c') DB IB nb)
    (hr : Tree.EvalC gfpyRound (.fork IA IB) RO nr) :
    ∃ n, Tree.EvalC (gfpyMid c') (.fork (.fork (.fork DA DB) T) Q) (.fork RO (.fork T Q)) n := by
  have hJ1 := Tree.gcFst (.fork (.fork DA DB) T) Q
  have hDD := r15NetCompose_cost hJ1 (Tree.gcFst (.fork DA DB) T)
  have hDA := r15NetCompose_cost hDD (Tree.gcFst DA DB)
  have hDB := r15NetCompose_cost hDD (Tree.gcSnd DA DB)
  have hT := r15NetCompose_cost hJ1 (Tree.gcSnd (.fork DA DB) T)
  have hQ := Tree.gcSnd (.fork (.fork DA DB) T) Q
  have hI := gnpPairPrograms_exec (r15NetCompose_cost hDA hia) (r15NetCompose_cost hDB hib)
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost hI hr) (gnpPairPrograms_exec hT hQ)⟩

theorem gfpy_use_stage {EA EB EV T Q U : Tree} {nu : Nat} (hu : Tree.EvalC gfpxUse (.fork EA Q) U nu) :
    ∃ n, Tree.EvalC gfpyUseStage (.fork (.fork (.fork EA EB) EV) (.fork T Q))
      (.fork U (.fork EB (.fork EV T))) n := by
  have hK1 := Tree.gcFst (.fork (.fork EA EB) EV) (.fork T Q)
  have hK2 := Tree.gcSnd (.fork (.fork EA EB) EV) (.fork T Q)
  have hAB := r15NetCompose_cost hK1 (Tree.gcFst (.fork EA EB) EV)
  have hA := r15NetCompose_cost hAB (Tree.gcFst EA EB)
  have hB := r15NetCompose_cost hAB (Tree.gcSnd EA EB)
  have hEV := r15NetCompose_cost hK1 (Tree.gcSnd (.fork EA EB) EV)
  have hQ := r15NetCompose_cost hK2 (Tree.gcSnd T Q)
  have hT := r15NetCompose_cost hK2 (Tree.gcFst T Q)
  have hin := gnpPairPrograms_exec hA hQ
  exact ⟨_, gnpPairPrograms_exec (r15NetCompose_cost hin hu)
    (gnpPairPrograms_exec hB (gnpPairPrograms_exec hEV hT))⟩

theorem gfpy_all_exec {c' : Bool} {Z1 Q R1 G : Tree} {c1 g : Nat} (h1 : Tree.EvalC gfpwGate Z1 R1 c1)
    (hg : Tree.EvalC (gfpcIf gfpqShape (gfbComp gfpyPost (gfpyMid c'))) (.fork R1 Q) G g) :
    ∃ n, Tree.EvalC (gfpyAll c') (.fork Z1 Q) G n :=
  ⟨_, r15NetCompose_cost (gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst Z1 Q) h1) (Tree.gcSnd Z1 Q)) hg⟩

/-- After a step-1 S/R output from valid peers: the composed branch. -/
abbrev gfpyBranch (c' : Bool) (sA sB : gnpSignalData) (m n : Nat) (N2 X Q O : Tree) : Prop :=
  (∃ (ka kb : Nat), m = ka + 1 ∧ n = kb + 1 ∧
    ∃ (U : Tree) (nu : Nat), Tree.EvalC gfpxUse (.fork (gfpxCode ka (gfpxOf sA c')) Q) U nu ∧
      O = .fork U (.fork (gfpxCode kb (gfpxOf sB c'))
        (.fork (gfpyEv (gfpxOf sA c') (gfpxOf sB c')) (.fork N2 X)))) ∨
  ((m = 0 ∨ n = 0) ∧
    O = .stem (.fork (.stem (.fork (gfpxCode m (gfpxOf sA c')) (gfpxCode n (gfpxOf sB c'))))
      (.fork (.fork N2 X) Q)))

/-- ALL-PAIR composed classification over every `Z1` and every encoded
proof-pair request. -/
theorem gfpy_all_allraw (c' : Bool) (Z1 : Tree) (J : Judgement) (d : Deriv) :
    ∃ R1 c1 O n, Tree.EvalC gfpwGate Z1 R1 c1 ∧
      Tree.EvalC (gfpyAll c') (.fork Z1 (r15NetProofPair J d)) O n ∧ gfpqAllOut Z1 R1 ∧
      ((R1 = .stem Z1 ∧ O = .stem (.fork R1 (r15NetProofPair J d))) ∨
       (∃ pA pB a1 b1 rs m n N2 X, gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
          R1 = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X) ∧
          gfpyBranch c' (gfpSessionFinal pA pB a1 b1 rs).1 (gfpSessionFinal pA pB a1 b1 rs).2 m n N2 X
            (r15NetProofPair J d) O)) := by
  obtain ⟨R1, c1, h1, hout⟩ := gfpw_allraw Z1
  rcases gfpq_out_cases hout with hR | ⟨pA, pB, a1, b1, rs, m, n, N2, X, hA, hB, hR, _⟩
  · subst hR
    have hg := gfpc_if_refuse (G := gfbComp gfpyPost (gfpyMid c')) (gfpq_shape_stem Z1 (r15NetProofPair J d))
    obtain ⟨_, hall⟩ := gfpy_all_exec h1 hg
    exact ⟨_, c1, _, _, h1, hall, hout, Or.inl ⟨rfl, rfl⟩⟩
  · subst hR
    obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
    have iA := gfpx_of_invariant _ hfA c'
    have iB := gfpx_of_invariant _ hfB c'
    obtain ⟨_, hia⟩ := gfpx_install_code m _ hfA c'
    obtain ⟨_, hib⟩ := gfpx_install_code n _ hfB c'
    have hsh := gfpq_shape_fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X) (r15NetProofPair J d)
    cases m with
    | zero =>
      obtain ⟨_, hr⟩ := gfpy_round_zeroA _ iA n _ iB
      obtain ⟨_, hmid⟩ := gfpy_mid c' (T := .fork N2 X) (Q := r15NetProofPair J d) hia hib hr
      have hpost := gfpc_if_refuse (G := gfpyUseStage)
        (gfpq_shape_stem (.fork (gfpxCode 0 (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c'))
          (gfpxCode n (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))) (.fork (.fork N2 X) (r15NetProofPair J d)))
      obtain ⟨_, hall⟩ := gfpy_all_exec h1 (gfpc_if_pass hsh (r15NetCompose_cost hmid hpost))
      exact ⟨_, c1, _, _, h1, hall, hout,
        Or.inr ⟨pA, pB, a1, b1, rs, 0, n, N2, X, hA, hB, rfl, Or.inr ⟨Or.inl rfl, rfl⟩⟩⟩
    | succ ka =>
      cases n with
      | zero =>
        obtain ⟨_, hr⟩ := gfpy_round_zeroB ka _ iA _ iB
        obtain ⟨_, hmid⟩ := gfpy_mid c' (T := .fork N2 X) (Q := r15NetProofPair J d) hia hib hr
        have hpost := gfpc_if_refuse (G := gfpyUseStage)
          (gfpq_shape_stem (.fork (gfpxCode (ka + 1) (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c'))
            (gfpxCode 0 (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))) (.fork (.fork N2 X) (r15NetProofPair J d)))
        obtain ⟨_, hall⟩ := gfpy_all_exec h1 (gfpc_if_pass hsh (r15NetCompose_cost hmid hpost))
        exact ⟨_, c1, _, _, h1, hall, hout,
          Or.inr ⟨pA, pB, a1, b1, rs, ka + 1, 0, N2, X, hA, hB, rfl, Or.inr ⟨Or.inr rfl, rfl⟩⟩⟩
      | succ kb =>
        obtain ⟨_, hr⟩ := gfpy_round_served ka kb _ _ iA iB
        obtain ⟨_, hmid⟩ := gfpy_mid c' (T := .fork N2 X) (Q := r15NetProofPair J d) hia hib hr
        obtain ⟨U, nu, hu, _⟩ := gfpx_use_allraw (gfpxCode ka (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c')) J d
        obtain ⟨_, hus⟩ := gfpy_use_stage (EB := gfpxCode kb (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
          (EV := gfpyEv (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
          (T := .fork N2 X) hu
        have hpost := gfpc_if_pass
          (gfpq_shape_fork (.fork (gfpxCode ka (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c'))
            (gfpxCode kb (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c')))
            (gfpyEv (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
            (.fork (.fork N2 X) (r15NetProofPair J d))) hus
        obtain ⟨_, hall⟩ := gfpy_all_exec h1 (gfpc_if_pass hsh (r15NetCompose_cost hmid hpost))
        exact ⟨_, c1, _, _, h1, hall, hout,
          Or.inr ⟨pA, pB, a1, b1, rs, ka + 1, kb + 1, N2, X, hA, hB, rfl,
            Or.inl ⟨ka, kb, rfl, rfl, U, nu, hu, rfl⟩⟩⟩

/-- Funded: exact final output with the derived answer and the counter ledger
`m+1+1 → (install) m+1+1 → (round) m+1 → (use) m` for A, `n+1 → n` for B. -/
theorem gfpy_all_funded (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) (c' : Bool)
    (J : Judgement) (d : Deriv) :
    ∃ N2 X c1 N,
      Tree.EvalC gfpwGate (.fork (gfpFRInput pA pB a1 b1 rs (m + 1 + 1) (n + 1)) (gfpNetCode f0 f1 f2 tn))
        (.fork (gfpFRSession pA pB a1 b1 rs (m + 1 + 1) (n + 1)) (.fork N2 X)) c1 ∧
      gfpqSR f0 f1 f2 tn (gfpLastPair (a1, b1) rs).2 N2 X ∧
      Tree.EvalC (gfpyAll c')
        (.fork (.fork (gfpFRInput pA pB a1 b1 rs (m + 1 + 1) (n + 1)) (gfpNetCode f0 f1 f2 tn))
          (r15NetProofPair J d))
        (.fork (.fork (gtBool (check (gfptExt (gfpSessionFinal pA pB a1 b1 rs).1.choice c') J d))
            (gfpxCode m (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c')))
          (.fork (gfpxCode n (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
            (.fork (gfpyEv (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
              (.fork N2 X)))) N := by
  obtain ⟨N2, X, c1, h1, hsr⟩ := gfpq_first pA pB hA hB a1 b1 rs (m + 1 + 1) (n + 1) f0 f1 f2 tn
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs (m + 1 + 1) (n + 1)
  have iA := gfpx_of_invariant _ hfA c'
  have iB := gfpx_of_invariant _ hfB c'
  obtain ⟨_, hia⟩ := gfpx_install_code (m + 1 + 1) _ hfA c'
  obtain ⟨_, hib⟩ := gfpx_install_code (n + 1) _ hfB c'
  obtain ⟨_, hr⟩ := gfpy_round_served (m + 1) n _ _ iA iB
  obtain ⟨_, hmid⟩ := gfpy_mid c' (T := .fork N2 X) (Q := r15NetProofPair J d) hia hib hr
  obtain ⟨_, hu⟩ := gfpx_use_served m _ iA J d
  obtain ⟨_, hus⟩ := gfpy_use_stage (EB := gfpxCode n (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
    (EV := gfpyEv (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
    (T := .fork N2 X) hu
  have hpost := gfpc_if_pass
    (gfpq_shape_fork (.fork (gfpxCode (m + 1) (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c'))
      (gfpxCode n (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c')))
      (gfpyEv (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).2 c'))
      (.fork (.fork N2 X) (r15NetProofPair J d))) hus
  have hsh := gfpq_shape_fork (gfpFRSession pA pB a1 b1 rs (m + 1 + 1) (n + 1)) (.fork N2 X) (r15NetProofPair J d)
  obtain ⟨N, hall⟩ := gfpy_all_exec h1 (gfpc_if_pass hsh (r15NetCompose_cost hmid hpost))
  exact ⟨N2, X, c1, N, h1, hsr, hall⟩

/-! ## Seed controls and the counterfactual -/

theorem gfpy_seed_choice (a1 b1 c' : Bool) :
    (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).1 c').choice = b1 ∧
    (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).2 c').choice = a1 :=
  ⟨rfl, rfl⟩

/-- A nonempty successful reciprocal round on the actual installed seed
states (`a1 = b1`): both stored receipts accept the other's stored-capability
message. -/
theorem gfpy_seed_round (b1 c' : Bool) (m n : Nat) :
    (∃ N, Tree.EvalC gfpyRound
      (.fork (gfpxCode (m + 1) (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c'))
        (gfpxCode (n + 1) (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c')))
      (.fork (.fork (gfpxCode m (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c'))
          (gfpxCode n (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c')))
        (gfpyEv (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c')
          (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c'))) N) ∧
    gfpyVerdict (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c')
      (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c') = Tree.tt ∧
    gfpyVerdict (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c')
      (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c') = Tree.tt := by
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec _ _ (gnpSignal_peer_seed_valid false)
    (gnpSignal_peer_seed_valid true) b1 b1 [] 0 0
  have hv : gfpyVerdict (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c')
      (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c') = Tree.tt := by
    show gtBool (check (gfptExt b1 c') (gfptFreshJ c') (gfptFreshD b1 c')) = Tree.tt
    rw [(gfpt_fresh_new b1 c').1]
    try rfl
  have hv' : gfpyVerdict (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).2 c')
      (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) b1 b1 []).1 c') = Tree.tt := by
    show gtBool (check (gfptExt b1 c') (gfptFreshJ c') (gfptFreshD b1 c')) = Tree.tt
    rw [(gfpt_fresh_new b1 c').1]
    try rfl
  exact ⟨gfpy_round_served m n _ _ (gfpx_of_invariant _ hfA c') (gfpx_of_invariant _ hfB c'), hv, hv'⟩

/-- The composed tree on seed input, varying only the step-1 bit `b1`: the
post-round paid use of the KEPT private request `true` answers
`decide (b1 = true)`. -/
theorem gfpy_seed_use (a1 b1 c' : Bool) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    ∃ (U R : Tree) (N : Nat), Tree.EvalC (gfpyAll c')
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 [] (m + 1 + 1) (n + 1))
        (gfpNetCode f0 f1 f2 tn)) (gnpSignalPrivatePair true))
      (.fork (.fork (gtBool (decide (b1 = true))) U) R) N := by
  obtain ⟨_, _, _, N, _, _, h⟩ := gfpy_all_funded _ _ (gnpSignal_peer_seed_valid false)
    (gnpSignal_peer_seed_valid true) a1 b1 [] m n f0 f1 f2 tn c' (gnpSignalPrivateJ true) (gnpSignalPrivateD true)
  rw [gfpk_seed_choice, gfpt_private_ext_check] at h
  exact ⟨_, _, N, h⟩

/-- Fixed network, `c'`, allowances, `a1` and paid request; ONLY `b1` varies.
The post-round paid use differs (`tt` versus `leaf`). Other derived fields may
also differ (see the header). -/
theorem gfpy_seed_counterfactual (a1 c' : Bool) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    (∃ (U R : Tree) (N : Nat), Tree.EvalC (gfpyAll c')
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] (m + 1 + 1) (n + 1))
        (gfpNetCode f0 f1 f2 tn)) (gnpSignalPrivatePair true))
      (.fork (.fork Tree.tt U) R) N) ∧
    (∃ (U R : Tree) (N : Nat), Tree.EvalC (gfpyAll c')
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 false [] (m + 1 + 1) (n + 1))
        (gfpNetCode f0 f1 f2 tn)) (gnpSignalPrivatePair true))
      (.fork (.fork .leaf U) R) N) :=
  ⟨gfpy_seed_use a1 true c' m n f0 f1 f2 tn, gfpy_seed_use a1 false c' m n f0 f1 f2 tn⟩

end Gat
end TreeCalculus
