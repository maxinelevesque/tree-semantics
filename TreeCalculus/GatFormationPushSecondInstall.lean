/-
# N5 lane 2: an EXECUTED second-level persistent installation and a SEPARATE paid use (pair level)

This layer targets Second R1's SR1 on Second's pair-level domain. It is not
yet ExtRound's composite. Prefix `gfpi`.

## What is executed (and what is a host-chosen finite table)

**Installer `gfpiInstall`, on `fork (fork EA EB) Q`.** Gates, in order, each
through CertGate's `If`; a refusal returns `stem input` verbatim:
1. `gfpxAdmit EA`.
2. `gfpxAdmit EB`.
3. Second's `gfpsVerdict`: A's stored receipt on B's stored current pair. It
   is retained as a COMPATIBILITY check only. Second R1 SR3 (static, not Lean)
   says it very probably refuses no admitted pair; no discrimination credit is
   claimed.
4. A's counter is at least 1. The installation is paid.

Build (all program parts are executed on the actual input):
- The key `fork (fork (gtBool cA) (gtBool c'A)) (gtBool c'')`. The tags are
  read from A's record. `c''` is read from B's STORED judgement (Second's
  `gfps_sel`); B executes nothing.
- The metadata is looked up in a HOST-CHOSEN FINITE TABLE of 8 accepted trees
  (`gfpiMetaRows`): `gfpiMeta c c' c''`, which carries the second-level
  presentation, the selected stored receipt `gfpiReceipt c c' c''` (an
  `r15NetReceiver`) and the explicit serialized archive label
  `gtPres (gfptExt c c')`.
- The translator is looked up in a second host-chosen finite table of 8
  accepted `r15NetTranslate` trees (`gfpiTrRows`). It is EXECUTED (S
  combinator) on A's actual current pair (`gfpi_run_tr`).
  - Its contract (`r15NetTranslate_total`) needs the SOURCE check, which A's
    admission supplies.
  - Its output is the translated pair `r15NetProofPair (gnpReceivedJ bit)
    (gfpsD2 …)`.
  - Nothing here is generated code. No host `gmD` or `gfpsOf` value is
    substituted for the run; the output equation is DERIVED from the
    translator's run.
- The debited counter: A's numeral, predecessor taken.
- A's ACTUAL history slot.
- The archive: A's ACTUAL replaced current certificate tree.

**Served output:** `fork (fork NEWA EB) Q`, where
`NEWA = gfpiCode ka (gfpsOf ea c'')` (`gfpi_install_served`). EB and Q are
returned untouched.

**New disjoint record family.**
`gfpiCode k e = fork (fork (fork (gfpiMeta …) (num k)) (fork curPair hist)) (gtDeriv archive)`,
with data `gfpsData` (Second's archive contract).
- `gfpiAdmit` is total on raw trees (`gfpi_admit_iff`). It runs:
  - an 8-key metadata table, a numeral, and RawPeer's body recognizer;
  - DerivImage's certificate-image check on the archive slot;
  - CertGate's image walk on the inner record;
  - the native checker on the current pair in the metadata's `gfpsExt2`;
  - the native checker on the archive under the metadata's stored label;
  - PeerGate's labelled history loop.
- `gfpi_install_admitted`: the installer output is admitted.
- Disjointness controls: `gfpi_admit_old_ext` (an extended record is refused
  by the new admission) and `gfpi_old_refuses_new` (a new record is refused
  by the extended admission).

**Separate paid use `gfpiUse`, on `fork D Q`, with B absent.**
- Gates: `gfpiAdmit D`, then counter at least 1.
- It FETCHES the stored receipt from D's metadata and runs it on `Q`
  (`gfpi_answer`). This is the stored `r15NetReceiver` tree, not a host
  `gxCheckT`. Its contract (`r15NetReceiver_total`) covers ENCODED proof pairs
  only, and its value there is `check (gfpsExt2 …) J d`.
- It debits D by 1.
- `gfpi_use_allraw`: every D and every encoded pair.

## Instance relations (`gfpi_install_then_use`, `gfpi_pins`)

In ONE instance, for admitted `ea` at `ka+2` and admitted `eb` passing the
compatibility check:
- the installer returns `gfpiCode (ka+1) (gfpsOf ea eb.bit)`;
- a LATER, separate run of `gfpiUse` on that returned A alone, with request
  `gfpsQ6`, answers `check (gfpsExt2 cA c'A eb.bit) gfpsJ6 gfpsD6` and returns
  `gfpiCode ka …`.

All of the following are pinned in the same instance:
- metadata, selection `c'' = eb.bit` and stored receipt;
- the translator output as the current certificate;
- the archive (the old certificate) and its label `gtPres (gfptExt cA c'A)`;
- the counters `ka+2 → ka+1 → ka`;
- the history.

## Counterfactuals (two INSTALLED branches, each followed by a later use)

- `gfpi_counterfactual_fixedB` (fixed-tag B control).
  - B is `⟨c, c', x, gfpsCanonD x c', []⟩`. Its choice, fresh tag, history
    and counter are FIXED; only `(bit, certificate)` varies.
  - It is admitted for both `x` (`gfpi_fixedB_valid`), but it is NOT
    reachable from a run: its certificate was transported via presentation
    `x` while being stored under tag `c`.
  - Both branches install. The stored metadata differs (`gfpi_meta_ne`), and
    the later use answers `tt` for `x = false` and `leaf` for `x = true`.
- `gfpi_counterfactual_reach`: the same, with B the reachable data image
  `gfpsB pA pB x y c'B` (where `choice = bit = x`; SR4 confound).
- A's record, its counter, Q and the later request are fixed. A and B are
  unbound (B may come from any run).

## Not claimed

- Not reciprocal: B emits nothing, and the source of B's bit is unbound.
- Not a composite. A future composite needs an independent B history field
  and the actual returned states.
- Not RP2.
- The translator and receipt families are host-chosen finite tables.
- Gate 3 is a compatibility check only; its redundancy is not proved here.
- Counters are self-asserted, with no replay protection or authentication.
  Copies of A stay spendable, and B is uncharged.
- All counts are existential; no cost bound.
- The use answers only on encoded proof pairs, and only `gfpsQ6` is
  instantiated.
- No axiom audit. All SR, SC, YR, XS, TR, IK, RA, CG, NW and ER limits are
  carried.

Imports only the compiled Second. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushSecond

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Finite accepted code families (host-chosen tables, not code generation) -/

def gfpiKey (c c' c'' : Bool) : Tree := .fork (.fork (gtBool c) (gtBool c')) (gtBool c'')

/-- The stored second-level receipt. -/
def gfpiReceipt (c c' c'' : Bool) : Tree :=
  r15NetReceiver (gfptExt c c') (gfpsExt2 c c' c'') (gfpsMorph2 c c') (gfpsDs2 c c' c'')

/-- The second-level translator. -/
def gfpiTranslate (c c' c'' : Bool) : Tree :=
  r15NetTranslate (gfptExt c c') (gfpsExt2 c c' c'') (gfpsMorph2 c c') (gfpsDs2 c c' c'')

/-- Metadata: key, second-level presentation, stored receipt, explicit
archive label (the replaced current certificate's presentation). -/
def gfpiMeta (c c' c'' : Bool) : Tree :=
  .fork (gfpiKey c c' c'')
    (.fork (gtPres (gfpsExt2 c c' c'')) (.fork (gfpiReceipt c c' c'') (gtPres (gfptExt c c'))))

def gfpiAll : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

def gfpiMetaKs : List Tree := gfpiAll.map (fun x => gfpiMeta x.1 x.2.1 x.2.2)

def gfpiMetaRows : List (Tree × Tree) :=
  gfpiAll.map (fun x => (gfpiKey x.1 x.2.1 x.2.2, gfpiMeta x.1 x.2.1 x.2.2))

def gfpiTrRows : List (Tree × Tree) :=
  gfpiAll.map (fun x => (gfpiKey x.1 x.2.1 x.2.2, gfpiTranslate x.1 x.2.1 x.2.2))

theorem gfpi_meta_lookup (c c' c'' : Bool) :
    r15NetLookup gfpiMetaRows (gfpiKey c c' c'') = gfpiMeta c c' c'' := by
  cases c <;> cases c' <;> cases c'' <;>
    first | rfl | simp [gfpiMetaRows, gfpiAll, r15NetLookup, gfpiKey, gtBool]

theorem gfpi_tr_lookup (c c' c'' : Bool) :
    r15NetLookup gfpiTrRows (gfpiKey c c' c'') = gfpiTranslate c c' c'' := by
  cases c <;> cases c' <;> cases c'' <;>
    first | rfl | simp [gfpiTrRows, gfpiAll, r15NetLookup, gfpiKey, gtBool]

theorem gfpi_meta_ok (c c' c'' : Bool) : gfprKey gfpiMetaKs (gfpiMeta c c' c'') = true :=
  (gfpr_key_iff _ _).2 (List.mem_map.2 ⟨(c, c', c''),
    by cases c <;> cases c' <;> cases c'' <;> decide, rfl⟩)

theorem gfpi_meta_mem (m : Tree) (h : gfprKey gfpiMetaKs m = true) : ∃ c c' c'', m = gfpiMeta c c' c'' := by
  obtain ⟨x, _, hx⟩ := List.mem_map.1 ((gfpr_key_iff _ _).1 h)
  exact ⟨x.1, x.2.1, x.2.2, hx.symm⟩

theorem gfpi_meta_ne (c c' : Bool) : gfpiMeta c c' false ≠ gfpiMeta c c' true := by
  intro h
  unfold gfpiMeta gfpiKey at h
  have h2 := (Tree.fork.inj (Tree.fork.inj h).1).2
  simp [gtBool] at h2

/-! ## The executed second-level translator -/

theorem gfpi_translate (c c' c'' bit : Bool) (cert : Deriv)
    (hc : check (gfptExt c c') (gnpReceivedJ bit) cert = true) :
    ∃ n, Tree.EvalC (gfpiTranslate c c' c'') (r15NetProofPair (gnpReceivedJ bit) cert)
      (r15NetProofPair (gnpReceivedJ bit) (gfpsD2 c c' c'' bit cert)) n := by
  obtain ⟨n, h⟩ := r15NetTranslate_total (gfptExt c c') (gfpsExt2 c c' c'') (gfpsMorph2 c c')
    (gfpsDs2 c c' c'') (gnpReceivedJ bit) cert hc (gfps_checked2 c c' c'') (gfps_regular2 c c' c'')
  rw [gfps_protected2 c c' bit] at h
  exact ⟨n, h⟩

/-! ## The new record family -/

abbrev gfpiBody (e : gfpsData) : Tree :=
  .fork (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) (gnpRepeatHistoryCode e.history)

def gfpiInner (k : Nat) (e : gfpsData) : Tree :=
  .fork (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) (gfpiBody e)

/-- Serialized second-level record: inner record plus the archived certificate. -/
def gfpiCode (k : Nat) (e : gfpsData) : Tree := .fork (gfpiInner k e) (gtDeriv e.archive)

abbrev gfpiAdmitted (D : Tree) : Prop := ∃ (k : Nat) (e : gfpsData), D = gfpiCode k e ∧ gfpsInvariant e

/-! ## Recognizer -/

def gfpiMetaTab : Tree := r15NetTableCode (gfprTT gfpiMetaKs)
def gfpiHead : Tree := gfprIfFork (gfprAP gfpiMetaTab gfpnIsNum)
def gfpiInnerRec : Tree := gfprIfFork (gfprAP gfpiHead gfprBody)
def gfpiRec : Tree := gfprIfFork (gfprAP gfpiInnerRec gfpeDerivT)

def gfpiHeadOk : Tree → Bool
  | .fork m t => gfprKey gfpiMetaKs m && gfprIsNumB t
  | _ => false

def gfpiInnerOk : Tree → Bool
  | .fork hd bd => gfpiHeadOk hd && gfprBodyOk bd
  | _ => false

theorem gfpi_head_exec (t : Tree) : ∃ c, Tree.EvalC gfpiHead t (gtBool (gfpiHeadOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork m n =>
    obtain ⟨_, hn⟩ := gfpr_isnum_exec n
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfpiMetaKs m) hn
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpi_inner_exec (t : Tree) : ∃ c, Tree.EvalC gfpiInnerRec t (gtBool (gfpiInnerOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a b =>
    obtain ⟨_, ha⟩ := gfpi_head_exec a
    obtain ⟨_, hb⟩ := gfpr_body_exec b
    obtain ⟨_, h⟩ := gfpr_ap ha hb
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpi_rec_exec (R : Tree) :
    ∃ b, (∃ c, Tree.EvalC gfpiRec R (gtBool b) c) ∧
      (b = true ↔ ∃ I A, R = .fork I A ∧ gfpiInnerOk I = true ∧ gfpeIsD A) := by
  cases R with
  | leaf =>
    refine ⟨false, ⟨_, gfpr_if_leaf _⟩, ⟨fun h => absurd h (by decide), ?_⟩⟩
    rintro ⟨_, _, h, _⟩
    cases h
  | stem u =>
    refine ⟨false, ⟨_, gfpr_if_stem _ u⟩, ⟨fun h => absurd h (by decide), ?_⟩⟩
    rintro ⟨_, _, h, _⟩
    cases h
  | fork I A =>
    obtain ⟨_, hI⟩ := gfpi_inner_exec I
    obtain ⟨bA, ⟨_, hA⟩, iA⟩ := gfpe_deriv_exec A
    obtain ⟨_, h⟩ := gfpr_ap hI hA
    refine ⟨_, ⟨_, gfpr_if_fork h⟩, ?_⟩
    constructor
    · intro hb
      rw [Bool.and_eq_true] at hb
      exact ⟨I, A, rfl, hb.1, iA.1 hb.2⟩
    · rintro ⟨I', A', he, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Tree.fork.inj he
      rw [Bool.and_eq_true]
      exact ⟨h1, iA.2 h2⟩

def gfpiEnv (c c' c'' : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) : Tree :=
  .fork (.fork (gfpiMeta c c' c'') (Tree.num t))
    (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode)))

theorem gfpi_env_ok (c c' c'' : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    gfpiInnerOk (gfpiEnv c c' c'' t b D hist) = true := by
  show ((gfprKey gfpiMetaKs (gfpiMeta c c' c'') && gfprIsNumB (Tree.num t)) &&
    (gfprKey gfprJKs (gtJ (gnpReceivedJ b)) && gfprListOk (Tree.encEnv (hist.map gfprEntryCode)))) = true
  rw [gfpi_meta_ok, gfpr_isnumB_num, gfpr_j_ok, gfpr_list_ok_env]
  try rfl

theorem gfpi_inner_sound (R : Tree) (h : gfpiInnerOk R = true) :
    ∃ c c' c'' t b D hist, R = gfpiEnv c c' c'' t b D hist := by
  cases R with
  | leaf => simp [gfpiInnerOk] at h
  | stem u => simp [gfpiInnerOk] at h
  | fork hd bd =>
    cases hd with
    | leaf => simp [gfpiInnerOk, gfpiHeadOk] at h
    | stem u => simp [gfpiInnerOk, gfpiHeadOk] at h
    | fork m n =>
      cases bd with
      | leaf => simp [gfpiInnerOk, gfpiHeadOk, gfprBodyOk] at h
      | stem u => simp [gfpiInnerOk, gfpiHeadOk, gfprBodyOk] at h
      | fork p hl =>
        change ((gfprKey gfpiMetaKs m && gfprIsNumB n) && (gfprPairOk p && gfprListOk hl)) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hm, hn⟩, hp, hlo⟩ := h
        obtain ⟨c, c', c'', rfl⟩ := gfpi_meta_mem m hm
        obtain ⟨t, rfl⟩ := gfpr_isnumB_sound n hn
        obtain ⟨b, D, rfl⟩ := gfpr_pair_sound p hp
        obtain ⟨hist, rfl⟩ := gfpr_list_sound hl hlo
        exact ⟨c, c', c'', t, b, D, hist, rfl⟩

theorem gfpi_env_decode (c c' c'' : Bool) (t : Nat) (b : Bool) (d : Deriv) (hs : List gnpRepeatEvidence)
    (ad : Deriv) :
    gfpiEnv c c' c'' t b (gtDeriv d) (hs.map gfprDecEv) = gfpiInner t ⟨c, c', c'', b, d, ad, hs⟩ := by
  change Tree.fork (Tree.fork (gfpiMeta c c' c'') (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode))) =
    Tree.fork (Tree.fork (gfpiMeta c c' c'') (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (gnpRepeatHistoryCode hs))
  rw [gfpr_hist_decode]

theorem gfpi_inner_ok_code (k : Nat) (e : gfpsData) : gfpiInnerOk (gfpiInner k e) = true := by
  obtain ⟨c, c', c'', b, d, ad, hs⟩ := e
  have h := gfpi_env_ok c c' c'' k b (gtDeriv d) (hs.map gfprDecEv)
  rw [gfpi_env_decode c c' c'' k b d hs ad] at h
  exact h

/-! ## Validity: current pair in `gfpsExt2`, archive under its stored label, history -/

def gfpiGetMeta : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)
def gfpiGetPres : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT gfpiGetMeta)
def gfpiGetLabel : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT (gfbComp Tree.sndT gfpiGetMeta))
def gfpiGetReceipt : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.sndT gfpiGetMeta))
def gfpiCurPair : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT)
def gfpiArchPair : Tree := gnpPairPrograms (gfbComp Tree.fstT gfpiCurPair) Tree.sndT

def gfpiCur : Tree := gfbComp gxCheckT (gnpPairPrograms gfpiGetPres gfpiCurPair)
def gfpiArch : Tree := gfbComp gxCheckT (gnpPairPrograms gfpiGetLabel gfpiArchPair)
def gfpiValid : Tree :=
  gfbComp gfpvAnd (gnpPairPrograms gfpiCur (gfbComp gfpvAnd (gnpPairPrograms gfpiArch (gfbComp gfpvHist Tree.fstT))))

def gfpiValidB (e : gfpsData) : Bool :=
  check (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate &&
    (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive && e.history.all gfpvEvOk)

theorem gfpi_valid_iff (e : gfpsData) : gfpiValidB e = true ↔ gfpsInvariant e := by
  show _ ↔ (check (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate = true ∧
    check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive = true ∧
    ∀ ev ∈ e.history, check (gnpRepeatPres ev.1) (gnpReceivedJ ev.2.1) ev.2.2 = true)
  simp [gfpiValidB, gfpvEvOk, List.all_eq_true]

theorem gfpi_get_meta (k : Nat) (e : gfpsData) :
    ∃ n, Tree.EvalC gfpiGetMeta (gfpiCode k e) (gfpiMeta e.choice e.fresh e.fresh2) n := by
  have h1 := Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)
  have h2 := r15NetCompose_cost h1 (Tree.gcFst (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) (gfpiBody e))
  exact ⟨_, r15NetCompose_cost h2 (Tree.gcFst (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k))⟩

theorem gfpi_cur_pair (k : Nat) (e : gfpsData) :
    ∃ n, Tree.EvalC gfpiCurPair (gfpiCode k e) (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) n := by
  have h1 := Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) (gfpiBody e))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcFst (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) (gnpRepeatHistoryCode e.history))⟩

theorem gfpi_get_receipt (k : Nat) (e : gfpsData) :
    ∃ n, Tree.EvalC gfpiGetReceipt (gfpiCode k e) (gfpiReceipt e.choice e.fresh e.fresh2) n := by
  obtain ⟨_, hM⟩ := gfpi_get_meta k e
  have h1 := r15NetCompose_cost hM (Tree.gcSnd (gfpiKey e.choice e.fresh e.fresh2)
    (.fork (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
      (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh)))))
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
    (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh))))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcFst (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh)))⟩

theorem gfpi_cur (k : Nat) (e : gfpsData) :
    ∃ c, Tree.EvalC gfpiCur (gfpiCode k e)
      (gtBool (check (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate)) c := by
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate
  obtain ⟨_, hM⟩ := gfpi_get_meta k e
  have h1 := r15NetCompose_cost hM (Tree.gcSnd (gfpiKey e.choice e.fresh e.fresh2)
    (.fork (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
      (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh)))))
  have hP := r15NetCompose_cost h1 (Tree.gcFst (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
    (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh))))
  obtain ⟨_, hQ⟩ := gfpi_cur_pair k e
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hP hQ) hm⟩

theorem gfpi_arch (k : Nat) (e : gfpsData) :
    ∃ c, Tree.EvalC gfpiArch (gfpiCode k e)
      (gtBool (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive)) c := by
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive
  obtain ⟨_, hM⟩ := gfpi_get_meta k e
  have h1 := r15NetCompose_cost hM (Tree.gcSnd (gfpiKey e.choice e.fresh e.fresh2)
    (.fork (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
      (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh)))))
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (gtPres (gfpsExt2 e.choice e.fresh e.fresh2))
    (.fork (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh))))
  have hL := r15NetCompose_cost h2
    (Tree.gcSnd (gfpiReceipt e.choice e.fresh e.fresh2) (gtPres (gfptExt e.choice e.fresh)))
  obtain ⟨_, hQ⟩ := gfpi_cur_pair k e
  have hJ := r15NetCompose_cost hQ (Tree.gcFst (gtJ (gnpReceivedJ e.bit)) (gtDeriv e.certificate))
  have hA := Tree.gcSnd (gfpiInner k e) (gtDeriv e.archive)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hL (gnpPairPrograms_exec hJ hA)) hm⟩

theorem gfpi_hist (k : Nat) (e : gfpsData) :
    ∃ c, Tree.EvalC (gfbComp gfpvHist Tree.fstT) (gfpiCode k e) (gtBool (e.history.all gfpvEvOk)) c := by
  obtain ⟨k', hk⟩ := gfpv_hist_session e.history true
  have hl := gfp_loop_exec hk
  have hx : Tree.EvalC (gnpPairPrograms (.fork .leaf Tree.tt) (gfbComp Tree.sndT Tree.sndT))
      (gfpiInner k e) (.fork Tree.tt (gnpRepeatHistoryCode e.history)) (1 + (6 + 6 + 2) + 5) :=
    gnpPairPrograms_exec (Tree.EvalC.k Tree.tt _) (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))
  exact ⟨_, r15NetCompose_cost (Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)) (r15NetCompose_cost hx hl)⟩

theorem gfpi_valid_exec (k : Nat) (e : gfpsData) :
    ∃ c, Tree.EvalC gfpiValid (gfpiCode k e) (gtBool (gfpiValidB e)) c := by
  obtain ⟨_, h1⟩ := gfpi_cur k e
  obtain ⟨_, h2⟩ := gfpi_arch k e
  obtain ⟨_, h3⟩ := gfpi_hist k e
  obtain ⟨_, a1⟩ := gfpv_and (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive)
    (e.history.all gfpvEvOk)
  obtain ⟨_, a2⟩ := gfpv_and (check (gfpsExt2 e.choice e.fresh e.fresh2) (gnpReceivedJ e.bit) e.certificate)
    (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.archive && e.history.all gfpvEvOk)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec h1
    (r15NetCompose_cost (gnpPairPrograms_exec h2 h3) a1)) a2⟩

/-! ## Admission, all-raw for the new family -/

def gfpiAdmit : Tree := gfpkThen gfpiRec (gfpkThen (gfbComp gfpcPeerC Tree.fstT) gfpiValid)

theorem gfpi_admit_code (k : Nat) (e : gfpsData) :
    ∃ c, Tree.EvalC gfpiAdmit (gfpiCode k e) (gtBool (gfpiValidB e)) c := by
  obtain ⟨b, ⟨c1, h1⟩, i1⟩ := gfpi_rec_exec (gfpiCode k e)
  have hb : b = true := i1.2 ⟨gfpiInner k e, gtDeriv e.archive, rfl, gfpi_inner_ok_code k e, ⟨e.archive, rfl⟩⟩
  subst hb
  obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) e.bit
    (gtDeriv e.certificate) (e.history.map gfprDecEv)
  have hp : bp = true := hi.2 (gfpc_certs_code e.certificate e.history)
  rw [hp, gfpr_hist_decode] at h2
  have h2' := r15NetCompose_cost (Tree.gcFst (gfpiInner k e) (gtDeriv e.archive)) h2
  obtain ⟨c3, h3⟩ := gfpi_valid_exec k e
  exact ⟨_, gfpk_then_pass h1 (gfpk_then_pass h2' h3)⟩

theorem gfpi_admit_exec (D : Tree) :
    ∃ b c, Tree.EvalC gfpiAdmit D (gtBool b) c ∧ (b = true → gfpiAdmitted D) := by
  obtain ⟨br, ⟨c1, h1⟩, i1⟩ := gfpi_rec_exec D
  cases br with
  | false => exact ⟨false, _, gfpk_then_refuse h1, fun h => absurd h (by decide)⟩
  | true =>
    obtain ⟨I, A, rfl, hI, ⟨ad, rfl⟩⟩ := i1.1 rfl
    obtain ⟨ch, cf, cf2, t, bj, Dc, hist, rfl⟩ := gfpi_inner_sound I hI
    obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gfpiMeta ch cf cf2) (Tree.num t)) bj Dc hist
    have h2' := r15NetCompose_cost (Tree.gcFst (gfpiEnv ch cf cf2 t bj Dc hist) (gtDeriv ad)) h2
    cases bp with
    | false => exact ⟨false, _, gfpk_then_pass h1 (gfpk_then_refuse h2'), fun h => absurd h (by decide)⟩
    | true =>
      obtain ⟨d, hs, rfl, rfl⟩ := gfpc_certs_decode Dc hist (hi.1 rfl)
      obtain ⟨c3, h3⟩ := gfpi_valid_exec t ⟨ch, cf, cf2, bj, d, ad, hs⟩
      rw [gfpi_env_decode ch cf cf2 t bj d hs ad] at h1 h2' ⊢
      exact ⟨gfpiValidB ⟨ch, cf, cf2, bj, d, ad, hs⟩, _, gfpk_then_pass h1 (gfpk_then_pass h2' h3),
        fun h => ⟨t, ⟨ch, cf, cf2, bj, d, ad, hs⟩, rfl, (gfpi_valid_iff _).1 h⟩⟩

/-- ALL-RAW CLASSIFICATION of second-level admission. -/
theorem gfpi_admit_iff (D : Tree) :
    ∃ b c, Tree.EvalC gfpiAdmit D (gtBool b) c ∧ (b = true ↔ gfpiAdmitted D) := by
  obtain ⟨b, c, h, hs⟩ := gfpi_admit_exec D
  refine ⟨b, c, h, hs, ?_⟩
  rintro ⟨k, e, rfl, hinv⟩
  obtain ⟨c', h'⟩ := gfpi_admit_code k e
  rw [(gfpi_valid_iff e).2 hinv] at h'
  exact gfp_gtBool_injective b true (Tree.EvalC.det h h').1

theorem gfpi_admit_ok (k : Nat) (e : gfpsData) (h : gfpsInvariant e) :
    ∃ c, Tree.EvalC gfpiAdmit (gfpiCode k e) Tree.tt c := by
  obtain ⟨c, hc⟩ := gfpi_admit_code k e
  rw [(gfpi_valid_iff e).2 h] at hc
  exact ⟨c, hc⟩

/-! ## Disjointness controls -/

theorem gfpi_head_old (c c' : Bool) : gfpiHeadOk (gfpxMeta c c') = false := by
  unfold gfpxMeta
  simp only [gfpiHeadOk, gfprIsNumB, Bool.and_false]

/-- An extended (first-level) record is refused by the new admission. -/
theorem gfpi_admit_old_ext (k : Nat) (e : gfpxData) :
    ∃ n, Tree.EvalC gfpiAdmit (gfpxCode k e) .leaf n := by
  obtain ⟨b, ⟨c1, h1⟩, i1⟩ := gfpi_rec_exec (gfpxCode k e)
  cases b with
  | false => exact ⟨_, gfpk_then_refuse h1⟩
  | true =>
    exfalso
    obtain ⟨I, A, he, hI, _⟩ := i1.1 rfl
    unfold gfpxCode at he
    have hI' := (Tree.fork.inj he).1
    subst hI'
    have h0 : gfpiInnerOk (.fork (gfpxMeta e.choice e.fresh) (Tree.num k)) = false := by
      show (gfpiHeadOk (gfpxMeta e.choice e.fresh) && gfprBodyOk (Tree.num k)) = false
      rw [gfpi_head_old, Bool.false_and]
    rw [h0] at hI
    cases hI

/-- A new record is refused by the first-level extended admission. -/
theorem gfpi_old_refuses_new (k : Nat) (e : gfpsData) :
    ∃ n, Tree.EvalC gfpxAdmit (gfpiCode k e) .leaf n := by
  obtain ⟨b, c, h, hiff⟩ := gfpx_admit_iff (gfpiCode k e)
  cases b with
  | false => exact ⟨c, h⟩
  | true =>
    exfalso
    obtain ⟨k', e', he, _⟩ := hiff.1 rfl
    unfold gfpiCode gfpiInner gfpiMeta gfpiKey gfpxCode gfpxMeta at he
    have h1 := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).1).1).1).1
    cases hc : e'.choice <;> simp [hc, gtBool] at h1

/-! ## The executed installer -/

def gfpiKeyP : Tree := gnpPairPrograms gfpsTagA gfpsSel
def gfpiSelMeta : Tree := gfbComp (r15NetTableCode gfpiMetaRows) gfpiKeyP
def gfpiTrSelP : Tree := gfbComp (r15NetTableCode gfpiTrRows) gfpiKeyP
def gfpiPairA : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT gfpsEA)
def gfpiHistA : Tree := gfbComp Tree.sndT (gfbComp Tree.sndT gfpsEA)
def gfpiOldCert : Tree := gfbComp Tree.sndT gfpiPairA
def gfpiPredTok : Tree := gfbComp gfpkPred (gfbComp gfpxTokOf Tree.fstT)

/-- The selected translator EXECUTED on A's actual current pair. -/
def gfpiRunTr : Tree := .fork (.stem gfpiTrSelP) gfpiPairA

def gfpiNewInner : Tree :=
  gnpPairPrograms (gnpPairPrograms gfpiSelMeta gfpiPredTok) (gnpPairPrograms gfpiRunTr gfpiHistA)
def gfpiNewA : Tree := gnpPairPrograms gfpiNewInner gfpiOldCert
def gfpiBuild : Tree := gnpPairPrograms (gnpPairPrograms gfpiNewA gfpsEB) Tree.sndT

def gfpiInstall : Tree :=
  gfpcIf (gfbComp gfpxAdmit gfpsEA)
    (gfpcIf (gfbComp gfpxAdmit gfpsEB)
      (gfpcIf gfpsVerdict (gfpcIf (gfbComp gfpkPos (gfbComp gfpxTokOf Tree.fstT)) gfpiBuild)))

theorem gfpi_key (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiKeyP (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gfpiKey ea.choice ea.fresh eb.bit) n := by
  obtain ⟨_, h1⟩ := gfps_tagA ka ea (gfpxCode kb eb) Q
  obtain ⟨_, h2⟩ := gfps_sel (gfpxCode ka ea) Q kb eb
  exact ⟨_, gnpPairPrograms_exec h1 h2⟩

theorem gfpi_sel_meta (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiSelMeta (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gfpiMeta ea.choice ea.fresh eb.bit) n := by
  obtain ⟨_, hk⟩ := gfpi_key ka ea kb eb Q
  have ht := r15NetTable_evalC gfpiMetaRows (gfpiKey ea.choice ea.fresh eb.bit)
  rw [gfpi_meta_lookup] at ht
  exact ⟨_, r15NetCompose_cost hk ht⟩

theorem gfpi_sel_tr (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiTrSelP (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (gfpiTranslate ea.choice ea.fresh eb.bit) n := by
  obtain ⟨_, hk⟩ := gfpi_key ka ea kb eb Q
  have ht := r15NetTable_evalC gfpiTrRows (gfpiKey ea.choice ea.fresh eb.bit)
  rw [gfpi_tr_lookup] at ht
  exact ⟨_, r15NetCompose_cost hk ht⟩

theorem gfpi_pairA (ka : Nat) (ea : gfpxData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpiPairA (.fork (.fork (gfpxCode ka ea) EB) Q)
      (r15NetProofPair (gnpReceivedJ ea.bit) ea.certificate) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode ka ea) EB) Q) (Tree.gcFst (gfpxCode ka ea) EB)
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (.fork (gfpxMeta ea.choice ea.fresh) (Tree.num ka)) (gfpyBody ea))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcFst (r15NetProofPair (gnpReceivedJ ea.bit) ea.certificate) (gnpRepeatHistoryCode ea.history))⟩

theorem gfpi_histA (ka : Nat) (ea : gfpxData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpiHistA (.fork (.fork (gfpxCode ka ea) EB) Q) (gnpRepeatHistoryCode ea.history) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode ka ea) EB) Q) (Tree.gcFst (gfpxCode ka ea) EB)
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (.fork (gfpxMeta ea.choice ea.fresh) (Tree.num ka)) (gfpyBody ea))
  exact ⟨_, r15NetCompose_cost h2
    (Tree.gcSnd (r15NetProofPair (gnpReceivedJ ea.bit) ea.certificate) (gnpRepeatHistoryCode ea.history))⟩

theorem gfpi_oldcert (ka : Nat) (ea : gfpxData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpiOldCert (.fork (.fork (gfpxCode ka ea) EB) Q) (gtDeriv ea.certificate) n := by
  obtain ⟨_, h⟩ := gfpi_pairA ka ea EB Q
  exact ⟨_, r15NetCompose_cost h (Tree.gcSnd (gtJ (gnpReceivedJ ea.bit)) (gtDeriv ea.certificate))⟩

theorem gfpi_predtok (ka : Nat) (ea : gfpxData) (EB Q : Tree) :
    ∃ n, Tree.EvalC gfpiPredTok (.fork (.fork (gfpxCode (ka + 1) ea) EB) Q) (Tree.num ka) n := by
  have h1 := r15NetCompose_cost (Tree.gcFst (.fork (gfpxCode (ka + 1) ea) EB) Q) (gfpx_tok (ka + 1) ea EB)
  exact ⟨_, r15NetCompose_cost h1 (gfpk_pred (Tree.num ka))⟩

theorem gfpi_run_tr (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiRunTr (.fork (.fork (gfpxCode ka ea) (gfpxCode kb eb)) Q)
      (r15NetProofPair (gnpReceivedJ ea.bit) (gfpsD2 ea.choice ea.fresh eb.bit ea.bit ea.certificate)) n := by
  obtain ⟨_, hT⟩ := gfpi_sel_tr ka ea kb eb Q
  obtain ⟨_, hP⟩ := gfpi_pairA ka ea (gfpxCode kb eb) Q
  obtain ⟨_, hX⟩ := gfpi_translate ea.choice ea.fresh eb.bit ea.bit ea.certificate hea.1
  exact ⟨_, Tree.EvalC.s hT hP hX⟩

theorem gfpi_build (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiBuild (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode ka (gfpsOf ea eb.bit)) (gfpxCode kb eb)) Q) n := by
  obtain ⟨_, hM⟩ := gfpi_sel_meta (ka + 1) ea kb eb Q
  obtain ⟨_, hT⟩ := gfpi_predtok ka ea (gfpxCode kb eb) Q
  obtain ⟨_, hR⟩ := gfpi_run_tr (ka + 1) ea hea kb eb Q
  obtain ⟨_, hH⟩ := gfpi_histA (ka + 1) ea (gfpxCode kb eb) Q
  obtain ⟨_, hO⟩ := gfpi_oldcert (ka + 1) ea (gfpxCode kb eb) Q
  have hI1 := Tree.gcFst (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  have hQ := Tree.gcSnd (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec (gnpPairPrograms_exec
    (gnpPairPrograms_exec (gnpPairPrograms_exec hM hT) (gnpPairPrograms_exec hR hH)) hO) hEB) hQ⟩

/-- Installed: the second-level record at the debited counter, B and Q untouched. -/
theorem gfpi_install_served (ka kb : Nat) (ea eb : gfpxData) (hea : gfpxInvariant ea) (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode ka (gfpsOf ea eb.bit)) (gfpxCode kb eb)) Q) n := by
  have hI1 := Tree.gcFst (.fork (gfpxCode (ka + 1) ea) (gfpxCode kb eb)) Q
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode (ka + 1) ea) (gfpxCode kb eb))
  obtain ⟨_, hA⟩ := gfpx_admit_ok (ka + 1) ea hea
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb heb
  have gA := r15NetCompose_cost hEA hA
  have gB := r15NetCompose_cost hEB hB
  obtain ⟨_, hver⟩ := gfps_verdict (ka + 1) ea kb eb Q
  rw [hv] at hver
  have pT := r15NetCompose_cost hI1 (gfpx_tok (ka + 1) ea (gfpxCode kb eb))
  have pA := r15NetCompose_cost pT (gfpk_pos_succ ka)
  obtain ⟨_, hb⟩ := gfpi_build ka ea hea kb eb Q
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass hver (gfpc_if_pass pA hb)))⟩

/-- The installer output is admitted by the new admission. -/
theorem gfpi_install_admitted (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (c'' : Bool) :
    ∃ n, Tree.EvalC gfpiAdmit (gfpiCode ka (gfpsOf ea c'')) Tree.tt n :=
  gfpi_admit_ok ka _ (gfps_of_invariant ea hea c'')

/-- Same-instance field relations of the installed record. -/
theorem gfpi_pins (ea : gfpxData) (c'' : Bool) :
    (gfpsOf ea c'').choice = ea.choice ∧ (gfpsOf ea c'').fresh = ea.fresh ∧ (gfpsOf ea c'').fresh2 = c'' ∧
    (gfpsOf ea c'').bit = ea.bit ∧
    (gfpsOf ea c'').certificate = gfpsD2 ea.choice ea.fresh c'' ea.bit ea.certificate ∧
    (gfpsOf ea c'').archive = ea.certificate ∧ (gfpsOf ea c'').history = ea.history :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev gfpiInstalled (EA EB Q O : Tree) : Prop :=
  ∃ (ka : Nat) (ea : gfpxData) (kb : Nat) (eb : gfpxData),
    EA = gfpxCode (ka + 1) ea ∧ gfpxInvariant ea ∧ EB = gfpxCode kb eb ∧ gfpxInvariant eb ∧
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true ∧
    O = .fork (.fork (gfpiCode ka (gfpsOf ea eb.bit)) (gfpxCode kb eb)) Q

/-- ALL-RAW installer classification (every `EA`, `EB`, `Q`), first failing gate. -/
theorem gfpi_install_allraw (EA EB Q : Tree) :
    ∃ O n, Tree.EvalC gfpiInstall (.fork (.fork EA EB) Q) O n ∧
      (gfpiInstalled EA EB Q O ∨ (O = .stem (.fork (.fork EA EB) Q) ∧ gfpsRefused EA EB)) := by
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
      obtain ⟨_, hver⟩ := gfps_verdict ka ea kb eb Q
      have hcase : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> decide
      rcases hcase (check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate) with hv | hv
      · rw [hv] at hver
        cases ka with
        | zero =>
          have pA := r15NetCompose_cost (r15NetCompose_cost hI1 (gfpx_tok 0 ea (gfpxCode kb eb))) gfpk_pos_zero
          exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_pass hver (gfpc_if_refuse pA))),
            Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨ea, kb, eb, rfl, hea, rfl, heb, hv⟩))⟩⟩
        | succ ka =>
          obtain ⟨_, hs⟩ := gfpi_install_served ka kb ea eb hea heb hv Q
          exact ⟨_, _, hs, Or.inl ⟨ka, ea, kb, eb, rfl, hea, rfl, heb, hv, rfl⟩⟩
      · rw [hv] at hver
        exact ⟨_, _, gfpc_if_pass gA (gfpc_if_pass gB (gfpc_if_refuse hver)),
          Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨ka, ea, kb, eb, rfl, hea, rfl, heb, hv⟩))⟩⟩

theorem gfpi_install_det {I O O' : Tree} {n n' : Nat} (h : Tree.EvalC gfpiInstall I O n)
    (h' : Tree.EvalC gfpiInstall I O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

/-- Shortage: A at 0 is refused with the input retained. -/
theorem gfpi_install_zero (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q)
      (.stem (.fork (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q)) n := by
  have hI1 := Tree.gcFst (.fork (gfpxCode 0 ea) (gfpxCode kb eb)) Q
  have hEA := r15NetCompose_cost hI1 (Tree.gcFst (gfpxCode 0 ea) (gfpxCode kb eb))
  have hEB := r15NetCompose_cost hI1 (Tree.gcSnd (gfpxCode 0 ea) (gfpxCode kb eb))
  obtain ⟨_, hA⟩ := gfpx_admit_ok 0 ea hea
  obtain ⟨_, hB⟩ := gfpx_admit_ok kb eb heb
  obtain ⟨_, hver⟩ := gfps_verdict 0 ea kb eb Q
  rw [hv] at hver
  have pA := r15NetCompose_cost (r15NetCompose_cost hI1 (gfpx_tok 0 ea (gfpxCode kb eb))) gfpk_pos_zero
  exact ⟨_, gfpc_if_pass (r15NetCompose_cost hEA hA) (gfpc_if_pass (r15NetCompose_cost hEB hB)
    (gfpc_if_pass hver (gfpc_if_refuse pA)))⟩

/-! ## The separate paid use from the returned A alone (B absent) -/

def gfpiTokOf : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT))

/-- FETCHES the stored receipt from D and runs it on the request. -/
def gfpiAnswer : Tree := .fork (.stem (gfbComp gfpiGetReceipt Tree.fstT)) Tree.sndT

def gfpiDebit : Tree :=
  gnpPairPrograms
    (gnpPairPrograms
      (gnpPairPrograms (gfbComp Tree.fstT (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)))
        (gfbComp gfpkPred gfpiTokOf))
      (gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)))
    (gfbComp Tree.sndT Tree.fstT)

def gfpiServe : Tree := gnpPairPrograms gfpiAnswer gfpiDebit

def gfpiUse : Tree := gfpcIf (gfbComp gfpiAdmit Tree.fstT) (gfpcIf (gfbComp gfpkPos gfpiTokOf) gfpiServe)

theorem gfpi_tok (k : Nat) (e : gfpsData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiTokOf (.fork (gfpiCode k e) Q) (Tree.num k) n := by
  have h1 := Tree.gcFst (gfpiCode k e) Q
  have h2 := r15NetCompose_cost h1 (Tree.gcFst (gfpiInner k e) (gtDeriv e.archive))
  have h3 := r15NetCompose_cost h2 (Tree.gcFst (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k)) (gfpiBody e))
  exact ⟨_, r15NetCompose_cost h3 (Tree.gcSnd (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num k))⟩

theorem gfpi_answer (k : Nat) (e : gfpsData) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpiAnswer (.fork (gfpiCode k e) (r15NetProofPair J d))
      (gtBool (check (gfpsExt2 e.choice e.fresh e.fresh2) J d)) n := by
  obtain ⟨v, hv⟩ := r15NetReceiver_total (gfptExt e.choice e.fresh) (gfpsExt2 e.choice e.fresh e.fresh2)
    (gfpsMorph2 e.choice e.fresh) (gfpsDs2 e.choice e.fresh e.fresh2) J d
  obtain ⟨_, hR⟩ := gfpi_get_receipt k e
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost (Tree.gcFst (gfpiCode k e) (r15NetProofPair J d)) hR)
    (Tree.gcSnd (gfpiCode k e) (r15NetProofPair J d)) hv⟩

theorem gfpi_debit (k : Nat) (e : gfpsData) (Q : Tree) :
    ∃ n, Tree.EvalC gfpiDebit (.fork (gfpiCode (k + 1) e) Q) (gfpiCode k e) n := by
  have hD := Tree.gcFst (gfpiCode (k + 1) e) Q
  have hI := r15NetCompose_cost hD (Tree.gcFst (gfpiInner (k + 1) e) (gtDeriv e.archive))
  have hH := r15NetCompose_cost hI
    (Tree.gcFst (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num (k + 1))) (gfpiBody e))
  have hM := r15NetCompose_cost hH (Tree.gcFst (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num (k + 1)))
  have hT := r15NetCompose_cost (r15NetCompose_cost hH
    (Tree.gcSnd (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num (k + 1)))) (gfpk_pred (Tree.num k))
  have hB := r15NetCompose_cost hI
    (Tree.gcSnd (.fork (gfpiMeta e.choice e.fresh e.fresh2) (Tree.num (k + 1))) (gfpiBody e))
  have hA := r15NetCompose_cost hD (Tree.gcSnd (gfpiInner (k + 1) e) (gtDeriv e.archive))
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec (gnpPairPrograms_exec hM hT) hB) hA⟩

theorem gfpi_use_served (k : Nat) (e : gfpsData) (he : gfpsInvariant e) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (k + 1) e) (r15NetProofPair J d))
      (.fork (gtBool (check (gfpsExt2 e.choice e.fresh e.fresh2) J d)) (gfpiCode k e)) n := by
  obtain ⟨_, hA⟩ := gfpi_admit_ok (k + 1) e he
  have gA := r15NetCompose_cost (Tree.gcFst (gfpiCode (k + 1) e) (r15NetProofPair J d)) hA
  obtain ⟨_, hT⟩ := gfpi_tok (k + 1) e (r15NetProofPair J d)
  have pA := r15NetCompose_cost hT (gfpk_pos_succ k)
  obtain ⟨_, hAns⟩ := gfpi_answer (k + 1) e J d
  obtain ⟨_, hDb⟩ := gfpi_debit k e (r15NetProofPair J d)
  exact ⟨_, gfpc_if_pass gA (gfpc_if_pass pA (gnpPairPrograms_exec hAns hDb))⟩

/-- ALL-RAW use classification: every `D`, every encoded pair. -/
theorem gfpi_use_allraw (D : Tree) (J : Judgement) (d : Deriv) :
    ∃ O n, Tree.EvalC gfpiUse (.fork D (r15NetProofPair J d)) O n ∧
      ((∃ (k : Nat) (e : gfpsData), D = gfpiCode (k + 1) e ∧ gfpsInvariant e ∧
          O = .fork (gtBool (check (gfpsExt2 e.choice e.fresh e.fresh2) J d)) (gfpiCode k e)) ∨
       (O = .stem (.fork D (r15NetProofPair J d)) ∧
          (¬ gfpiAdmitted D ∨ ∃ e : gfpsData, D = gfpiCode 0 e ∧ gfpsInvariant e))) := by
  obtain ⟨b, c, h, hiff⟩ := gfpi_admit_iff D
  have g := r15NetCompose_cost (Tree.gcFst D (r15NetProofPair J d)) h
  cases b with
  | false =>
    exact ⟨_, _, gfpc_if_refuse g, Or.inr ⟨rfl, Or.inl (fun hadm => absurd (hiff.2 hadm) (by decide))⟩⟩
  | true =>
    obtain ⟨k, e, rfl, he⟩ := hiff.1 rfl
    cases k with
    | zero =>
      obtain ⟨_, hT⟩ := gfpi_tok 0 e (r15NetProofPair J d)
      exact ⟨_, _, gfpc_if_pass g (gfpc_if_refuse (r15NetCompose_cost hT gfpk_pos_zero)),
        Or.inr ⟨rfl, Or.inr ⟨e, rfl, he⟩⟩⟩
    | succ k =>
      obtain ⟨_, hs⟩ := gfpi_use_served k e he J d
      exact ⟨_, _, hs, Or.inl ⟨k, e, rfl, he, rfl⟩⟩

theorem gfpi_use_det {I O O' : Tree} {n n' : Nat} (h : Tree.EvalC gfpiUse I O n)
    (h' : Tree.EvalC gfpiUse I O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

/-! ## One instance: installation, then a later separate use -/

theorem gfpi_install_then_use (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (kb : Nat) (eb : gfpxData)
    (heb : gfpxInvariant eb)
    (hv : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ eb.bit) eb.certificate = true) (Q : Tree) :
    (∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1 + 1) ea) (gfpxCode kb eb)) Q)
      (.fork (.fork (gfpiCode (ka + 1) (gfpsOf ea eb.bit)) (gfpxCode kb eb)) Q) n) ∧
    (∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea eb.bit)) gfpsQ6)
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh eb.bit) gfpsJ6 gfpsD6))
        (gfpiCode ka (gfpsOf ea eb.bit))) n) :=
  ⟨gfpi_install_served (ka + 1) kb ea eb hea heb hv Q,
    gfpi_use_served ka (gfpsOf ea eb.bit) (gfps_of_invariant ea hea eb.bit) gfpsJ6 gfpsD6⟩

/-! ## Counterfactuals: two installed branches, each followed by a later use -/

/-- Fixed-tag B control: choice, fresh tag, history and counter fixed; only
`(bit, certificate)` varies. Admitted, NOT reachable from a run. -/
abbrev gfpiFixedB (c c' x : Bool) : gfpxData := ⟨c, c', x, gfpsCanonD x c', []⟩

theorem gfpi_fixedB_valid (c c' x : Bool) : gfpxInvariant (gfpiFixedB c c' x) :=
  ⟨gfps_cert_cross c c' x c', fun ev hev => by cases hev⟩

theorem gfpi_counterfactual_fixedB (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (c c' : Bool)
    (kb : Nat) (Q : Tree) :
    (∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1 + 1) ea) (gfpxCode kb (gfpiFixedB c c' false))) Q)
      (.fork (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) (gfpxCode kb (gfpiFixedB c c' false))) Q) n) ∧
    (∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) gfpsQ6)
      (.fork Tree.tt (gfpiCode ka (gfpsOf ea false))) n) ∧
    (∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1 + 1) ea) (gfpxCode kb (gfpiFixedB c c' true))) Q)
      (.fork (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) (gfpxCode kb (gfpiFixedB c c' true))) Q) n) ∧
    (∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) gfpsQ6)
      (.fork .leaf (gfpiCode ka (gfpsOf ea true))) n) ∧
    gfpiMeta ea.choice ea.fresh false ≠ gfpiMeta ea.choice ea.fresh true := by
  obtain ⟨⟨n0, i0⟩, ⟨m0, u0⟩⟩ := gfpi_install_then_use ka ea hea kb (gfpiFixedB c c' false)
    (gfpi_fixedB_valid c c' false) (gfps_cert_cross ea.choice ea.fresh false c') Q
  obtain ⟨⟨n1, i1⟩, ⟨m1, u1⟩⟩ := gfpi_install_then_use ka ea hea kb (gfpiFixedB c c' true)
    (gfpi_fixedB_valid c c' true) (gfps_cert_cross ea.choice ea.fresh true c') Q
  have u0' : Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) gfpsQ6)
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh false) gfpsJ6 gfpsD6))
        (gfpiCode ka (gfpsOf ea false))) m0 := u0
  have u1' : Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) gfpsQ6)
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh true) gfpsJ6 gfpsD6))
        (gfpiCode ka (gfpsOf ea true))) m1 := u1
  rw [gfps_op6_nullary] at u0'
  rw [gfps_op6_unary] at u1'
  exact ⟨⟨n0, i0⟩, ⟨m0, u0'⟩, ⟨n1, i1⟩, ⟨m1, u1'⟩, gfpi_meta_ne ea.choice ea.fresh⟩

/-- The same with B the reachable data image (`choice = bit = x`; SR4 confound). -/
theorem gfpi_counterfactual_reach (ka : Nat) (ea : gfpxData) (hea : gfpxInvariant ea)
    (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB) (y c'B : Bool)
    (kb : Nat) (Q : Tree) :
    (∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1 + 1) ea) (gfpxCode kb (gfpsB pA pB false y c'B))) Q)
      (.fork (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) (gfpxCode kb (gfpsB pA pB false y c'B))) Q) n) ∧
    (∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) gfpsQ6)
      (.fork Tree.tt (gfpiCode ka (gfpsOf ea false))) n) ∧
    (∃ n, Tree.EvalC gfpiInstall (.fork (.fork (gfpxCode (ka + 1 + 1) ea) (gfpxCode kb (gfpsB pA pB true y c'B))) Q)
      (.fork (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) (gfpxCode kb (gfpsB pA pB true y c'B))) Q) n) ∧
    (∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) gfpsQ6)
      (.fork .leaf (gfpiCode ka (gfpsOf ea true))) n) := by
  obtain ⟨⟨n0, i0⟩, ⟨m0, u0⟩⟩ := gfpi_install_then_use ka ea hea kb (gfpsB pA pB false y c'B)
    (gfps_B_valid pA pB hA hB false y c'B) (gfps_cert_cross ea.choice ea.fresh false c'B) Q
  obtain ⟨⟨n1, i1⟩, ⟨m1, u1⟩⟩ := gfpi_install_then_use ka ea hea kb (gfpsB pA pB true y c'B)
    (gfps_B_valid pA pB hA hB true y c'B) (gfps_cert_cross ea.choice ea.fresh true c'B) Q
  have u0' : Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea false)) gfpsQ6)
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh false) gfpsJ6 gfpsD6))
        (gfpiCode ka (gfpsOf ea false))) m0 := u0
  have u1' : Tree.EvalC gfpiUse (.fork (gfpiCode (ka + 1) (gfpsOf ea true)) gfpsQ6)
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh true) gfpsJ6 gfpsD6))
        (gfpiCode ka (gfpsOf ea true))) m1 := u1
  rw [gfps_op6_nullary] at u0'
  rw [gfps_op6_unary] at u1'
  exact ⟨⟨n0, i0⟩, ⟨m0, u0'⟩, ⟨n1, i1⟩, ⟨m1, u1'⟩⟩

end Gat
end TreeCalculus
