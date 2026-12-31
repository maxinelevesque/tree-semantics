/-
# N5 lane 2: an extended installed STATE, its all-raw admission, and a failure-aware installer

Transport R1's decisive obligation. Transport moved only the current proof
pair; this layer builds a STATE in the extension `gfptExt c c'`. It covers
the representation, an exact admission on every tree, an installer gated by
admission that builds the state from the actual input counter and history,
an inhabited composition on an actual `gfpDriver` run, and a paid gated use
that reads the receipt FROM the new state. It is an installation
prerequisite only: there is no session round, no second formation and no
all-pair RP2-strong counterfactual.

## Representation (new family; frozen grammar and recognizers unchanged)

- Metadata, one tree per `(c, c')`, so four trees in all:
  `gfpxMeta c c' = fork (fork (gtBool c) (gtBool c'))
                     (fork (gtPres (gfptExt c c')) (fork (gfptReceipt c c') (gfpxCap c c')))`.
  - The tag position holds a FORK, while base and old-installed metadata hold
    `gtBool` there, so the families are structurally disjoint
    (`gfpx_meta_ne`).
  - The receipt sits where the frozen `gnpSignalGetReceipt` fetches it.
  - `gfpxCap c c'` checks and returns the canonical fresh-slot pair, built
    like `gnpSignalCapability`.
- Record: `gfpxCode k e = fork (fork (gfpxMeta c c') (num k)) (fork (pair J d) history)`.
  This is the same positional layout as `gnpSignalDataCode`, so the frozen
  positional walkers apply.
- `c'` is a HOST-chosen parameter of the installer program; it is not read
  from any state, request or network.

## History and original-certificate policy (explicit decision)

- The history is carried VERBATIM, with its actual labelled meaning: each
  entry checks in `gnpRepeatPres phase`, exactly as in `gnpSignalInvariant`.
  It is not revalidated in the extension, and no new label is introduced.
- The ORIGINAL current certificate (in `gnpSignalPres c`) is NOT archived.
  Only its checked transport `gfptD c c' bit d` becomes the current
  certificate. No claim is made that the frozen history labels could archive
  a unary certificate.
- Invariant: `gfpxInvariant e` means the current certificate checks in
  `gfptExt e.choice e.fresh` AND the labelled history checks.

## Admission on every tree (`gfpxAdmit`)

`Then gfpxRec (Then gfpcPeerC gfpxValid)`:
- an exact four-key metadata table, a numeral, and RawPeer's
  body/judgement/tag/list recognizers;
- certificate images (CertGate's positional walk);
- the native `gxCheckT` on the current pair in the presentation read from the
  record's OWN (table-pinned) `gtPres` field, AND PeerGate's labelled history
  loop.

`gfpx_admit_iff`: for every tree `D`, a run returns `gtBool b`, and
`b = true ↔ ∃ k e, D = gfpxCode k e ∧ gfpxInvariant e`.

Controls:
- `gfpx_admit_base`: a base record is refused;
- `gfpx_admit_old_installed`: an old installed record is refused;
- `gfpx_bad_refused`: a `.teleNil` certificate is refused, at all four
  `(c, c')`.

## Failure-aware installer (`gfpxInstall c'`)

`If gfpkAdmit (If (gfptCheckExt c') (gfpxBuild c'))`. Admission is executed
and TESTED first, so no tag-selected dispatch is reached on an unadmitted
input. This is guaranteed by construction only; there is no trace theorem.
On success, `gfpxBuild` assembles four parts:
- the metadata, selected by the tag;
- the ACTUAL numeral;
- the ACTUAL output of the Transport migration (`gfptMigrate`);
- the ACTUAL history slot.

Any failure returns `stem D`, the input verbatim.
- `gfpx_install_allraw`: for EVERY tree `D` the output is EITHER
  `gfpxCode k (gfpxOf s c')`, when `D = gnpSignalDataCode k s` with
  `gnpSignalInvariant s` (same `k`, same history, transported certificate),
  OR `stem D` with `D` not admitted.
- `gfpx_install_det`: output and count are unique.
- `gfpx_installed_admitted`: the installed state passes the new admission.
- Controls: `gfpx_install_base`, `gfpx_install_bad`, and
  `gfpx_install_forktag`. The last is a raw record whose tag position holds
  a fork (Transport R2's exploit shape); it is refused, giving `stem D`.

## Composed actual run, counter bound

`gfpxDI c' = gfpxInstall c' ∘ fst ∘ gfpDriver`, in ONE tree:
`gfpx_driver_install` runs it from the actual driver input, giving the
extended state at the driver's actual returned counter `m`.
`gfpxDIU c' = gfpxUse ∘ ⟨gfpxDI c' ∘ fst, snd⟩` adds the paid use.

## Paid gated use reading the receipt FROM the new state (`gfpxUse`)

On `fork D (r15NetProofPair J d)`, with `J` and `d` caller-supplied, the use
proceeds as follows:
- the new admission is tested;
- the allowance is checked to be `≥ 1`;
- the receipt stored IN `D` is applied to the pair;
- the answer is returned together with `D`, with its allowance debited by
  exactly 1.

`gfpx_use_allraw`: for every `D` and every proof pair, the output is one of:
- served (allowance `k+1` → `k`, answer `gtBool (check (gfptExt c c') J d)`);
- exhausted (`stem` of the input);
- not admitted (`stem` of the input).

`gfpx_seed_uses` (seed driver run, actual counter, ALL four `(b1, c')`): the
kept private request `b1` gives `tt`, the fresh `op 5` request gives `tt`,
and the other world's private request gives `leaf`.

## Limits

- Not a session or a second formation, and not RP2-strong. `c'` is chosen by
  the host.
- No trace or no-call theorem.
- No authentication, replay, funding or physical cost.
- The original certificate is not archived, and the history is not
  revalidated in the extension.
- Answers depend on `check` in the extension. Only the canonical private,
  fresh and other-world queries are instantiated.
- Counts: tag 13, pair 11 and receipt 29 are exact upstream; the
  admission, migration, build and serve counts are existential. Fixed program
  assemblies are unpriced. No cost bound.
- No axiom audit.

Imports only the compiled Transport. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushTransport

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Representation -/

/-- Extension capability: checks and returns the canonical fresh-slot pair. -/
def gfpxCap (c c' : Bool) : Tree :=
  gfbComp (gnpCheckKeep (gfptReceipt c c')) (.fork .leaf (gfptFreshPair c c'))

theorem gfpx_cap_exec (c c' : Bool) (input : Tree) :
    ∃ u, Tree.EvalC (gfpxCap c c') input (gfptFreshPair c c') (u + 16) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c')
    (gfptFreshJ c') (gfptFreshD c c')
  rw [(gfpt_fresh_new c c').1] at hu
  exact ⟨u, (r15NetCompose_cost (Tree.EvalC.k (gfptFreshPair c c') input) (gnpCheckKeep_yes hu)).cast
    (by omega)⟩

def gfpxMeta (c c' : Bool) : Tree :=
  .fork (.fork (gtBool c) (gtBool c'))
    (.fork (gtPres (gfptExt c c')) (.fork (gfptReceipt c c') (gfpxCap c c')))

structure gfpxData where
  choice : Bool
  fresh : Bool
  bit : Bool
  certificate : Deriv
  history : List gnpRepeatEvidence

def gfpxCode (k : Nat) (e : gfpxData) : Tree :=
  .fork (.fork (gfpxMeta e.choice e.fresh) (Tree.num k))
    (.fork (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) (gnpRepeatHistoryCode e.history))

/-- Current certificate in the extension; history with its actual labels. -/
def gfpxInvariant (e : gfpxData) : Prop :=
  check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate = true ∧
  ∀ ev ∈ e.history, check (gnpRepeatPres ev.1) (gnpReceivedJ ev.2.1) ev.2.2 = true

/-- The extended state built from an installed state: same choice, bit and
history; certificate transported; original current certificate NOT archived. -/
def gfpxOf (s : gnpSignalData) (c' : Bool) : gfpxData :=
  ⟨s.choice, c', s.bit, gfptD s.choice c' s.bit s.certificate, s.history⟩

theorem gfpx_of_invariant (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    gfpxInvariant (gfpxOf s c') :=
  ⟨gfptD_checked s.choice c' s.bit s.certificate h.1, h.2⟩

/-- The new metadata family is disjoint from every `fork (gtBool a) r`
(base and old-installed metadata have that form). -/
theorem gfpx_meta_ne (c c' a : Bool) (r : Tree) : gfpxMeta c c' ≠ .fork (gtBool a) r := by
  intro h
  unfold gfpxMeta at h
  have h1 := (Tree.fork.inj h).1
  cases a <;> simp [gtBool] at h1

/-! ## Recognizer -/

def gfpxMetaKs : List Tree := [gfpxMeta false false, gfpxMeta false true, gfpxMeta true false, gfpxMeta true true]
def gfpxMetaTab : Tree := r15NetTableCode (gfprTT gfpxMetaKs)
def gfpxHead : Tree := gfprIfFork (gfprAP gfpxMetaTab gfpnIsNum)
def gfpxRec : Tree := gfprIfFork (gfprAP gfpxHead gfprBody)

def gfpxHeadOk : Tree → Bool
  | .fork m t => gfprKey gfpxMetaKs m && gfprIsNumB t
  | _ => false

def gfpxRecOk : Tree → Bool
  | .fork hd bd => gfpxHeadOk hd && gfprBodyOk bd
  | _ => false

theorem gfpx_head_exec (t : Tree) : ∃ c, Tree.EvalC gfpxHead t (gtBool (gfpxHeadOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork m n =>
    obtain ⟨_, hn⟩ := gfpr_isnum_exec n
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfpxMetaKs m) hn
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpx_rec_exec (t : Tree) : ∃ c, Tree.EvalC gfpxRec t (gtBool (gfpxRecOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a b =>
    obtain ⟨_, ha⟩ := gfpx_head_exec a
    obtain ⟨_, hb⟩ := gfpr_body_exec b
    obtain ⟨_, h⟩ := gfpr_ap ha hb
    exact ⟨_, gfpr_if_fork h⟩

def gfpxEnvCode (c c' : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) : Tree :=
  .fork (.fork (gfpxMeta c c') (Tree.num t))
    (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode)))

theorem gfpx_meta_ok (c c' : Bool) : gfprKey gfpxMetaKs (gfpxMeta c c') = true :=
  (gfpr_key_iff _ _).2 (by cases c <;> cases c' <;> simp [gfpxMetaKs])

theorem gfpx_meta_mem (m : Tree) (h : gfprKey gfpxMetaKs m = true) : ∃ c c', m = gfpxMeta c c' := by
  have hm := (gfpr_key_iff gfpxMetaKs m).1 h
  simp only [gfpxMetaKs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

theorem gfpx_not_key (a : Bool) (r : Tree) : Tree.fork (gtBool a) r ∉ gfpxMetaKs := by
  intro h
  simp only [gfpxMetaKs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h <;> exact gfpx_meta_ne _ _ a r h.symm

theorem gfpx_env_ok (c c' : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    gfpxRecOk (gfpxEnvCode c c' t b D hist) = true := by
  show ((gfprKey gfpxMetaKs (gfpxMeta c c') && gfprIsNumB (Tree.num t)) &&
    (gfprKey gfprJKs (gtJ (gnpReceivedJ b)) && gfprListOk (Tree.encEnv (hist.map gfprEntryCode)))) = true
  rw [gfpx_meta_ok, gfpr_isnumB_num, gfpr_j_ok, gfpr_list_ok_env]
  try rfl

theorem gfpx_rec_sound (R : Tree) (h : gfpxRecOk R = true) :
    ∃ c c' t b D hist, R = gfpxEnvCode c c' t b D hist := by
  cases R with
  | leaf => simp [gfpxRecOk] at h
  | stem u => simp [gfpxRecOk] at h
  | fork hd bd =>
    cases hd with
    | leaf => simp [gfpxRecOk, gfpxHeadOk] at h
    | stem u => simp [gfpxRecOk, gfpxHeadOk] at h
    | fork m n =>
      cases bd with
      | leaf => simp [gfpxRecOk, gfpxHeadOk, gfprBodyOk] at h
      | stem u => simp [gfpxRecOk, gfpxHeadOk, gfprBodyOk] at h
      | fork p hl =>
        change ((gfprKey gfpxMetaKs m && gfprIsNumB n) && (gfprPairOk p && gfprListOk hl)) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hm, hn⟩, hp, hlo⟩ := h
        obtain ⟨c, c', rfl⟩ := gfpx_meta_mem m hm
        obtain ⟨t, rfl⟩ := gfpr_isnumB_sound n hn
        obtain ⟨b, D, rfl⟩ := gfpr_pair_sound p hp
        obtain ⟨hist, rfl⟩ := gfpr_list_sound hl hlo
        exact ⟨c, c', t, b, D, hist, rfl⟩

theorem gfpx_env_decode (c c' : Bool) (t : Nat) (b : Bool) (d : Deriv) (hs : List gnpRepeatEvidence) :
    gfpxEnvCode c c' t b (gtDeriv d) (hs.map gfprDecEv) = gfpxCode t ⟨c, c', b, d, hs⟩ := by
  change Tree.fork (Tree.fork (gfpxMeta c c') (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode))) =
    Tree.fork (Tree.fork (gfpxMeta c c') (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (gnpRepeatHistoryCode hs))
  rw [gfpr_hist_decode]

theorem gfpx_rec_ok_code (k : Nat) (e : gfpxData) : gfpxRecOk (gfpxCode k e) = true := by
  obtain ⟨c, c', b, d, hs⟩ := e
  have h := gfpx_env_ok c c' k b (gtDeriv d) (hs.map gfprDecEv)
  rw [gfpx_env_decode] at h
  exact h

theorem gfpx_rec_base (t : Nat) (q : gnpSignalPeer) : gfpxRecOk (gnpSignalPeerCode t q) = false := by
  show ((gfprKey gfpxMetaKs (gnpRepeatMeta false) && gfprIsNumB (Tree.num t)) &&
    gfprBodyOk (.fork (r15NetProofPair (gnpReceivedJ q.request) q.certificate)
      (gnpRepeatHistoryCode q.history))) = false
  rw [gfpr_key_false gfpxMetaKs (gnpRepeatMeta false) (gfpx_not_key false _)]
  try rfl

theorem gfpx_rec_installed (t : Nat) (s : gnpSignalData) : gfpxRecOk (gnpSignalDataCode t s) = false := by
  show ((gfprKey gfpxMetaKs (gnpSignalMeta s.choice) && gfprIsNumB (Tree.num t)) &&
    gfprBodyOk (.fork (r15NetProofPair (gnpReceivedJ s.bit) s.certificate)
      (gnpRepeatHistoryCode s.history))) = false
  rw [gfpr_key_false gfpxMetaKs (gnpSignalMeta s.choice) (gfpx_not_key s.choice _)]
  try rfl

/-! ## Validity in the record's own extension -/

def gfpxValidB (e : gfpxData) : Bool :=
  check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate && e.history.all gfpvEvOk

theorem gfpx_valid_iff (e : gfpxData) : gfpxValidB e = true ↔ gfpxInvariant e := by
  show _ ↔ (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate = true ∧
    ∀ ev ∈ e.history, check (gnpRepeatPres ev.1) (gnpReceivedJ ev.2.1) ev.2.2 = true)
  simp [gfpxValidB, gfpvEvOk, List.all_eq_true]

/-- The `gtPres` field of the (table-pinned) metadata. -/
def gfpxGetPres : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT))

def gfpxCur : Tree := gfbComp gxCheckT (gnpPairPrograms gfpxGetPres (gfbComp Tree.fstT Tree.sndT))

theorem gfpx_cur (t : Nat) (e : gfpxData) :
    ∃ c, Tree.EvalC gfpxCur (gfpxCode t e)
      (gtBool (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate)) c := by
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate
  have hp : Tree.EvalC gfpxGetPres (gfpxCode t e) (gtPres (gfptExt e.choice e.fresh)) 21 :=
    r15NetCompose_cost (r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _))
      (Tree.gcSnd _ _)) (Tree.gcFst _ _)
  have hq : Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (gfpxCode t e)
      (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) 11 :=
    r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec hp hq) hm⟩

theorem gfpx_hist (t : Nat) (e : gfpxData) :
    ∃ c, Tree.EvalC gfpvHist (gfpxCode t e) (gtBool (e.history.all gfpvEvOk)) c := by
  obtain ⟨k, hk⟩ := gfpv_hist_session e.history true
  have hl := gfp_loop_exec hk
  have hx : Tree.EvalC (gnpPairPrograms (.fork .leaf Tree.tt) (gfbComp Tree.sndT Tree.sndT))
      (gfpxCode t e) (.fork Tree.tt (gnpRepeatHistoryCode e.history)) (1 + (6 + 6 + 2) + 5) :=
    gnpPairPrograms_exec (Tree.EvalC.k Tree.tt _) (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))
  exact ⟨_, r15NetCompose_cost hx hl⟩

def gfpxValid : Tree := gfbComp gfpvAnd (gnpPairPrograms gfpxCur gfpvHist)

theorem gfpx_valid_exec (t : Nat) (e : gfpxData) :
    ∃ c, Tree.EvalC gfpxValid (gfpxCode t e) (gtBool (gfpxValidB e)) c := by
  obtain ⟨c1, h1⟩ := gfpx_cur t e
  obtain ⟨c2, h2⟩ := gfpx_hist t e
  obtain ⟨c3, h3⟩ := gfpv_and (check (gfptExt e.choice e.fresh) (gnpReceivedJ e.bit) e.certificate)
    (e.history.all gfpvEvOk)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec h1 h2) h3⟩

/-! ## Admission, all-raw -/

def gfpxAdmit : Tree := gfpkThen gfpxRec (gfpkThen gfpcPeerC gfpxValid)

abbrev gfpxAdmitted (D : Tree) : Prop := ∃ (k : Nat) (e : gfpxData), D = gfpxCode k e ∧ gfpxInvariant e

theorem gfpx_admit_code (k : Nat) (e : gfpxData) :
    ∃ c, Tree.EvalC gfpxAdmit (gfpxCode k e) (gtBool (gfpxValidB e)) c := by
  obtain ⟨c1, h1⟩ := gfpx_rec_exec (gfpxCode k e)
  rw [gfpx_rec_ok_code] at h1
  obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gfpxMeta e.choice e.fresh) (Tree.num k)) e.bit
    (gtDeriv e.certificate) (e.history.map gfprDecEv)
  have hb : bp = true := hi.2 (gfpc_certs_code e.certificate e.history)
  rw [hb, gfpr_hist_decode] at h2
  obtain ⟨c3, h3⟩ := gfpx_valid_exec k e
  exact ⟨_, gfpk_then_pass h1 (gfpk_then_pass h2 h3)⟩

theorem gfpx_admit_exec (D : Tree) :
    ∃ b c, Tree.EvalC gfpxAdmit D (gtBool b) c ∧ (b = true → gfpxAdmitted D) := by
  obtain ⟨c1, h1⟩ := gfpx_rec_exec D
  cases hr : gfpxRecOk D with
  | false =>
    rw [hr] at h1
    exact ⟨false, _, gfpk_then_refuse h1, fun h => absurd h (by decide)⟩
  | true =>
    rw [hr] at h1
    obtain ⟨ch, cf, t, bj, Dc, hist, rfl⟩ := gfpx_rec_sound D hr
    obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gfpxMeta ch cf) (Tree.num t)) bj Dc hist
    cases bp with
    | false =>
      exact ⟨false, _, gfpk_then_pass h1 (gfpk_then_refuse h2), fun h => absurd h (by decide)⟩
    | true =>
      obtain ⟨d, hs, rfl, rfl⟩ := gfpc_certs_decode Dc hist (hi.1 rfl)
      rw [gfpr_hist_decode] at h2
      rw [gfpx_env_decode] at h1 ⊢
      obtain ⟨c3, h3⟩ := gfpx_valid_exec t ⟨ch, cf, bj, d, hs⟩
      exact ⟨gfpxValidB ⟨ch, cf, bj, d, hs⟩, _, gfpk_then_pass h1 (gfpk_then_pass h2 h3),
        fun h => ⟨t, ⟨ch, cf, bj, d, hs⟩, rfl, (gfpx_valid_iff _).1 h⟩⟩

/-- ALL-RAW CLASSIFICATION of extended-state admission. -/
theorem gfpx_admit_iff (D : Tree) :
    ∃ b c, Tree.EvalC gfpxAdmit D (gtBool b) c ∧ (b = true ↔ gfpxAdmitted D) := by
  obtain ⟨b, c, h, hs⟩ := gfpx_admit_exec D
  refine ⟨b, c, h, hs, ?_⟩
  rintro ⟨k, e, rfl, hinv⟩
  obtain ⟨c', h'⟩ := gfpx_admit_code k e
  rw [(gfpx_valid_iff e).2 hinv] at h'
  exact gfp_gtBool_injective b true (Tree.EvalC.det h h').1

theorem gfpx_admit_ok (k : Nat) (e : gfpxData) (h : gfpxInvariant e) :
    ∃ c, Tree.EvalC gfpxAdmit (gfpxCode k e) Tree.tt c := by
  obtain ⟨c, hc⟩ := gfpx_admit_code k e
  rw [(gfpx_valid_iff e).2 h] at hc
  exact ⟨c, hc⟩

theorem gfpx_admit_base (t : Nat) (q : gnpSignalPeer) :
    ∃ c, Tree.EvalC gfpxAdmit (gnpSignalPeerCode t q) .leaf c := by
  obtain ⟨c, h⟩ := gfpx_rec_exec (gnpSignalPeerCode t q)
  rw [gfpx_rec_base] at h
  exact ⟨_, gfpk_then_refuse h⟩

theorem gfpx_admit_old_installed (t : Nat) (s : gnpSignalData) :
    ∃ c, Tree.EvalC gfpxAdmit (gnpSignalDataCode t s) .leaf c := by
  obtain ⟨c, h⟩ := gfpx_rec_exec (gnpSignalDataCode t s)
  rw [gfpx_rec_installed] at h
  exact ⟨_, gfpk_then_refuse h⟩

def gfpxBad (c c' b : Bool) : gfpxData := ⟨c, c', b, .teleNil, []⟩

theorem gfpx_bad_invalid (c c' b : Bool) : ¬ gfpxInvariant (gfpxBad c c' b) := by
  intro h
  have h1 : check (gfptExt c c') (gnpReceivedJ b) Deriv.teleNil = true := h.1
  have h0 : check (gfptExt c c') (gnpReceivedJ b) Deriv.teleNil = false := by
    cases c <;> cases c' <;> cases b <;> first | rfl | decide +kernel
  rw [h0] at h1
  cases h1

theorem gfpx_bad_refused (c c' b : Bool) (k : Nat) :
    ∃ n, Tree.EvalC gfpxAdmit (gfpxCode k (gfpxBad c c' b)) .leaf n := by
  obtain ⟨n, hn⟩ := gfpx_admit_code k (gfpxBad c c' b)
  cases hv : gfpxValidB (gfpxBad c c' b) with
  | false =>
    rw [hv] at hn
    exact ⟨n, hn⟩
  | true => exact absurd ((gfpx_valid_iff _).1 hv) (gfpx_bad_invalid c c' b)

/-! ## The failure-aware installer -/

def gfpxMetaSel (c' : Bool) : Tree := .fork (.fork (gfpxMeta false c') (.fork .leaf (gfpxMeta true c'))) .leaf

theorem gfpx_meta_sel (c' c : Bool) : ∃ n, Tree.EvalC (gfpxMetaSel c') (gtBool c) (gfpxMeta c c') n := by
  cases c
  · exact ⟨1, Tree.EvalC.tleaf (gfpxMeta false c') (.fork .leaf (gfpxMeta true c')) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k (gfpxMeta true c') .leaf)⟩

/-- Metadata by the record's tag, the ACTUAL numeral, the ACTUAL migration
output, the ACTUAL history slot. -/
def gfpxBuild (c' : Bool) : Tree :=
  gnpPairPrograms
    (gnpPairPrograms (gfbComp (gfpxMetaSel c') gfpkGetTag) (gfbComp Tree.sndT Tree.fstT))
    (gnpPairPrograms (gfptMigrate c') (gfbComp Tree.sndT Tree.sndT))

/-- Admission is executed and tested BEFORE the target check and any dispatch. -/
def gfpxInstall (c' : Bool) : Tree := gfpcIf gfpkAdmit (gfpcIf (gfptCheckExt c') (gfpxBuild c'))

theorem gfpx_build_exec (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    ∃ n, Tree.EvalC (gfpxBuild c') (gnpSignalDataCode k s) (gfpxCode k (gfpxOf s c')) n := by
  obtain ⟨n1, hsel⟩ := gfpx_meta_sel c' s.choice
  have hmeta := r15NetCompose_cost (gfpt_get_tag k s) hsel
  have htok : Tree.EvalC (gfbComp Tree.sndT Tree.fstT) (gnpSignalDataCode k s) (Tree.num k) (3 + 6 + 2) :=
    r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcSnd _ _)
  obtain ⟨n2, hmig⟩ := gfpt_migrate_exec k s h c'
  have hhist : Tree.EvalC (gfbComp Tree.sndT Tree.sndT) (gnpSignalDataCode k s)
      (gnpRepeatHistoryCode s.history) (6 + 6 + 2) :=
    r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)
  exact ⟨_, gnpPairPrograms_exec (gnpPairPrograms_exec hmeta htok) (gnpPairPrograms_exec hmig hhist)⟩

theorem gfpx_install_code (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    ∃ n, Tree.EvalC (gfpxInstall c') (gnpSignalDataCode k s) (gfpxCode k (gfpxOf s c')) n := by
  obtain ⟨a, ha⟩ := gfpk_admit_ok k s h
  obtain ⟨b, hb⟩ := gfpt_check_ext_exec k s h c'
  obtain ⟨d, hd⟩ := gfpx_build_exec k s h c'
  exact ⟨_, gfpc_if_pass ha (gfpc_if_pass hb hd)⟩

/-- ALL-RAW installer classification: installed with the same counter and
history, or refused with the input verbatim. -/
theorem gfpx_install_allraw (c' : Bool) (D : Tree) :
    ∃ O n, Tree.EvalC (gfpxInstall c') D O n ∧
      ((∃ (k : Nat) (s : gnpSignalData), D = gnpSignalDataCode k s ∧ gnpSignalInvariant s ∧
          O = gfpxCode k (gfpxOf s c')) ∨
       (¬ gfpkAdmitted D ∧ O = .stem D)) := by
  obtain ⟨b, c, h, hiff⟩ := gfpk_admit_iff D
  cases b with
  | false =>
    refine ⟨_, _, gfpc_if_refuse h, Or.inr ⟨fun hadm => ?_, rfl⟩⟩
    exact absurd (hiff.2 hadm) (by decide)
  | true =>
    obtain ⟨k, s, rfl, hs⟩ := hiff.1 rfl
    obtain ⟨n, hn⟩ := gfpx_install_code k s hs c'
    exact ⟨_, _, hn, Or.inl ⟨k, s, rfl, hs, rfl⟩⟩

theorem gfpx_install_det {c' : Bool} {D O O' : Tree} {n n' : Nat} (h : Tree.EvalC (gfpxInstall c') D O n)
    (h' : Tree.EvalC (gfpxInstall c') D O' n') : O = O' ∧ n = n' :=
  Tree.EvalC.det h h'

theorem gfpx_installed_admitted (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    ∃ n, Tree.EvalC gfpxAdmit (gfpxCode k (gfpxOf s c')) Tree.tt n :=
  gfpx_admit_ok k _ (gfpx_of_invariant s h c')

theorem gfpx_install_base (c' : Bool) (t : Nat) (q : gnpSignalPeer) :
    ∃ n, Tree.EvalC (gfpxInstall c') (gnpSignalPeerCode t q) (.stem (gnpSignalPeerCode t q)) n := by
  obtain ⟨a, ha⟩ := gfpk_admit_base t q
  exact ⟨_, gfpc_if_refuse ha⟩

theorem gfpx_install_bad (c' c b : Bool) (k : Nat) :
    ∃ n, Tree.EvalC (gfpxInstall c') (gnpSignalDataCode k (gfpkBadState c b))
      (.stem (gnpSignalDataCode k (gfpkBadState c b))) n := by
  obtain ⟨a, ha⟩ := gfpk_bad_refused c b k
  exact ⟨_, gfpc_if_refuse ha⟩

/-- A raw record with a FORK at the tag position (the shape on which an
ungated tag dispatch would execute record content) is refused verbatim. -/
theorem gfpx_install_forktag (c' : Bool) (u v X T B : Tree) :
    ∃ n, Tree.EvalC (gfpxInstall c') (.fork (.fork (.fork (.fork u v) X) T) B)
      (.stem (.fork (.fork (.fork (.fork u v) X) T) B)) n := by
  obtain ⟨O, n, h, hcls⟩ := gfpx_install_allraw c' (.fork (.fork (.fork (.fork u v) X) T) B)
  rcases hcls with ⟨k, s, he, _, _⟩ | ⟨_, rfl⟩
  · unfold gnpSignalDataCode gnpSignalConfig gnpSignalMeta at he
    have h1 := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).1).1).1
    cases hc : s.choice <;> simp [hc, gtBool] at h1
  · exact ⟨n, h⟩

/-! ## Paid gated use reading the receipt FROM the new state -/

theorem gfpx_get_receipt (t : Nat) (e : gfpxData) :
    Tree.EvalC gnpSignalGetReceipt (gfpxCode t e) (gfptReceipt e.choice e.fresh) 29 :=
  r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _))
    (r15NetCompose_cost (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _)) (Tree.gcFst _ _))

/-- On `fork D W`: the allowance field of `D`. -/
def gfpxTokOf : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)

theorem gfpx_tok (k : Nat) (e : gfpxData) (W : Tree) :
    Tree.EvalC gfpxTokOf (.fork (gfpxCode k e) W) (Tree.num k) (3 + 3 + 2 + 6 + 2) := by
  have h1 : Tree.EvalC (gfbComp Tree.fstT Tree.fstT) (.fork (gfpxCode k e) W)
      (.fork (gfpxMeta e.choice e.fresh) (Tree.num k)) (3 + 3 + 2) :=
    r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)
  have h2 := r15NetCompose_cost h1 (Tree.gcSnd (gfpxMeta e.choice e.fresh) (Tree.num k))
  exact h2.cast (by omega)

/-- The receipt stored IN `D` applied to the request `W`. -/
def gfpxAnswer : Tree := .fork (.stem (gfbComp gnpSignalGetReceipt Tree.fstT)) Tree.sndT

def gfpxDebit : Tree :=
  gnpPairPrograms
    (gnpPairPrograms (gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)) (gfbComp gfpkPred gfpxTokOf))
    (gfbComp Tree.sndT Tree.fstT)

def gfpxServe : Tree := gnpPairPrograms gfpxAnswer gfpxDebit

def gfpxUse : Tree :=
  gfpcIf (gfbComp gfpxAdmit Tree.fstT) (gfpcIf (gfbComp gfpkPos gfpxTokOf) gfpxServe)

theorem gfpx_answer (t : Nat) (e : gfpxData) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpxAnswer (.fork (gfpxCode t e) (r15NetProofPair J d))
      (gtBool (check (gfptExt e.choice e.fresh) J d)) n := by
  obtain ⟨v, hv⟩ := r15NetReceiver_total (gnpSignalPres e.choice) (gfptExt e.choice e.fresh)
    (gfptMorph e.choice) (gfptDs e.choice e.fresh) J d
  exact ⟨_, Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcFst (gfpxCode t e) (r15NetProofPair J d)) (gfpx_get_receipt t e))
    (Tree.gcSnd (gfpxCode t e) (r15NetProofPair J d)) hv⟩

theorem gfpx_serve_gen {M u B W Ans : Tree} {ka : Nat}
    (ha : Tree.EvalC gfpxAnswer (.fork (.fork (.fork M (.stem u)) B) W) Ans ka) :
    ∃ c, Tree.EvalC gfpxServe (.fork (.fork (.fork M (.stem u)) B) W)
      (.fork Ans (.fork (.fork M u) B)) c := by
  have hD := Tree.gcFst (.fork (.fork M (.stem u)) B) W
  have hH := r15NetCompose_cost hD (Tree.gcFst (.fork M (.stem u)) B)
  have hM := r15NetCompose_cost hH (Tree.gcFst M (.stem u))
  have hT := r15NetCompose_cost hH (Tree.gcSnd M (.stem u))
  have hP := r15NetCompose_cost hT (gfpk_pred u)
  have hB := r15NetCompose_cost hD (Tree.gcSnd (.fork M (.stem u)) B)
  exact ⟨_, gnpPairPrograms_exec ha (gnpPairPrograms_exec (gnpPairPrograms_exec hM hP) hB)⟩

theorem gfpx_serve (k : Nat) (e : gfpxData) (J : Judgement) (d : Deriv) :
    ∃ c, Tree.EvalC gfpxServe (.fork (gfpxCode (k + 1) e) (r15NetProofPair J d))
      (.fork (gtBool (check (gfptExt e.choice e.fresh) J d)) (gfpxCode k e)) c := by
  obtain ⟨ka, ha⟩ := gfpx_answer (k + 1) e J d
  have ha' : Tree.EvalC gfpxAnswer
      (.fork (.fork (.fork (gfpxMeta e.choice e.fresh) (.stem (Tree.num k)))
        (.fork (r15NetProofPair (gnpReceivedJ e.bit) e.certificate) (gnpRepeatHistoryCode e.history)))
        (r15NetProofPair J d))
      (gtBool (check (gfptExt e.choice e.fresh) J d)) ka := ha
  exact gfpx_serve_gen ha'

theorem gfpx_use_served (k : Nat) (e : gfpxData) (he : gfpxInvariant e) (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpxUse (.fork (gfpxCode (k + 1) e) (r15NetProofPair J d))
      (.fork (gtBool (check (gfptExt e.choice e.fresh) J d)) (gfpxCode k e)) n := by
  obtain ⟨a, ha⟩ := gfpx_admit_ok (k + 1) e he
  have hA := r15NetCompose_cost (Tree.gcFst (gfpxCode (k + 1) e) (r15NetProofPair J d)) ha
  have hP := r15NetCompose_cost (gfpx_tok (k + 1) e (r15NetProofPair J d)) (gfpk_pos_succ k)
  obtain ⟨s, hs⟩ := gfpx_serve k e J d
  exact ⟨_, gfpc_if_pass hA (gfpc_if_pass hP hs)⟩

/-- ALL-RAW use classification over every `D` and every proof-pair request. -/
theorem gfpx_use_allraw (D : Tree) (J : Judgement) (d : Deriv) :
    ∃ O n, Tree.EvalC gfpxUse (.fork D (r15NetProofPair J d)) O n ∧
      ((∃ (k : Nat) (e : gfpxData), D = gfpxCode (k + 1) e ∧ gfpxInvariant e ∧
          O = .fork (gtBool (check (gfptExt e.choice e.fresh) J d)) (gfpxCode k e)) ∨
       (∃ e : gfpxData, D = gfpxCode 0 e ∧ gfpxInvariant e ∧ O = .stem (.fork D (r15NetProofPair J d))) ∨
       (¬ gfpxAdmitted D ∧ O = .stem (.fork D (r15NetProofPair J d)))) := by
  obtain ⟨b, c, h, hiff⟩ := gfpx_admit_iff D
  have hA := r15NetCompose_cost (Tree.gcFst D (r15NetProofPair J d)) h
  cases b with
  | false =>
    refine ⟨_, _, gfpc_if_refuse hA, Or.inr (Or.inr ⟨fun hadm => ?_, rfl⟩)⟩
    exact absurd (hiff.2 hadm) (by decide)
  | true =>
    obtain ⟨k, e, rfl, he⟩ := hiff.1 rfl
    cases k with
    | zero =>
      have hP := r15NetCompose_cost (gfpx_tok 0 e (r15NetProofPair J d)) gfpk_pos_zero
      exact ⟨_, _, gfpc_if_pass hA (gfpc_if_refuse hP), Or.inr (Or.inl ⟨e, rfl, he, rfl⟩)⟩
    | succ k =>
      obtain ⟨n, hn⟩ := gfpx_use_served k e he J d
      exact ⟨_, _, hn, Or.inl ⟨k, e, rfl, he, rfl⟩⟩

/-! ## Composition on an actual driver run, with the actual counter -/

abbrev gfpxDrvIn (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) : Tree :=
  .fork (.fork (gnpSignalPeerCode (m + 2 * rs.length + 1) pA) (gnpSignalPeerCode (n + 2 * rs.length + 1) pB))
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs))

def gfpxDI (c' : Bool) : Tree := gfbComp (gfpxInstall c') (gfbComp Tree.fstT gfpDriver)

def gfpxDIU (c' : Bool) : Tree := gfbComp gfpxUse (gnpPairPrograms (gfbComp (gfpxDI c') Tree.fstT) Tree.sndT)

theorem gfpx_driver_install (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (c' : Bool) :
    (∃ N, Tree.EvalC (gfpxDI c') (gfpxDrvIn pA pB a1 b1 rs m n)
      (gfpxCode m (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c')) N) ∧
    gfpxInvariant (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c') := by
  obtain ⟨_, _, _, _, hdrv, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  have hf := r15NetCompose_cost hdrv
    (Tree.gcFst (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
      (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2))
  obtain ⟨ni, hi⟩ := gfpx_install_code m _ hfA c'
  exact ⟨⟨_, r15NetCompose_cost hf hi⟩, gfpx_of_invariant _ hfA c'⟩

theorem gfpx_driver_install_use (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (c' : Bool)
    (J : Judgement) (d : Deriv) :
    ∃ N, Tree.EvalC (gfpxDIU c') (.fork (gfpxDrvIn pA pB a1 b1 rs (m + 1) n) (r15NetProofPair J d))
      (.fork (gtBool (check (gfptExt (gfpSessionFinal pA pB a1 b1 rs).1.choice c') J d))
        (gfpxCode m (gfpxOf (gfpSessionFinal pA pB a1 b1 rs).1 c'))) N := by
  obtain ⟨⟨N1, hdi⟩, hinv⟩ := gfpx_driver_install pA pB hA hB a1 b1 rs (m + 1) n c'
  have hp := gnpPairPrograms_exec
    (r15NetCompose_cost (Tree.gcFst (gfpxDrvIn pA pB a1 b1 rs (m + 1) n) (r15NetProofPair J d)) hdi)
    (Tree.gcSnd (gfpxDrvIn pA pB a1 b1 rs (m + 1) n) (r15NetProofPair J d))
  obtain ⟨u, hu⟩ := gfpx_use_served m _ hinv J d
  exact ⟨_, r15NetCompose_cost hp hu⟩

/-- Seed: ONE composed run from the actual driver input, at the actual
returned counter (`m+1`, debited to `m`), for all four `(b1, c')`: the kept
private request `b1` and the fresh `op 5` request are served; the other
world's private request is not. -/
theorem gfpx_seed_uses (a1 b1 c' : Bool) (m n : Nat) :
    (∃ N, Tree.EvalC (gfpxDIU c')
      (.fork (gfpxDrvIn (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 [] (m + 1) n)
        (gnpSignalPrivatePair b1))
      (.fork Tree.tt (gfpxCode m
        (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).1 c'))) N) ∧
    (∃ N, Tree.EvalC (gfpxDIU c')
      (.fork (gfpxDrvIn (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 [] (m + 1) n)
        (gfptFreshPair b1 c'))
      (.fork Tree.tt (gfpxCode m
        (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).1 c'))) N) ∧
    (∃ N, Tree.EvalC (gfpxDIU c')
      (.fork (gfpxDrvIn (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 [] (m + 1) n)
        (gnpSignalPrivatePair (!b1)))
      (.fork .leaf (gfpxCode m
        (gfpxOf (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).1 c'))) N) := by
  have hv0 := gnpSignal_peer_seed_valid false
  have hv1 := gnpSignal_peer_seed_valid true
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, h⟩ := gfpx_driver_install_use _ _ hv0 hv1 a1 b1 [] m n c'
      (gnpSignalPrivateJ b1) (gnpSignalPrivateD b1)
    rw [gfpk_seed_choice, gfpt_private_ext_check, decide_eq_true (rfl : b1 = b1)] at h
    exact ⟨N, h⟩
  · obtain ⟨N, h⟩ := gfpx_driver_install_use _ _ hv0 hv1 a1 b1 [] m n c'
      (gfptFreshJ c') (gfptFreshD b1 c')
    rw [gfpk_seed_choice, (gfpt_fresh_new b1 c').1] at h
    exact ⟨N, h⟩
  · obtain ⟨N, h⟩ := gfpx_driver_install_use _ _ hv0 hv1 a1 b1 [] m n c'
      (gnpSignalPrivateJ (!b1)) (gnpSignalPrivateD (!b1))
    have hne : ¬ (b1 = !b1) := by cases b1 <;> decide
    rw [gfpk_seed_choice, gfpt_private_ext_check, decide_eq_false hne] at h
    exact ⟨N, h⟩

end Gat
end TreeCalculus
