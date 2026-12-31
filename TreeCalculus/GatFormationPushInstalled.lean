/-
# N5 lane 2: admission and paid use of a returned INSTALLED state (RP2-strong step)

Readmit review R1's decisive obligation. The previous layer readmitted
returned states only by retracting them, which withdraws the installed
capability. This layer admits the returned installed state AS IT IS, at
both choices, and uses its actual installed receipt across the formation
boundary, before any retraction.

## Installed-state admission (`gfpkAdmit`, on EVERY tree)

A returned state is `gnpSignalDataCode k s`:

  `fork (fork (gnpSignalMeta s.choice) (num k))
        (fork (fork (gtJ (gnpReceivedJ s.bit)) (gtDeriv s.certificate))
              (encEnv [fork (gtBool ph) (fork (gtJ J) (gtDeriv d)), …]))`.

`gfpkAdmit = Then gfpkRec (Then gfpcPeerC gfpkValid)` runs in stages:
- `gfpkRec`: metadata EXACTLY `gnpSignalMeta false` or `gnpSignalMeta true`
  (executed two-key table); allowance a canonical numeral (`gfpnIsNum`);
  judgement slots and history tags as RawPeer's executed tables; spines
  proper;
- `gfpcPeerC` (CertGate, positional): every current and history certificate
  tree is a `gtDeriv` image (`gfpeDerivT`);
- `gfpkValid`: the native checker `gxCheckT` on the current pair in
  `gnpSignalPres c`, with the presentation selected by an executed dispatch
  on the record's ACTUAL choice tag; and PeerGate's history loop, which checks
  each entry in `gnpRepeatPres phase` by its own label.

`gfpk_admit_iff`: for EVERY tree `D`, an actual run returns `gtBool b`, and
`b = true ↔ ∃ k s, D = gnpSignalDataCode k s ∧ gnpSignalInvariant s`.
`gfpk_admit_base`: a base (retracted) peer record is refused.

## Paid cross-boundary use (`gfpkFU`, on `fork Z1 W`)

- Step 1 is the actual `gfpwGate` on `Z1`.
- `gfpkAfter` then gates, in order: shape (step 1 produced a fork, i.e. S or
  R); installed-state admission of the ACTUAL returned A state; the request
  tag `W ∈ {gtBool false, gtBool true}`; A's actual allowance `≥ 1`.
- On a pass, `gfpkServe`:
  - fetches the installed receipt FROM the admitted A state
    (`gnpSignalGetReceipt`);
  - applies it to the private request pair selected by `W` (`gfpkAsk`);
  - debits A's actual allowance by exactly one (no retraction; metadata,
    certificate, history and B are unchanged);
  - returns `fork answer (fork (fork A' B) (fork N X))`. Step 1's network and
    readout `X` are kept.
- Any failed stage returns `stem (fork R1 W)`.

`gfpk_fu_allraw`: for EVERY `Z1` and `W`, actual runs exist. Either step 1
refused; or step 1 is S/R from valid peers, and the result is one of:
- a bad request tag, refused;
- A's returned allowance is 0, refused;
- A's allowance is `m'+1`: the output carries the DERIVED answer
  `gtBool (decide (sA.choice = w))`, with `sA` the actual returned state, and
  A debited to `m'`.

## Capability persistence is observable

- `gfpk_seed_use`, `gfpk_seed_counterfactual`: same seeds, same network,
  allowance and request `w = true`; only the step-1 received bit `b1`
  differs. The composed answer is `tt` for `b1 = true` (the installed
  `choice = true` capability) and `leaf` for `b1 = false`.
- `gfpk_twin`, `gfpk_seed_twin`: the SAME ask program and request on the
  actual retraction of the SAME state (`gfpRetract`, one token lower) return
  `gtBool false`, and the frozen `gnpSignalRequest` agrees
  (`gfp_base_rejects_private`).
- `gfpk_ask_agrees`: on installed states, the answer equals the frozen
  `gnpSignalRequest w` output.

## Program-level obstruction (replaces prose)

- `gfpk_meta_ne`: `gnpSignalMeta c ≠ gnpRepeatMeta false` for BOTH choices.
  This is proved by executing both stored receipts on the same private pair
  and applying det.
- `gfpk_obstruction_A` / `_B`: `gfpwGate` refuses (`stem Z`) every input with
  an installed state of either choice in the A or B slot, for all other
  slots.

So an installed state cannot enter a second `gfpwGate` formation; it can be
admitted and used only through this new API. No claim is made about
`gfpFormRepair` on such inputs.

## Scope limits

- **CG3:** the guard covers ONLY the new API `gfpkFU`. Step 1's internal
  `gfpFRSelect` still runs the installed receipt unguarded inside the frozen
  formation. There is no trace or "no call" theorem.
- **Payment:** the payment is a decrement of the serialized unary allowance
  numeral. It is not funding, and it is not the EvalC count. EvalC counts are
  existential. No cost bound.
- **Trust:** `Z1` and `W` are caller-supplied. No authentication, provenance or
  replay prevention: the same `Z1` can be re-run, and an externally
  presented installed state that passes admission is used.
- **Coverage:** only A's capability is used, once. B is carried unchanged.
  There is no second formation after the use and no n-step persistence.
  Exclusivity is not stated, and refusals share `stem` tags.
- No axiom audit.

Imports only the compiled Readmit. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushReadmit

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## A Boolean `Then`: `tt` runs `G` on the same input, `leaf` gives `leaf` -/

def gfpkThenF (G : Tree) : Tree :=
  .fork (.fork gfpgKL (.fork (.fork G (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf))))
    (.fork .leaf (.fork .leaf .leaf))

def gfpkThen (C G : Tree) : Tree := .fork (.stem (gfbComp (gfpkThenF G) C)) Tree.idT

theorem gfpk_then_pass {C G Z R : Tree} {c k : Nat} (hc : Tree.EvalC C Z Tree.tt c)
    (hg : Tree.EvalC G Z R k) : Tree.EvalC (gfpkThen C G) Z R (c + k + 9) := by
  have hd : Tree.EvalC (gfpkThenF G) Tree.tt G 2 :=
    Tree.EvalC.tstem (Tree.EvalC.tleaf G (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) hg).cast (by omega)

theorem gfpk_then_refuse {C G Z : Tree} {c : Nat} (hc : Tree.EvalC C Z .leaf c) :
    Tree.EvalC (gfpkThen C G) Z .leaf (c + 9) := by
  have hd : Tree.EvalC (gfpkThenF G) .leaf gfpgKL 1 := Tree.EvalC.tleaf gfpgKL _ _
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) (gfpg_kl Z)).cast (by omega)

/-! ## The installed metadata is not the base metadata (executed distinguisher) -/

theorem gfpk_meta_ne (c : Bool) : gnpSignalMeta c ≠ gnpRepeatMeta false := by
  intro he
  unfold gnpSignalMeta gnpRepeatMeta at he
  have hr := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).2).2).1
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres c) gnpSignalMorph
    (gnpSignalDs c) (gnpSignalPrivateJ c) (gnpSignalPrivateD c)
  rw [gnpSignal_private_self c] at hu
  obtain ⟨v, hv⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres false) gnpForeignMorph
    (gnpRepeatForeignDs false) (gnpSignalPrivateJ c) (gnpSignalPrivateD c)
  have hm : check (gnpRepeatPres false) (gnpSignalPrivateJ c) (gnpSignalPrivateD c) = false :=
    gnpSignal_private_missing c
  rw [hm] at hv
  have hu' : Tree.EvalC (gnpRepeatReceipt false) (gnpSignalPrivatePair c) (gtBool true) u := by
    rw [← hr]
    exact hu
  exact absurd (gfp_gtBool_injective _ _ (Tree.EvalC.det hu' hv).1) (by decide)

/-! ## Installed-record recognizer (shape, metadata, numeral, tags) -/

def gfpkMetaKs : List Tree := [gnpSignalMeta false, gnpSignalMeta true]
def gfpkMetaTab : Tree := r15NetTableCode (gfprTT gfpkMetaKs)
def gfpkHead : Tree := gfprIfFork (gfprAP gfpkMetaTab gfpnIsNum)
def gfpkRec : Tree := gfprIfFork (gfprAP gfpkHead gfprBody)

def gfpkHeadOk : Tree → Bool
  | .fork m t => gfprKey gfpkMetaKs m && gfprIsNumB t
  | _ => false

def gfpkRecOk : Tree → Bool
  | .fork hd bd => gfpkHeadOk hd && gfprBodyOk bd
  | _ => false

theorem gfpk_head_exec (t : Tree) : ∃ c, Tree.EvalC gfpkHead t (gtBool (gfpkHeadOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork m n =>
    obtain ⟨_, hn⟩ := gfpr_isnum_exec n
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfpkMetaKs m) hn
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpk_rec_exec (t : Tree) : ∃ c, Tree.EvalC gfpkRec t (gtBool (gfpkRecOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a b =>
    obtain ⟨_, ha⟩ := gfpk_head_exec a
    obtain ⟨_, hb⟩ := gfpr_body_exec b
    obtain ⟨_, h⟩ := gfpr_ap ha hb
    exact ⟨_, gfpr_if_fork h⟩

/-- An installed-record envelope with RAW certificate trees. -/
def gfpkEnvCode (c : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) : Tree :=
  .fork (.fork (gnpSignalMeta c) (Tree.num t))
    (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode)))

theorem gfpk_meta_ok (c : Bool) : gfprKey gfpkMetaKs (gnpSignalMeta c) = true :=
  (gfpr_key_iff _ _).2 (by cases c <;> simp [gfpkMetaKs])

theorem gfpk_meta_mem (m : Tree) (h : gfprKey gfpkMetaKs m = true) : ∃ c, m = gnpSignalMeta c := by
  have hm := (gfpr_key_iff gfpkMetaKs m).1 h
  simp only [gfpkMetaKs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem gfpk_env_ok (c : Bool) (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    gfpkRecOk (gfpkEnvCode c t b D hist) = true := by
  show ((gfprKey gfpkMetaKs (gnpSignalMeta c) && gfprIsNumB (Tree.num t)) &&
    (gfprKey gfprJKs (gtJ (gnpReceivedJ b)) && gfprListOk (Tree.encEnv (hist.map gfprEntryCode)))) = true
  rw [gfpk_meta_ok, gfpr_isnumB_num, gfpr_j_ok, gfpr_list_ok_env]
  try rfl

theorem gfpk_rec_sound (R : Tree) (h : gfpkRecOk R = true) :
    ∃ c t b D hist, R = gfpkEnvCode c t b D hist := by
  cases R with
  | leaf => simp [gfpkRecOk] at h
  | stem u => simp [gfpkRecOk] at h
  | fork hd bd =>
    cases hd with
    | leaf => simp [gfpkRecOk, gfpkHeadOk] at h
    | stem u => simp [gfpkRecOk, gfpkHeadOk] at h
    | fork m n =>
      cases bd with
      | leaf => simp [gfpkRecOk, gfpkHeadOk, gfprBodyOk] at h
      | stem u => simp [gfpkRecOk, gfpkHeadOk, gfprBodyOk] at h
      | fork p hl =>
        change ((gfprKey gfpkMetaKs m && gfprIsNumB n) && (gfprPairOk p && gfprListOk hl)) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hm, hn⟩, hp, hlo⟩ := h
        obtain ⟨c, rfl⟩ := gfpk_meta_mem m hm
        obtain ⟨t, rfl⟩ := gfpr_isnumB_sound n hn
        obtain ⟨b, D, rfl⟩ := gfpr_pair_sound p hp
        obtain ⟨hist, rfl⟩ := gfpr_list_sound hl hlo
        exact ⟨c, t, b, D, hist, rfl⟩

/-- Round trip: an installed envelope with image certificates IS the returned
state code. -/
theorem gfpk_env_decode (c : Bool) (t : Nat) (b : Bool) (d : Deriv) (hs : List gnpRepeatEvidence) :
    gfpkEnvCode c t b (gtDeriv d) (hs.map gfprDecEv) = gnpSignalDataCode t ⟨c, b, d, hs⟩ := by
  change Tree.fork (Tree.fork (gnpSignalMeta c) (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode))) =
    Tree.fork (Tree.fork (gnpSignalMeta c) (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (gnpRepeatHistoryCode hs))
  rw [gfpr_hist_decode]

theorem gfpk_rec_ok_code (k : Nat) (s : gnpSignalData) : gfpkRecOk (gnpSignalDataCode k s) = true := by
  obtain ⟨c, b, d, hs⟩ := s
  have h := gfpk_env_ok c k b (gtDeriv d) (hs.map gfprDecEv)
  rw [gfpk_env_decode] at h
  exact h

theorem gfpk_base_meta_out : gnpRepeatMeta false ∉ gfpkMetaKs := by
  intro h
  simp only [gfpkMetaKs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · exact gfpk_meta_ne false h.symm
  · exact gfpk_meta_ne true h.symm

/-- A base (e.g. retracted) peer record fails the installed recognizer. -/
theorem gfpk_rec_base (t : Nat) (q : gnpSignalPeer) : gfpkRecOk (gnpSignalPeerCode t q) = false := by
  show ((gfprKey gfpkMetaKs (gnpRepeatMeta false) && gfprIsNumB (Tree.num t)) &&
    gfprBodyOk (.fork (r15NetProofPair (gnpReceivedJ q.request) q.certificate)
      (gnpRepeatHistoryCode q.history))) = false
  rw [gfpr_key_false gfpkMetaKs _ gfpk_base_meta_out]
  try rfl

/-! ## Certificate images on installed envelopes (CertGate's positional walk) -/

theorem gfpk_peerc_run (HD : Tree) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    ∃ bp, (∃ c, Tree.EvalC gfpcPeerC
        (.fork HD (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
        (gtBool bp) c) ∧ (bp = true ↔ gfpcCertsOK D hist) := by
  obtain ⟨bD, ⟨n, hn⟩, hi1⟩ := gfpe_deriv_exec D
  have ext := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcSnd HD (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
      (Tree.gcFst (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
    (Tree.gcSnd (gtJ (gnpReceivedJ b)) D)
  have h1 := r15NetCompose_cost ext hn
  obtain ⟨bH, k, hs, hi2⟩ := gfpc_hist_session hist true
  have hl := gfp_loop_exec hs
  have hx := gnpPairPrograms_exec
    (Tree.EvalC.k Tree.tt
      (.fork HD (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode)))))
    (r15NetCompose_cost
      (Tree.gcSnd HD (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
      (Tree.gcSnd (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
  have h2 := r15NetCompose_cost hx hl
  obtain ⟨ca, ha⟩ := gfpv_and bD bH
  refine ⟨bD && bH, ⟨_, r15NetCompose_cost (gnpPairPrograms_exec h1 h2) ha⟩, ?_⟩
  rw [Bool.and_eq_true, hi1, hi2]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, rfl, h.2⟩⟩

/-! ## Validity in the ACTUAL installed presentation -/

def gfpkValidB (s : gnpSignalData) : Bool :=
  check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate && s.history.all gfpvEvOk

theorem gfpk_valid_iff (s : gnpSignalData) : gfpkValidB s = true ↔ gnpSignalInvariant s := by
  show _ ↔ (check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate = true ∧
    ∀ e ∈ s.history, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true)
  simp [gfpkValidB, gfpvEvOk, List.all_eq_true]

def gfpkP0 : Tree := gtPres (gnpSignalPres false)
def gfpkP1 : Tree := gtPres (gnpSignalPres true)

/-- Executed presentation selection on the record's own choice tag. -/
def gfpkPresOf : Tree := .fork (.fork gfpkP0 (.fork .leaf gfpkP1)) .leaf

theorem gfpk_pres_of (c : Bool) : ∃ k, Tree.EvalC gfpkPresOf (gtBool c) (gtPres (gnpSignalPres c)) k := by
  cases c
  · exact ⟨1, Tree.EvalC.tleaf gfpkP0 (.fork .leaf gfpkP1) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k gfpkP1 .leaf)⟩

/-- The choice tag: first component of the metadata. -/
def gfpkGetTag : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)

def gfpkCur : Tree :=
  gfbComp gxCheckT (gnpPairPrograms (gfbComp gfpkPresOf gfpkGetTag) (gfbComp Tree.fstT Tree.sndT))

theorem gfpk_cur (t : Nat) (s : gnpSignalData) :
    ∃ c, Tree.EvalC gfpkCur (gnpSignalDataCode t s)
      (gtBool (check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate)) c := by
  obtain ⟨m, hm, _⟩ := gcCheckT_upper (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate
  obtain ⟨cp, hp⟩ := gfpk_pres_of s.choice
  have hg : Tree.EvalC gfpkGetTag (gnpSignalDataCode t s) (gtBool s.choice) 13 :=
    r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)) (Tree.gcFst _ _)
  have hq : Tree.EvalC (gfbComp Tree.fstT Tree.sndT) (gnpSignalDataCode t s)
      (r15NetProofPair (gnpReceivedJ s.bit) s.certificate) 11 :=
    r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcFst _ _)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec (r15NetCompose_cost hg hp) hq) hm⟩

theorem gfpk_hist (t : Nat) (s : gnpSignalData) :
    ∃ c, Tree.EvalC gfpvHist (gnpSignalDataCode t s) (gtBool (s.history.all gfpvEvOk)) c := by
  obtain ⟨k, hk⟩ := gfpv_hist_session s.history true
  have hl := gfp_loop_exec hk
  have hx : Tree.EvalC (gnpPairPrograms (.fork .leaf Tree.tt) (gfbComp Tree.sndT Tree.sndT))
      (gnpSignalDataCode t s) (.fork Tree.tt (gnpRepeatHistoryCode s.history)) (1 + (6 + 6 + 2) + 5) :=
    gnpPairPrograms_exec (Tree.EvalC.k Tree.tt _) (r15NetCompose_cost (Tree.gcSnd _ _) (Tree.gcSnd _ _))
  exact ⟨_, r15NetCompose_cost hx hl⟩

def gfpkValid : Tree := gfbComp gfpvAnd (gnpPairPrograms gfpkCur gfpvHist)

theorem gfpk_valid_exec (t : Nat) (s : gnpSignalData) :
    ∃ c, Tree.EvalC gfpkValid (gnpSignalDataCode t s) (gtBool (gfpkValidB s)) c := by
  obtain ⟨c1, h1⟩ := gfpk_cur t s
  obtain ⟨c2, h2⟩ := gfpk_hist t s
  obtain ⟨c3, h3⟩ := gfpv_and (check (gnpSignalPres s.choice) (gnpReceivedJ s.bit) s.certificate)
    (s.history.all gfpvEvOk)
  exact ⟨_, r15NetCompose_cost (gnpPairPrograms_exec h1 h2) h3⟩

/-! ## The admission program and its all-raw classification -/

def gfpkAdmit : Tree := gfpkThen gfpkRec (gfpkThen gfpcPeerC gfpkValid)

abbrev gfpkAdmitted (D : Tree) : Prop :=
  ∃ (k : Nat) (s : gnpSignalData), D = gnpSignalDataCode k s ∧ gnpSignalInvariant s

theorem gfpk_admit_code (k : Nat) (s : gnpSignalData) :
    ∃ c, Tree.EvalC gfpkAdmit (gnpSignalDataCode k s) (gtBool (gfpkValidB s)) c := by
  obtain ⟨c1, h1⟩ := gfpk_rec_exec (gnpSignalDataCode k s)
  rw [gfpk_rec_ok_code] at h1
  obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gnpSignalMeta s.choice) (Tree.num k)) s.bit
    (gtDeriv s.certificate) (s.history.map gfprDecEv)
  have hb : bp = true := hi.2 (gfpc_certs_code s.certificate s.history)
  rw [hb, gfpr_hist_decode] at h2
  obtain ⟨c3, h3⟩ := gfpk_valid_exec k s
  exact ⟨_, gfpk_then_pass h1 (gfpk_then_pass h2 h3)⟩

theorem gfpk_admit_exec (D : Tree) :
    ∃ b c, Tree.EvalC gfpkAdmit D (gtBool b) c ∧ (b = true → gfpkAdmitted D) := by
  obtain ⟨c1, h1⟩ := gfpk_rec_exec D
  cases hr : gfpkRecOk D with
  | false =>
    rw [hr] at h1
    exact ⟨false, _, gfpk_then_refuse h1, fun h => absurd h (by decide)⟩
  | true =>
    rw [hr] at h1
    obtain ⟨ch, t, bj, Dc, hist, rfl⟩ := gfpk_rec_sound D hr
    obtain ⟨bp, ⟨c2, h2⟩, hi⟩ := gfpk_peerc_run (.fork (gnpSignalMeta ch) (Tree.num t)) bj Dc hist
    cases bp with
    | false =>
      exact ⟨false, _, gfpk_then_pass h1 (gfpk_then_refuse h2), fun h => absurd h (by decide)⟩
    | true =>
      obtain ⟨d, hs, rfl, rfl⟩ := gfpc_certs_decode Dc hist (hi.1 rfl)
      rw [gfpr_hist_decode] at h2
      rw [gfpk_env_decode] at h1 ⊢
      obtain ⟨c3, h3⟩ := gfpk_valid_exec t ⟨ch, bj, d, hs⟩
      exact ⟨gfpkValidB ⟨ch, bj, d, hs⟩, _, gfpk_then_pass h1 (gfpk_then_pass h2 h3),
        fun h => ⟨t, ⟨ch, bj, d, hs⟩, rfl, (gfpk_valid_iff _).1 h⟩⟩

/-- ALL-RAW CLASSIFICATION of installed-state admission. -/
theorem gfpk_admit_iff (D : Tree) :
    ∃ b c, Tree.EvalC gfpkAdmit D (gtBool b) c ∧ (b = true ↔ gfpkAdmitted D) := by
  obtain ⟨b, c, h, hs⟩ := gfpk_admit_exec D
  refine ⟨b, c, h, hs, ?_⟩
  rintro ⟨k, s, rfl, hinv⟩
  obtain ⟨c', h'⟩ := gfpk_admit_code k s
  rw [(gfpk_valid_iff s).2 hinv] at h'
  exact gfp_gtBool_injective _ _ (Tree.EvalC.det h h').1

theorem gfpk_admit_ok (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) :
    ∃ c, Tree.EvalC gfpkAdmit (gnpSignalDataCode k s) Tree.tt c := by
  obtain ⟨c, hc⟩ := gfpk_admit_code k s
  rw [(gfpk_valid_iff s).2 h] at hc
  exact ⟨c, hc⟩

theorem gfpk_admit_invalid (k : Nat) (s : gnpSignalData) (h : ¬ gnpSignalInvariant s) :
    ∃ c, Tree.EvalC gfpkAdmit (gnpSignalDataCode k s) .leaf c := by
  obtain ⟨c, hc⟩ := gfpk_admit_code k s
  cases hv : gfpkValidB s with
  | false =>
    rw [hv] at hc
    exact ⟨c, hc⟩
  | true => exact absurd ((gfpk_valid_iff s).1 hv) h

/-- A base (retracted) record is not admitted as an installed state. -/
theorem gfpk_admit_base (t : Nat) (q : gnpSignalPeer) :
    ∃ c, Tree.EvalC gfpkAdmit (gnpSignalPeerCode t q) .leaf c := by
  obtain ⟨c, h⟩ := gfpk_rec_exec (gnpSignalPeerCode t q)
  rw [gfpk_rec_base] at h
  exact ⟨_, gfpk_then_refuse h⟩

/-- An installed state whose current certificate is `.teleNil` is invalid and
refused (image syntax is not validity). -/
def gfpkBadState (c b : Bool) : gnpSignalData := ⟨c, b, .teleNil, []⟩

theorem gfpk_bad_invalid (c b : Bool) : ¬ gnpSignalInvariant (gfpkBadState c b) := by
  intro h
  have h1 : check (gnpSignalPres c) (gnpReceivedJ b) Deriv.teleNil = true := h.1
  have h0 : check (gnpSignalPres c) (gnpReceivedJ b) Deriv.teleNil = false := by
    cases c <;> cases b <;> first | rfl | decide +kernel
  rw [h0] at h1
  cases h1

theorem gfpk_bad_refused (c b : Bool) (k : Nat) :
    ∃ n, Tree.EvalC gfpkAdmit (gnpSignalDataCode k (gfpkBadState c b)) .leaf n :=
  gfpk_admit_invalid k _ (gfpk_bad_invalid c b)

/-! ## Using the ACTUAL installed receipt on a runtime private request -/

def gfpkReqOf : Tree :=
  .fork (.fork (gnpSignalPrivatePair false) (.fork .leaf (gnpSignalPrivatePair true))) .leaf

theorem gfpk_req_of (w : Bool) : ∃ k, Tree.EvalC gfpkReqOf (gtBool w) (gnpSignalPrivatePair w) k := by
  cases w
  · exact ⟨1, Tree.EvalC.tleaf (gnpSignalPrivatePair false) (.fork .leaf (gnpSignalPrivatePair true)) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k (gnpSignalPrivatePair true) .leaf)⟩

/-- On `fork D W`: the receipt stored IN `D` applied to the request selected by `W`. -/
def gfpkAsk : Tree := .fork (.stem (gfbComp gnpSignalGetReceipt Tree.fstT)) (gfbComp gfpkReqOf Tree.sndT)

theorem gfpk_ask_installed (t : Nat) (s : gnpSignalData) (w : Bool) :
    ∃ c, Tree.EvalC gfpkAsk (.fork (gnpSignalDataCode t s) (gtBool w)) (gtBool (decide (s.choice = w))) c := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres s.choice)
    gnpSignalMorph (gnpSignalDs s.choice) (gnpSignalPrivateJ w) (gnpSignalPrivateD w)
  rw [gnpSignal_private_check] at hu
  obtain ⟨kr, hr⟩ := gfpk_req_of w
  have hx := r15NetCompose_cost (Tree.gcFst (gnpSignalDataCode t s) (gtBool w)) (gnpSignal_get_receipt s t)
  have hy := r15NetCompose_cost (Tree.gcSnd (gnpSignalDataCode t s) (gtBool w)) hr
  exact ⟨_, Tree.EvalC.s hx hy hu⟩

/-- The same ask on a BASE record (e.g. the retracted state) is rejected. -/
theorem gfpk_ask_base (t : Nat) (q : gnpSignalPeer) (w : Bool) :
    ∃ c, Tree.EvalC gfpkAsk (.fork (gnpSignalPeerCode t q) (gtBool w)) (gtBool false) c := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres false) gnpForeignMorph
    (gnpRepeatForeignDs false) (gnpSignalPrivateJ w) (gnpSignalPrivateD w)
  have hm : check (gnpRepeatPres false) (gnpSignalPrivateJ w) (gnpSignalPrivateD w) = false :=
    gnpSignal_private_missing w
  rw [hm] at hu
  obtain ⟨kr, hr⟩ := gfpk_req_of w
  have hx := r15NetCompose_cost (Tree.gcFst (gnpSignalPeerCode t q) (gtBool w))
    (gnpRepeat_get_receipt false q.request t q.certificate q.history)
  have hy := r15NetCompose_cost (Tree.gcSnd (gnpSignalPeerCode t q) (gtBool w)) hr
  exact ⟨_, Tree.EvalC.s hx hy hu⟩

theorem gfpk_ask_agrees (t : Nat) (s : gnpSignalData) (w : Bool) :
    ∃ c c', Tree.EvalC gfpkAsk (.fork (gnpSignalDataCode t s) (gtBool w)) (gtBool (decide (s.choice = w))) c ∧
      Tree.EvalC (gnpSignalRequest w) (gnpSignalDataCode t s) (gtBool (decide (s.choice = w))) c' := by
  obtain ⟨c, h⟩ := gfpk_ask_installed t s w
  obtain ⟨c', h'⟩ := gnpSignal_request_exec s t w
  exact ⟨c, _, h, h'⟩

/-! ## Allowance test, debit and the serve stage -/

/-- `tt` on a nonzero unary numeral (`stem`), `leaf` on `leaf`. -/
def gfpkPos : Tree := .fork (.fork .leaf (.fork .leaf Tree.tt)) (.fork .leaf (.fork .leaf .leaf))

theorem gfpk_pos_zero : Tree.EvalC gfpkPos (Tree.num 0) .leaf 1 := Tree.EvalC.tleaf _ _ _

theorem gfpk_pos_succ (n : Nat) : Tree.EvalC gfpkPos (Tree.num (n + 1)) Tree.tt 2 :=
  Tree.EvalC.tstem (Tree.EvalC.k Tree.tt (Tree.num n))

/-- Predecessor on a `stem`. -/
def gfpkPred : Tree := .fork (.fork .leaf Tree.idT) .leaf

theorem gfpk_pred (u : Tree) : Tree.EvalC gfpkPred (.stem u) u 5 := Tree.EvalC.tstem (gtiI_run u)

theorem gfpk_getA (DA DB T W : Tree) : Tree.EvalC gfpqGetA (.fork (.fork (.fork DA DB) T) W) DA 13 :=
  r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)) (Tree.gcFst _ _)

/-- The actual allowance field of the A state. -/
def gfpkGetTok : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT gfpqGetA)

theorem gfpk_get_tok (m : Nat) (s : gnpSignalData) (DB T W : Tree) :
    Tree.EvalC gfpkGetTok (.fork (.fork (.fork (gnpSignalDataCode m s) DB) T) W) (Tree.num m) 26 :=
  r15NetCompose_cost (r15NetCompose_cost (gfpk_getA (gnpSignalDataCode m s) DB T W) (Tree.gcFst _ _))
    (Tree.gcSnd _ _)

/-- A's record with its allowance decremented; everything else copied. -/
def gfpkDebitA : Tree :=
  gnpPairPrograms
    (gnpPairPrograms (gfbComp Tree.fstT (gfbComp Tree.fstT gfpqGetA)) (gfbComp gfpkPred gfpkGetTok))
    (gfbComp Tree.sndT gfpqGetA)

def gfpkAnswer : Tree := gfbComp gfpkAsk (gnpPairPrograms gfpqGetA Tree.sndT)

/-- `fork (fork (fork A B) T) W ↦ fork answer (fork (fork A' B) T)`. -/
def gfpkServe : Tree :=
  gnpPairPrograms gfpkAnswer
    (gnpPairPrograms (gnpPairPrograms gfpkDebitA gfpqGetB) (gfbComp Tree.sndT Tree.fstT))

theorem gfpk_serve_gen {M u B DB T W Ans : Tree} {ka : Nat}
    (ha : Tree.EvalC gfpkAsk (.fork (.fork (.fork M (.stem u)) B) W) Ans ka) :
    ∃ c, Tree.EvalC gfpkServe (.fork (.fork (.fork (.fork (.fork M (.stem u)) B) DB) T) W)
      (.fork Ans (.fork (.fork (.fork (.fork M u) B) DB) T)) c := by
  have hR := Tree.gcFst (.fork (.fork (.fork (.fork M (.stem u)) B) DB) T) W
  have hS := r15NetCompose_cost hR (Tree.gcFst (.fork (.fork (.fork M (.stem u)) B) DB) T)
  have hA := r15NetCompose_cost hS (Tree.gcFst (.fork (.fork M (.stem u)) B) DB)
  have hB := r15NetCompose_cost hS (Tree.gcSnd (.fork (.fork M (.stem u)) B) DB)
  have hT := r15NetCompose_cost hR (Tree.gcSnd (.fork (.fork (.fork M (.stem u)) B) DB) T)
  have hW := Tree.gcSnd (.fork (.fork (.fork (.fork M (.stem u)) B) DB) T) W
  have hAns := r15NetCompose_cost (gnpPairPrograms_exec hA hW) ha
  have hH := r15NetCompose_cost hA (Tree.gcFst (.fork M (.stem u)) B)
  have hM := r15NetCompose_cost hH (Tree.gcFst M (.stem u))
  have hTok := r15NetCompose_cost hH (Tree.gcSnd M (.stem u))
  have hP := r15NetCompose_cost hTok (gfpk_pred u)
  have hBody := r15NetCompose_cost hA (Tree.gcSnd (.fork M (.stem u)) B)
  have hDA := gnpPairPrograms_exec (gnpPairPrograms_exec hM hP) hBody
  exact ⟨_, gnpPairPrograms_exec hAns (gnpPairPrograms_exec (gnpPairPrograms_exec hDA hB) hT)⟩

theorem gfpk_serve (k : Nat) (s : gnpSignalData) (DB T : Tree) (w : Bool) :
    ∃ c, Tree.EvalC gfpkServe (.fork (.fork (.fork (gnpSignalDataCode (k + 1) s) DB) T) (gtBool w))
      (.fork (gtBool (decide (s.choice = w))) (.fork (.fork (gnpSignalDataCode k s) DB) T)) c := by
  obtain ⟨ka, ha⟩ := gfpk_ask_installed (k + 1) s w
  have ha' : Tree.EvalC gfpkAsk
      (.fork (.fork (.fork (gnpSignalMeta s.choice) (.stem (Tree.num k)))
        (.fork (r15NetProofPair (gnpReceivedJ s.bit) s.certificate) (gnpRepeatHistoryCode s.history)))
        (gtBool w))
      (gtBool (decide (s.choice = w))) ka := ha
  exact gfpk_serve_gen (DB := DB) (T := T) ha'

/-! ## The gated use after an actual formation -/

def gfpkAdmA : Tree := gfbComp gfpkAdmit gfpqGetA
def gfpkTagW : Tree := gfbComp gfprTagTab Tree.sndT
def gfpkPosA : Tree := gfbComp gfpkPos gfpkGetTok

def gfpkAfter : Tree := gfpcIf gfpqShape (gfpcIf gfpkAdmA (gfpcIf gfpkTagW (gfpcIf gfpkPosA gfpkServe)))

/-- Input `fork Z1 W`. -/
def gfpkFU : Tree := gfbComp gfpkAfter gfpqFirst

theorem gfpk_fu_exec {Z1 W R1 O : Tree} {c1 a : Nat} (h1 : Tree.EvalC gfpwGate Z1 R1 c1)
    (ha : Tree.EvalC gfpkAfter (.fork R1 W) O a) : Tree.EvalC gfpkFU (.fork Z1 W) O (c1 + a + 18) := by
  have hf := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst Z1 W) h1) (Tree.gcSnd Z1 W)
  exact (r15NetCompose_cost hf ha).cast (by omega)

theorem gfpk_fu_unique {I O O' : Tree} {c c' : Nat} (h : Tree.EvalC gfpkFU I O c)
    (h' : Tree.EvalC gfpkFU I O' c') : O = O' :=
  (Tree.EvalC.det h h').1

theorem gfpk_tag_sound (W : Tree) (h : gfprKey gfprTagKs W = true) : ∃ w, W = gtBool w := by
  have hm := (gfpr_key_iff gfprTagKs W).1 h
  simp only [gfprTagKs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

/-- On an S/R output from valid peers, the shape guard and the installed-state
admission of the ACTUAL returned A state both pass. -/
theorem gfpk_after_pre (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (N2 X W : Tree) :
    (∃ c, Tree.EvalC gfpqShape (.fork (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) W) Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpkAdmA (.fork (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) W) Tree.tt c) := by
  obtain ⟨_, _, _, _, _, hfA, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
  obtain ⟨ca, hadm⟩ := gfpk_admit_ok m (gfpSessionFinal pA pB a1 b1 rs).1 hfA
  exact ⟨⟨_, gfpq_shape_fork _ _ W⟩,
    ⟨_, r15NetCompose_cost (gfpk_getA (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
      (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) (.fork N2 X) W) hadm⟩⟩

theorem gfpk_after_served (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (N2 X : Tree) (w : Bool) :
    ∃ c, Tree.EvalC gfpkAfter (.fork (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) n) (.fork N2 X)) (gtBool w))
      (.fork (gtBool (decide ((gfpSessionFinal pA pB a1 b1 rs).1.choice = w)))
        (.fork (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
          (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) (.fork N2 X))) c := by
  obtain ⟨⟨c0, hS⟩, ⟨c1, hAd⟩⟩ := gfpk_after_pre pA pB hA hB a1 b1 rs (m + 1) n N2 X (gtBool w)
  have hTag := r15NetCompose_cost
    (Tree.gcSnd (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) n) (.fork N2 X)) (gtBool w))
    (gfpr_tab gfprTagKs (gtBool w))
  rw [gfpr_tag_ok] at hTag
  have hP := r15NetCompose_cost
    (gfpk_get_tok (m + 1) (gfpSessionFinal pA pB a1 b1 rs).1
      (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) (.fork N2 X) (gtBool w))
    (gfpk_pos_succ m)
  obtain ⟨cs, hsv⟩ := gfpk_serve m (gfpSessionFinal pA pB a1 b1 rs).1
    (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) (.fork N2 X) w
  exact ⟨_, gfpc_if_pass hS (gfpc_if_pass hAd (gfpc_if_pass hTag (gfpc_if_pass hP hsv)))⟩

theorem gfpk_after_exhausted (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (n : Nat) (N2 X : Tree) (w : Bool) :
    ∃ c, Tree.EvalC gfpkAfter (.fork (.fork (gfpFRSession pA pB a1 b1 rs 0 n) (.fork N2 X)) (gtBool w))
      (.stem (.fork (.fork (gfpFRSession pA pB a1 b1 rs 0 n) (.fork N2 X)) (gtBool w))) c := by
  obtain ⟨⟨c0, hS⟩, ⟨c1, hAd⟩⟩ := gfpk_after_pre pA pB hA hB a1 b1 rs 0 n N2 X (gtBool w)
  have hTag := r15NetCompose_cost
    (Tree.gcSnd (.fork (gfpFRSession pA pB a1 b1 rs 0 n) (.fork N2 X)) (gtBool w))
    (gfpr_tab gfprTagKs (gtBool w))
  rw [gfpr_tag_ok] at hTag
  have hP := r15NetCompose_cost
    (gfpk_get_tok 0 (gfpSessionFinal pA pB a1 b1 rs).1
      (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2) (.fork N2 X) (gtBool w))
    gfpk_pos_zero
  exact ⟨_, gfpc_if_pass hS (gfpc_if_pass hAd (gfpc_if_pass hTag (gfpc_if_refuse hP)))⟩

theorem gfpk_after_badreq (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (N2 X W : Tree)
    (hW : gfprKey gfprTagKs W = false) :
    ∃ c, Tree.EvalC gfpkAfter (.fork (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) W)
      (.stem (.fork (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) W)) c := by
  obtain ⟨⟨c0, hS⟩, ⟨c1, hAd⟩⟩ := gfpk_after_pre pA pB hA hB a1 b1 rs m n N2 X W
  have hTag := r15NetCompose_cost
    (Tree.gcSnd (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) W) (gfpr_tab gfprTagKs W)
  rw [hW] at hTag
  exact ⟨_, gfpc_if_pass hS (gfpc_if_pass hAd (gfpc_if_refuse hTag))⟩

/-- ALL-RAW: for every `Z1` and `W`, the formation-then-use tree runs, and its
output is classified. On the funded branch the answer is DERIVED from the
actual returned A state, before any retraction. -/
theorem gfpk_fu_allraw (Z1 W : Tree) :
    ∃ R1 c1 O c, Tree.EvalC gfpwGate Z1 R1 c1 ∧ Tree.EvalC gfpkFU (.fork Z1 W) O c ∧
      gfpqAllOut Z1 R1 ∧
      ((R1 = .stem Z1 ∧ O = .stem (.fork R1 W)) ∨
       (∃ pA pB a1 b1 rs m n N2 X, gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
          R1 = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X) ∧
          (((¬ ∃ w, W = gtBool w) ∧ O = .stem (.fork R1 W)) ∨
           (∃ w, W = gtBool w ∧
             ((m = 0 ∧ O = .stem (.fork R1 W)) ∨
              (∃ m', m = m' + 1 ∧
                O = .fork (gtBool (decide ((gfpSessionFinal pA pB a1 b1 rs).1.choice = w)))
                  (.fork (.fork (gnpSignalDataCode m' (gfpSessionFinal pA pB a1 b1 rs).1)
                    (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) (.fork N2 X)))))))) := by
  obtain ⟨R1, c1, h1, hout1⟩ := gfpw_allraw Z1
  rcases gfpq_out_cases hout1 with hR | ⟨pA, pB, a1, b1, rs, m, n, N2, X, hA, hB, hR, _⟩
  · subst hR
    have ha : Tree.EvalC gfpkAfter (.fork (.stem Z1) W) (.stem (.fork (.stem Z1) W)) (13 + 9) :=
      gfpc_if_refuse (gfpq_shape_stem Z1 W)
    exact ⟨_, c1, _, _, h1, gfpk_fu_exec h1 ha, hout1, Or.inl ⟨rfl, rfl⟩⟩
  · subst hR
    cases hk : gfprKey gfprTagKs W with
    | false =>
      obtain ⟨a, ha⟩ := gfpk_after_badreq pA pB hA hB a1 b1 rs m n N2 X W hk
      refine ⟨_, c1, _, _, h1, gfpk_fu_exec h1 ha, hout1,
        Or.inr ⟨pA, pB, a1, b1, rs, m, n, N2, X, hA, hB, rfl, Or.inl ⟨?_, rfl⟩⟩⟩
      rintro ⟨w, rfl⟩
      rw [gfpr_tag_ok] at hk
      exact absurd hk (by decide)
    | true =>
      obtain ⟨w, rfl⟩ := gfpk_tag_sound W hk
      cases m with
      | zero =>
        obtain ⟨a, ha⟩ := gfpk_after_exhausted pA pB hA hB a1 b1 rs n N2 X w
        exact ⟨_, c1, _, _, h1, gfpk_fu_exec h1 ha, hout1,
          Or.inr ⟨pA, pB, a1, b1, rs, 0, n, N2, X, hA, hB, rfl, Or.inr ⟨w, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩
      | succ m' =>
        obtain ⟨a, ha⟩ := gfpk_after_served pA pB hA hB a1 b1 rs m' n N2 X w
        exact ⟨_, c1, _, _, h1, gfpk_fu_exec h1 ha, hout1,
          Or.inr ⟨pA, pB, a1, b1, rs, m' + 1, n, N2, X, hA, hB, rfl, Or.inr ⟨w, rfl, Or.inr ⟨m', rfl, rfl⟩⟩⟩⟩

/-- Funded: from valid peers, step 1 is S or R (derived), and the composed
output carries the DERIVED answer of the actual returned capability. -/
theorem gfpk_use_funded (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) (w : Bool) :
    ∃ N2 X c1 c,
      Tree.EvalC gfpwGate (.fork (gfpFRInput pA pB a1 b1 rs (m + 1) n) (gfpNetCode f0 f1 f2 tn))
        (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) n) (.fork N2 X)) c1 ∧
      gfpqSR f0 f1 f2 tn (gfpLastPair (a1, b1) rs).2 N2 X ∧
      Tree.EvalC gfpkFU
        (.fork (.fork (gfpFRInput pA pB a1 b1 rs (m + 1) n) (gfpNetCode f0 f1 f2 tn)) (gtBool w))
        (.fork (gtBool (decide ((gfpSessionFinal pA pB a1 b1 rs).1.choice = w)))
          (.fork (.fork (gnpSignalDataCode m (gfpSessionFinal pA pB a1 b1 rs).1)
            (gnpSignalDataCode n (gfpSessionFinal pA pB a1 b1 rs).2)) (.fork N2 X))) c := by
  obtain ⟨N2, X, c1, h1, hsr⟩ := gfpq_first pA pB hA hB a1 b1 rs (m + 1) n f0 f1 f2 tn
  obtain ⟨a, ha⟩ := gfpk_after_served pA pB hA hB a1 b1 rs m n N2 X w
  exact ⟨N2, X, c1, _, h1, hsr, gfpk_fu_exec h1 ha⟩

/-! ## Seed instances, counterfactual and twin -/

theorem gfpk_seed_choice (a1 b1 : Bool) :
    (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 []).1.choice = b1 := rfl

theorem gfpk_seed_use (a1 b1 w : Bool) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    ∃ R c, Tree.EvalC gfpkFU
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 b1 [] (m + 1) n)
        (gfpNetCode f0 f1 f2 tn)) (gtBool w))
      (.fork (gtBool (decide (b1 = w))) R) c := by
  obtain ⟨_, _, _, c, _, _, h⟩ := gfpk_use_funded _ _ (gnpSignal_peer_seed_valid false)
    (gnpSignal_peer_seed_valid true) a1 b1 [] m n f0 f1 f2 tn w
  rw [gfpk_seed_choice] at h
  exact ⟨_, c, h⟩

/-- Same seeds, network, allowance and request (`w = true`); only the step-1
received bit differs. The composed answer follows the actual returned
capability. -/
theorem gfpk_seed_counterfactual (a1 : Bool) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    (∃ R c, Tree.EvalC gfpkFU
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] (m + 1) n)
        (gfpNetCode f0 f1 f2 tn)) (gtBool true)) (.fork Tree.tt R) c) ∧
    (∃ R c, Tree.EvalC gfpkFU
      (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 false [] (m + 1) n)
        (gfpNetCode f0 f1 f2 tn)) (gtBool true)) (.fork .leaf R) c) :=
  ⟨gfpk_seed_use a1 true true m n f0 f1 f2 tn, gfpk_seed_use a1 false true m n f0 f1 f2 tn⟩

/-- Twin: the same ask on the admitted state and on the actual retraction of
the same state, one token lower. -/
theorem gfpk_twin (s : gnpSignalData) (h : gnpSignalInvariant s) (m : Nat) (w : Bool) :
    (∃ c, Tree.EvalC gfpkAdmit (gnpSignalDataCode (m + 1) s) Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpkAsk (.fork (gnpSignalDataCode (m + 1) s) (gtBool w))
      (gtBool (decide (s.choice = w))) c) ∧
    (∃ k, Tree.EvalC gfpRetract (gnpSignalDataCode (m + 1) s) (gnpSignalPeerCode m (gfpRetractPeer s)) k) ∧
    (∃ c, Tree.EvalC gfpkAdmit (gnpSignalPeerCode m (gfpRetractPeer s)) .leaf c) ∧
    (∃ c, Tree.EvalC gfpkAsk (.fork (gnpSignalPeerCode m (gfpRetractPeer s)) (gtBool w)) (gtBool false) c) ∧
    (∃ c, Tree.EvalC (gnpSignalRequest w) (gnpSignalPeerCode m (gfpRetractPeer s)) (gtBool false) c) :=
  ⟨gfpk_admit_ok (m + 1) s h, gfpk_ask_installed (m + 1) s w, gfp_retract_data_exec s m h.1,
    gfpk_admit_base m (gfpRetractPeer s), gfpk_ask_base m (gfpRetractPeer s) w,
    gfp_base_rejects_private (gfpRetractPeer s) m w⟩

/-- Seed: the returned `choice = true` A state serves the private request
`true`; its actual retraction does not. -/
theorem gfpk_seed_twin (a1 : Bool) (m : Nat) :
    (∃ c, Tree.EvalC gfpkAsk
      (.fork (gnpSignalDataCode (m + 1)
        (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).1) (gtBool true))
      Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpkAsk
      (.fork (gnpSignalPeerCode m (gfpRetractPeer
        (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).1)) (gtBool true))
      .leaf c) := by
  obtain ⟨_, _, _, _, _, hfA, _⟩ := gfp_driver_exec _ _ (gnpSignal_peer_seed_valid false)
    (gnpSignal_peer_seed_valid true) a1 true [] 0 0
  obtain ⟨_, h1, _, _, h2, _⟩ := gfpk_twin _ hfA m true
  rw [gfpk_seed_choice] at h1
  exact ⟨h1, h2⟩

/-! ## Program-level obstruction for the base formation gate -/

theorem gfpk_rec_installed_out (k : Nat) (s : gnpSignalData) :
    gfprRecOk (gnpSignalDataCode k s) = false := by
  have hn : gnpSignalMeta s.choice ∉ gfprMetaKs := by
    intro h
    simp only [gfprMetaKs, List.mem_singleton] at h
    exact gfpk_meta_ne s.choice h
  show ((gfprKey gfprMetaKs (gnpSignalMeta s.choice) && gfprIsNumB (Tree.num k)) &&
    gfprBodyOk (.fork (r15NetProofPair (gnpReceivedJ s.bit) s.certificate)
      (gnpRepeatHistoryCode s.history))) = false
  rw [gfpr_key_false gfprMetaKs _ hn]
  try rfl

/-- `gfpwGate` refuses EVERY input carrying an installed state (either
choice) in the A slot. -/
theorem gfpk_obstruction_A (k : Nat) (s : gnpSignalData) (DB L N : Tree) :
    ∃ c, Tree.EvalC gfpwGate (.fork (.fork (.fork (gnpSignalDataCode k s) DB) L) N)
      (.stem (.fork (.fork (.fork (gnpSignalDataCode k s) DB) L) N)) c := by
  obtain ⟨c, hc⟩ := gfpr_z_exec (.fork (.fork (.fork (gnpSignalDataCode k s) DB) L) N)
  have hz : gfprZOk (.fork (.fork (.fork (gnpSignalDataCode k s) DB) L) N) = false := by
    show (gfprRecOk (gnpSignalDataCode k s) && gfprRecOk DB) = false
    rw [gfpk_rec_installed_out]
    try rfl
  rw [hz] at hc
  exact ⟨_, gfpc_if_refuse hc⟩

/-- ... and in the B slot. -/
theorem gfpk_obstruction_B (k : Nat) (s : gnpSignalData) (DA L N : Tree) :
    ∃ c, Tree.EvalC gfpwGate (.fork (.fork (.fork DA (gnpSignalDataCode k s)) L) N)
      (.stem (.fork (.fork (.fork DA (gnpSignalDataCode k s)) L) N)) c := by
  obtain ⟨c, hc⟩ := gfpr_z_exec (.fork (.fork (.fork DA (gnpSignalDataCode k s)) L) N)
  have hz : gfprZOk (.fork (.fork (.fork DA (gnpSignalDataCode k s)) L) N) = false := by
    show (gfprRecOk DA && gfprRecOk (gnpSignalDataCode k s)) = false
    rw [gfpk_rec_installed_out, Bool.and_false]
  rw [hz] at hc
  exact ⟨_, gfpc_if_refuse hc⟩

end Gat
end TreeCalculus
