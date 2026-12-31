/-
# N5 lane 2: certificate-slot gate before any original checker call

The single gate-composition layer proposed by DerivImage review R1 (RP1). It
adds a DISTINCT program `gfpcGate`. RawPeer's `gfprZ`, DerivImage's
`gfpeDerivT`, PeerGate's `gfpvGate` and everything below are unchanged.

## Checker call sites (inspected)

In the owned chain, the original checker `gxCheckT` is applied ONLY in
PeerGate:
- `gfpvCur` checks the current pair `fork (gtPres P0) (fork J D)`;
- `gfpvEv` checks each history entry, as `fork (presOf tag) (fork J' D')`.
Both receive `gtEnc P J d` exactly when the certificate slots `D` and `D'` are
`gtDeriv` images, with `J`, `J'` and the tag pinned by the RawPeer envelope.

## Program

`gfpcGate = If gfprZ (If gfpcCert gfpvGate)`. Each `If C G` runs `C` on the
input:
- `tt` applies `G` to the SAME input;
- `leaf` selects the program `leaf`, so the output is `stem Z`, the
  established refusal shape.

`gfpcCert` runs only after the envelope passes. It contains no `gxCheckT`.
For BOTH peer records `fork (fork M T) (fork (fork J D) H)`, it runs:
- the compiled `gfpeDerivT` on the current certificate `D`;
- the compiled loop `gfpLoop gfpcStep` over the history spine `H`, running
  `gfpeDerivT` on EVERY entry certificate;
all combined by the executed AND.

## Evidence

- `gfpc_cert_run`: on every envelope input, the executed certificate check
  returns `tt` iff all current and history certificate trees of both peers
  are `gtDeriv` images.
- `gfpc_record_iff`: an envelope is an encoded peer record
  (`gnpSignalPeerCode t p`) IFF its certificate trees are all images. This is
  the exact boundary of the encoder: the envelope admits exactly the
  off-image certificates and nothing else.
- `gfpc_allraw`: for EVERY tree `Z`, exactly one of two cases holds.
  - (a) `Z` is NOT an encoded input. An executed pre-check (envelope or
    certificate) returned `leaf`, and the gate returns `stem Z`. The selected
    continuation is the program `leaf`; PeerGate (the only `gxCheckT` call
    site) is not selected.
  - (b) `Z` IS an encoded input `fork (fork (fork (PeerCode tA pA)
    (PeerCode tB pB)) L) N`. Both pre-checks returned `tt`, and EVERY
    `gfpvGate` run on `Z` is a `gfpcGate` run with the same output.
    PeerGate's checker stage then runs on `gtEnc` slots with a Boolean result
    (`gfpc_encoded_checker`).
- Executed controls:
  - `gfpc_ctrl_offimage_current`: an off-image current certificate is refused
    by the certificate pre-check;
  - `gfpc_ctrl_offimage_history`: an off-image history certificate is refused
    by the certificate pre-check;
  - `gfpc_ctrl_image_invalid`: a certificate that IS an image but is invalid
    passes the pre-check (`tt`), reaches PeerGate's checker, which returns
    `leaf`, and the gate refuses. Syntax and validity stay distinct.

## Not claimed

- No exact trace or "no call" theorem. The pre-check branch is shown by
  exhibiting the executed pre-check runs and the selected `leaf`
  continuation.
- Codec syntax is not validity. Validity remains PeerGate's original
  `gnpSignalPeerValid` check.
- Downstream behaviour after PeerGate (NumGate, Gate, session) is as
  previously characterized: classification only for valid peers and
  canonical networks.
- RP2 (returned-state re-entry, two formations), RP4 controls, provenance,
  current-checker trust, physical costs and funding, the axiom audit and
  aggregate validation are separate.
- The refusal tag is shared (NG5). Counts are existential. EvalC only.

Imports only the compiled DerivImage. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushDerivImage

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## A generic executed `If` on a Boolean pre-check -/

def gfpcDispF (G : Tree) : Tree :=
  .fork (.fork .leaf (.fork (.fork G (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf))))
    (.fork .leaf (.fork .leaf .leaf))

def gfpcIf (C G : Tree) : Tree := .fork (.stem (gfbComp (gfpcDispF G) C)) Tree.idT

theorem gfpc_if_pass {C G Z R : Tree} {c k : Nat} (hc : Tree.EvalC C Z Tree.tt c)
    (hg : Tree.EvalC G Z R k) : Tree.EvalC (gfpcIf C G) Z R (c + k + 9) := by
  have hd : Tree.EvalC (gfpcDispF G) Tree.tt G 2 :=
    Tree.EvalC.tstem (Tree.EvalC.tleaf G (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) hg).cast (by omega)

theorem gfpc_if_refuse {C G Z : Tree} {c : Nat} (hc : Tree.EvalC C Z .leaf c) :
    Tree.EvalC (gfpcIf C G) Z (.stem Z) (c + 9) := by
  have hd : Tree.EvalC (gfpcDispF G) .leaf .leaf 1 :=
    Tree.EvalC.tleaf .leaf (.fork (.fork G (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))
      (.fork .leaf (.fork .leaf .leaf))
  exact (Tree.EvalC.s (r15NetCompose_cost hc hd) (gtiI_run Z) (Tree.EvalC.leaf Z)).cast (by omega)

/-! ## The certificate pre-check program (no `gxCheckT`) -/

/-- Current certificate `D` of a record `fork (fork M T) (fork (fork J D) H)`. -/
def gfpcCurC : Tree := gfbComp gfpeDerivT (gfbComp Tree.sndT (gfbComp Tree.fstT Tree.sndT))

/-- Loop step on `fork acc entry`, entry `fork tag (fork J' D')`. -/
def gfpcStep : Tree :=
  gfbComp gfpvAnd (gnpPairPrograms Tree.fstT (gfbComp gfpeDerivT (gfbComp Tree.sndT (gfbComp Tree.sndT Tree.sndT))))

/-- Every history entry certificate, through the compiled loop. -/
def gfpcHistC : Tree :=
  gfbComp (gfpLoop gfpcStep) (gnpPairPrograms (.fork .leaf Tree.tt) (gfbComp Tree.sndT Tree.sndT))

def gfpcPeerC : Tree := gfbComp gfpvAnd (gnpPairPrograms gfpcCurC gfpcHistC)

def gfpcGetA : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)
def gfpcGetB : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)

def gfpcCert : Tree :=
  gfbComp gfpvAnd (gnpPairPrograms (gfbComp gfpcPeerC gfpcGetA) (gfbComp gfpcPeerC gfpcGetB))

/-- The gate. -/
def gfpcGate : Tree := gfpcIf gfprZ (gfpcIf gfpcCert gfpvGate)

/-- All certificate trees of an envelope are `gtDeriv` images. -/
abbrev gfpcCertsOK (D : Tree) (hist : List (Bool × Bool × Tree)) : Prop :=
  gfpeIsD D ∧ ∀ e ∈ hist, gfpeIsD e.2.2

/-! ## Runs on envelopes -/

theorem gfpc_cur_run (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    ∃ bD, (∃ c, Tree.EvalC gfpcCurC (gfprEnvCode t b D hist) (gtBool bD) c) ∧ (bD = true ↔ gfpeIsD D) := by
  obtain ⟨bD, ⟨n, hn⟩, hi⟩ := gfpe_deriv_exec D
  have ext := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcSnd (.fork (gnpRepeatMeta false) (Tree.num t))
        (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
      (Tree.gcFst (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
    (Tree.gcSnd (gtJ (gnpReceivedJ b)) D)
  exact ⟨bD, ⟨_, r15NetCompose_cost ext hn⟩, hi⟩

theorem gfpc_step (acc : Bool) (x : Bool × Bool × Tree) :
    ∃ b', (∃ c, Tree.EvalC gfpcStep (.fork (gtBool acc) (gfprEntryCode x)) (gtBool b') c) ∧
      (b' = true ↔ acc = true ∧ gfpeIsD x.2.2) := by
  obtain ⟨ph, bj, D⟩ := x
  obtain ⟨bx, ⟨n, hn⟩, hi⟩ := gfpe_deriv_exec D
  have ext := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcSnd (gtBool acc) (gfprEntryCode (ph, bj, D)))
      (Tree.gcSnd (gtBool ph) (.fork (gtJ (gnpReceivedJ bj)) D)))
    (Tree.gcSnd (gtJ (gnpReceivedJ bj)) D)
  obtain ⟨ca, ha⟩ := gfpv_and acc bx
  refine ⟨acc && bx, ⟨_, r15NetCompose_cost
    (gnpPairPrograms_exec (Tree.gcFst (gtBool acc) (gfprEntryCode (ph, bj, D)))
      (r15NetCompose_cost ext hn)) ha⟩, ?_⟩
  rw [Bool.and_eq_true, hi]
  try exact Iff.rfl

theorem gfpc_hist_session (hist : List (Bool × Bool × Tree)) :
    ∀ acc : Bool, ∃ b k, gfpSession gfpcStep (gtBool acc) (hist.map gfprEntryCode) (gtBool b) k ∧
      (b = true ↔ acc = true ∧ ∀ e ∈ hist, gfpeIsD e.2.2) := by
  induction hist with
  | nil =>
    intro acc
    exact ⟨acc, 33, gfpSession.nil _, ⟨fun h => ⟨h, fun e he => by cases he⟩, fun h => h.1⟩⟩
  | cons x rest ih =>
    intro acc
    obtain ⟨b', ⟨c, hc⟩, hi'⟩ := gfpc_step acc x
    obtain ⟨b, k, hs, hi⟩ := ih b'
    refine ⟨b, _, gfpSession.cons hc hs, ?_⟩
    rw [hi, hi']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he'
      · exact h2
      · exact h3 e he'
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 x (by simp)⟩, fun e he => h2 e (List.mem_cons_of_mem _ he)⟩

theorem gfpc_hist_run (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    ∃ bH, (∃ c, Tree.EvalC gfpcHistC (gfprEnvCode t b D hist) (gtBool bH) c) ∧
      (bH = true ↔ ∀ e ∈ hist, gfpeIsD e.2.2) := by
  obtain ⟨bH, k, hs, hi⟩ := gfpc_hist_session hist true
  have hl := gfp_loop_exec hs
  have hx := gnpPairPrograms_exec (Tree.EvalC.k Tree.tt (gfprEnvCode t b D hist))
    (r15NetCompose_cost
      (Tree.gcSnd (.fork (gnpRepeatMeta false) (Tree.num t))
        (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
      (Tree.gcSnd (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))))
  exact ⟨bH, ⟨_, r15NetCompose_cost hx hl⟩, hi.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩⟩

theorem gfpc_peer_run (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    ∃ bp, (∃ c, Tree.EvalC gfpcPeerC (gfprEnvCode t b D hist) (gtBool bp) c) ∧
      (bp = true ↔ gfpcCertsOK D hist) := by
  obtain ⟨bD, ⟨c1, h1⟩, hi1⟩ := gfpc_cur_run t b D hist
  obtain ⟨bH, ⟨c2, h2⟩, hi2⟩ := gfpc_hist_run t b D hist
  obtain ⟨ca, ha⟩ := gfpv_and bD bH
  refine ⟨bD && bH, ⟨_, r15NetCompose_cost (gnpPairPrograms_exec h1 h2) ha⟩, ?_⟩
  rw [Bool.and_eq_true, hi1, hi2]
  try exact Iff.rfl

theorem gfpc_cert_run (tA : Nat) (bA : Bool) (DA : Tree) (hA : List (Bool × Bool × Tree))
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree) :
    ∃ b, (∃ c, Tree.EvalC gfpcCert
        (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N) (gtBool b) c) ∧
      (b = true ↔ gfpcCertsOK DA hA ∧ gfpcCertsOK DB hB) := by
  obtain ⟨b1, ⟨c1, h1⟩, hi1⟩ := gfpc_peer_run tA bA DA hA
  obtain ⟨b2, ⟨c2, h2⟩, hi2⟩ := gfpc_peer_run tB bB DB hB
  have gA := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      (Tree.gcFst (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L))
    (Tree.gcFst (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB))
  have gB := r15NetCompose_cost
    (r15NetCompose_cost
      (Tree.gcFst (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      (Tree.gcFst (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L))
    (Tree.gcSnd (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB))
  obtain ⟨ca, ha⟩ := gfpv_and b1 b2
  refine ⟨b1 && b2, ⟨_, r15NetCompose_cost
    (gnpPairPrograms_exec (r15NetCompose_cost gA h1) (r15NetCompose_cost gB h2)) ha⟩, ?_⟩
  rw [Bool.and_eq_true, hi1, hi2]
  try exact Iff.rfl

/-! ## Decoding: certificate images make the envelope an encoded record -/

theorem gfpc_hist_decode (hist : List (Bool × Bool × Tree)) (h : ∀ e ∈ hist, gfpeIsD e.2.2) :
    ∃ hs : List gnpRepeatEvidence, hist = hs.map gfprDecEv := by
  induction hist with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    obtain ⟨ph, b, D⟩ := x
    obtain ⟨d, hd⟩ := h (ph, b, D) (by simp)
    obtain ⟨hs, rfl⟩ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have hD : D = gtDeriv d := hd
    subst hD
    exact ⟨(ph, b, d) :: hs, rfl⟩

theorem gfpc_certs_decode (D : Tree) (hist : List (Bool × Bool × Tree)) (h : gfpcCertsOK D hist) :
    ∃ (d : Deriv) (hs : List gnpRepeatEvidence), D = gtDeriv d ∧ hist = hs.map gfprDecEv := by
  obtain ⟨⟨d, hd⟩, hh⟩ := h
  obtain ⟨hs, hhs⟩ := gfpc_hist_decode hist hh
  exact ⟨d, hs, hd, hhs⟩

theorem gfpc_certs_code (d : Deriv) (hs : List gnpRepeatEvidence) :
    gfpcCertsOK (gtDeriv d) (hs.map gfprDecEv) := by
  refine ⟨⟨d, rfl⟩, fun e he => ?_⟩
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
  exact ⟨x.2.2, rfl⟩

theorem gfpc_hist_certs_of_eq (hist : List (Bool × Bool × Tree)) :
    ∀ l : List (Bool × Bool × Tree), Tree.encEnv (hist.map gfprEntryCode) = Tree.encEnv (l.map gfprEntryCode) →
      (∀ e ∈ l, gfpeIsD e.2.2) → ∀ e ∈ hist, gfpeIsD e.2.2 := by
  induction hist with
  | nil => intro l _ _ e he; cases he
  | cons x rest ih =>
    intro l heq hl
    cases l with
    | nil =>
      change Tree.fork (gfprEntryCode x) (Tree.encEnv (rest.map gfprEntryCode)) = Tree.leaf at heq
      cases heq
    | cons y l' =>
      change Tree.fork (gfprEntryCode x) (Tree.encEnv (rest.map gfprEntryCode)) =
        Tree.fork (gfprEntryCode y) (Tree.encEnv (l'.map gfprEntryCode)) at heq
      injection heq with hxy hrest
      have hy : gfpeIsD y.2.2 := hl y (by simp)
      have hx : x.2.2 = y.2.2 := by
        obtain ⟨xp, xb, xD⟩ := x
        obtain ⟨yp, yb, yD⟩ := y
        change Tree.fork (gtBool xp) (Tree.fork (gtJ (gnpReceivedJ xb)) xD) =
          Tree.fork (gtBool yp) (Tree.fork (gtJ (gnpReceivedJ yb)) yD) at hxy
        exact (Tree.fork.inj (Tree.fork.inj hxy).2).2
      intro e he
      rcases List.mem_cons.1 he with rfl | he'
      · rw [hx]
        exact hy
      · exact ih l' hrest (fun e' he'' => hl e' (List.mem_cons_of_mem _ he'')) e he'

/-- The exact encoder boundary: an envelope is an encoded peer record IFF all
its certificate trees are `gtDeriv` images. -/
theorem gfpc_record_iff (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    gfpcCertsOK D hist ↔ ∃ p : gnpSignalPeer, gfprEnvCode t b D hist = gnpSignalPeerCode t p := by
  constructor
  · intro h
    obtain ⟨d, hs, rfl, rfl⟩ := gfpc_certs_decode D hist h
    exact ⟨⟨b, d, hs⟩, gfpr_env_decode t b d hs⟩
  · rintro ⟨⟨b', d', hs'⟩, he⟩
    rw [← gfpr_env_decode t b' d' hs'] at he
    change Tree.fork (Tree.fork (gnpRepeatMeta false) (Tree.num t))
        (Tree.fork (Tree.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode))) =
      Tree.fork (Tree.fork (gnpRepeatMeta false) (Tree.num t))
        (Tree.fork (Tree.fork (gtJ (gnpReceivedJ b')) (gtDeriv d'))
          (Tree.encEnv ((hs'.map gfprDecEv).map gfprEntryCode))) at he
    injection he with _ he2
    injection he2 with he3 he4
    injection he3 with _ hD
    refine ⟨⟨d', hD⟩, gfpc_hist_certs_of_eq hist _ he4 ?_⟩
    have hc := gfpc_certs_code d' hs'
    exact hc.2

/-! ## Encoded inputs pass both pre-checks -/

abbrev gfpcEncoded (Z : Tree) : Prop :=
  ∃ (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree),
    Z = .fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N

theorem gfpc_encoded_pre (Z : Tree) (h : gfpcEncoded Z) :
    (∃ c, Tree.EvalC gfprZ Z Tree.tt c) ∧ (∃ c, Tree.EvalC gfpcCert Z Tree.tt c) := by
  obtain ⟨tA, ⟨bA, dA, hsA⟩, tB, ⟨bB, dB, hsB⟩, L, N, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hz⟩ := gfpr_z_exec
      (.fork (.fork (.fork (gnpSignalPeerCode tA ⟨bA, dA, hsA⟩) (gnpSignalPeerCode tB ⟨bB, dB, hsB⟩)) L) N)
    rw [gfpr_z_ok] at hz
    exact ⟨c, hz⟩
  · rw [← gfpr_env_decode tA bA dA hsA, ← gfpr_env_decode tB bB dB hsB]
    obtain ⟨b, ⟨c, hc⟩, hi⟩ := gfpc_cert_run tA bA (gtDeriv dA) (hsA.map gfprDecEv)
      tB bB (gtDeriv dB) (hsB.map gfprDecEv) L N
    have hb : b = true := hi.2 ⟨gfpc_certs_code dA hsA, gfpc_certs_code dB hsB⟩
    rw [hb] at hc
    exact ⟨c, hc⟩

/-- On encoded inputs PeerGate's checker stage runs on `gtEnc` slots, with a
Boolean result that is the original peer validity. -/
theorem gfpc_encoded_checker (Z : Tree) (h : gfpcEncoded Z) :
    ∃ b c, Tree.EvalC gfpvCheck Z (gtBool b) c ∧
      (b = true ↔ ∃ (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree),
        Z = .fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N ∧
        gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB) := by
  obtain ⟨tA, pA, tB, pB, L, N, rfl⟩ := h
  obtain ⟨c, hc⟩ := gfpv_check_exec pA pB tA tB L N
  refine ⟨_, c, hc, ?_⟩
  constructor
  · intro hb
    rw [Bool.and_eq_true] at hb
    exact ⟨tA, pA, tB, pB, L, N, rfl, (gfpv_valid_iff pA).1 hb.1, (gfpv_valid_iff pB).1 hb.2⟩
  · rintro ⟨tA', pA', tB', pB', L', N', he, hvA, hvB⟩
    have h1 := (gfpv_admits_iff pA' pB' tA' tB' L' N').2 ⟨hvA, hvB⟩
    rw [← he] at h1
    obtain ⟨c1, h1⟩ := h1
    have e := (Tree.EvalC.det h1 hc).1
    exact (gfp_gtBool_injective true _ e).symm

/-! ## The all-raw dichotomy -/

theorem gfpc_allraw (Z : Tree) :
    ((∃ c, Tree.EvalC gfpcGate Z (.stem Z) c) ∧
      ((∃ c, Tree.EvalC gfprZ Z .leaf c) ∨
        (∃ c1 c2, Tree.EvalC gfprZ Z Tree.tt c1 ∧ Tree.EvalC gfpcCert Z .leaf c2)) ∧
      ¬ gfpcEncoded Z) ∨
    (gfpcEncoded Z ∧ (∃ c1, Tree.EvalC gfprZ Z Tree.tt c1) ∧ (∃ c2, Tree.EvalC gfpcCert Z Tree.tt c2) ∧
      ∀ R k, Tree.EvalC gfpvGate Z R k → ∃ c, Tree.EvalC gfpcGate Z R c) := by
  obtain ⟨c1, hz1⟩ := gfpr_z_exec Z
  cases hzb : gfprZOk Z with
  | false =>
    rw [hzb] at hz1
    refine Or.inl ⟨⟨_, gfpc_if_refuse hz1⟩, Or.inl ⟨c1, hz1⟩, ?_⟩
    intro henc
    obtain ⟨⟨c', hz'⟩, _⟩ := gfpc_encoded_pre Z henc
    have e := (Tree.EvalC.det hz1 hz').1
    exact absurd e (by decide)
  | true =>
    rw [hzb] at hz1
    obtain ⟨tA, bA, DA, hA, tB, bB, DB, hB, L, N, rfl⟩ := gfpr_z_sound Z hzb
    obtain ⟨b, ⟨c2, hc2⟩, hi⟩ := gfpc_cert_run tA bA DA hA tB bB DB hB L N
    cases b with
    | false =>
      refine Or.inl ⟨⟨_, gfpc_if_pass hz1 (gfpc_if_refuse hc2)⟩, Or.inr ⟨c1, c2, hz1, hc2⟩, ?_⟩
      intro henc
      obtain ⟨_, ⟨c', hc'⟩⟩ := gfpc_encoded_pre _ henc
      have e := (Tree.EvalC.det hc2 hc').1
      exact absurd e (by decide)
    | true =>
      obtain ⟨hokA, hokB⟩ := hi.1 rfl
      obtain ⟨dA, hsA, rfl, rfl⟩ := gfpc_certs_decode DA hA hokA
      obtain ⟨dB, hsB, rfl, rfl⟩ := gfpc_certs_decode DB hB hokB
      refine Or.inr ⟨⟨tA, ⟨bA, dA, hsA⟩, tB, ⟨bB, dB, hsB⟩, L, N, ?_⟩, ⟨c1, hz1⟩, ⟨c2, hc2⟩, ?_⟩
      · rw [gfpr_env_decode, gfpr_env_decode]
      · intro R k hv
        exact ⟨_, gfpc_if_pass hz1 (gfpc_if_pass hc2 hv)⟩

/-! ## Executed controls -/

/-- Peer A's certificates are not all images: refused by the certificate
pre-check (after the envelope passed); the gate returns `stem Z`. -/
theorem gfpc_refuses_certs_A (tA : Nat) (bA : Bool) (DA : Tree) (hA : List (Bool × Bool × Tree))
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree)
    (hbad : ¬ gfpcCertsOK DA hA) :
    (∃ c, Tree.EvalC gfprZ (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpcCert (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      .leaf c) ∧
    (∃ c, Tree.EvalC gfpcGate (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)) c) := by
  obtain ⟨c1, hz1⟩ := gfpr_z_exec (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
  have hzok : gfprZOk (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N) = true := by
    change (gfprRecOk (gfprEnvCode tA bA DA hA) && gfprRecOk (gfprEnvCode tB bB DB hB)) = true
    rw [gfpr_env_ok, gfpr_env_ok]
    try rfl
  rw [hzok] at hz1
  obtain ⟨b, ⟨c2, hc2⟩, hi⟩ := gfpc_cert_run tA bA DA hA tB bB DB hB L N
  cases b with
  | false => exact ⟨⟨c1, hz1⟩, ⟨c2, hc2⟩, ⟨_, gfpc_if_pass hz1 (gfpc_if_refuse hc2)⟩⟩
  | true => exact absurd (hi.1 rfl).1 hbad

/-- Off-image CURRENT certificate (tag 21). -/
theorem gfpc_ctrl_offimage_current (tA : Nat) (bA : Bool) (hA : List (Bool × Bool × Tree))
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree) :
    (∃ c, Tree.EvalC gfpcCert
      (.fork (.fork (.fork (gfprEnvCode tA bA (.fork (Tree.num 21) .leaf) hA) (gfprEnvCode tB bB DB hB)) L) N)
      .leaf c) ∧
    (∃ c, Tree.EvalC gfpcGate
      (.fork (.fork (.fork (gfprEnvCode tA bA (.fork (Tree.num 21) .leaf) hA) (gfprEnvCode tB bB DB hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA (.fork (Tree.num 21) .leaf) hA)
        (gfprEnvCode tB bB DB hB)) L) N)) c) := by
  obtain ⟨_, h2, h3⟩ := gfpc_refuses_certs_A tA bA (.fork (Tree.num 21) .leaf) hA tB bB DB hB L N
    (fun h => gfpe_bad_tag21 h.1)
  exact ⟨h2, h3⟩

/-- Off-image HISTORY certificate (tag 21), with any current certificate. -/
theorem gfpc_ctrl_offimage_history (tA : Nat) (bA : Bool) (DA : Tree) (ph bj : Bool)
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree) :
    (∃ c, Tree.EvalC gfpcCert
      (.fork (.fork (.fork (gfprEnvCode tA bA DA [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N) .leaf c) ∧
    (∃ c, Tree.EvalC gfpcGate
      (.fork (.fork (.fork (gfprEnvCode tA bA DA [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA DA [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N)) c) := by
  obtain ⟨_, h2, h3⟩ := gfpc_refuses_certs_A tA bA DA [(ph, bj, .fork (Tree.num 21) .leaf)] tB bB DB hB L N
    (fun h => gfpe_bad_tag21 (h.2 (ph, bj, .fork (Tree.num 21) .leaf) (by simp)))
  exact ⟨h2, h3⟩

/-- A certificate that IS a `gtDeriv` image but is INVALID (`.teleNil`):
the syntactic pre-check passes (`tt`), PeerGate's original checker stage
returns `leaf`, and the gate refuses. -/
theorem gfpc_ctrl_image_invalid (r : Bool) (q : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    (∃ c, Tree.EvalC gfpcCert
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer r)) (gnpSignalPeerCode tB q)) L) N) Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpvCheck
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer r)) (gnpSignalPeerCode tB q)) L) N) .leaf c) ∧
    (∃ c, Tree.EvalC gfpcGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer r)) (gnpSignalPeerCode tB q)) L) N)
      (.stem (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer r)) (gnpSignalPeerCode tB q)) L) N)) c) := by
  have henc : gfpcEncoded
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfpvBadPeer r)) (gnpSignalPeerCode tB q)) L) N) :=
    ⟨tA, gfpvBadPeer r, tB, q, L, N, rfl⟩
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre _ henc
  obtain ⟨c3, hchk⟩ := gfpv_check_exec (gfpvBadPeer r) q tA tB L N
  have hvb : gfpvValidB (gfpvBadPeer r) = false := by
    cases hv : gfpvValidB (gfpvBadPeer r) with
    | false => rfl
    | true => exact absurd ((gfpv_valid_iff _).1 hv) (gfpv_bad_invalid r)
  rw [hvb] at hchk
  obtain ⟨k, hk⟩ := gfpv_bad_refused r q tA tB L N
  exact ⟨⟨c2, hc⟩, ⟨c3, hchk⟩, ⟨_, gfpc_if_pass hz (gfpc_if_pass hc hk)⟩⟩

end Gat
end TreeCalculus
