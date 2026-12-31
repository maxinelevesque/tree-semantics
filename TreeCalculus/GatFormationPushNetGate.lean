/-
# N5 lane 2: network pre-check and a whole-gate all-raw classification

This layer closes CertGate review R1's CG1 and CG2 for a DISTINCT program,
`gfpwGate`. CertGate, PeerGate, NumGate, Gate and the frozen composite are
unchanged, and so are the original checker and the old program bytes.

## Program

`gfpwGate = If gfprZ (If gfpcCert (If gfpwNetC gfpvGate))`, using CertGate's
executed `If`: `tt` runs the next stage on the SAME input, and `leaf` returns
`stem Z`. The new stage `gfpwNetC` inspects the ACTUAL network field `N` of
`Z = fork X N`. It is an executed, total recognizer for the exact Realize
layout `gfpNetCode f0 f1 f2 t`, that is
`fork (fork (r15NetTest f0) (fork (r15NetTest f1) (r15NetTest f2))) (num t)`:
- each test is an executed key table over `{r15NetTest false, r15NetTest true}`;
- the token field is checked by the compiled numeral recognizer `gfpnIsNum`;
- the shapes are checked by RawPeer's `IfFork`/`AP` combinators.

## Evidence

- `gfpw_net_exec`, `gfpw_net_iff`: on EVERY tree the recognizer returns
  `gtBool`, and it is `tt` iff the tree is some `gfpNetCode f0 f1 f2 t`.
- `gfpw_allraw`: for EVERY tree `Z`, an actual run of `gfpwGate` exists, and its
  output falls in one of the following supported outcomes.
  - (P) `stem Z` after the envelope pre-check or the certificate pre-check
    returned `leaf`.
  - Otherwise `Z` is encoded, `gfpwZ tA pA tB pB L N`, and one of
    (`gfpwEncOut`):
    - (N) `stem Z` after the network pre-check returned `leaf`; `N` is not
      canonical;
    - (V) `stem Z`, with some peer invalid (PeerGate refusal);
    - (T) `stem Z`, with valid peers and a `stem`-tailed request spine
      (preflight refusal);
    - (F) `stem Z`, with valid peers and a failed preflight
      (`gfpgPreSpec = none`);
    - (S) success: the output equals the frozen `gfpFormRepair` output,
      stated by `Eval`;
    - (R) repair refusal: `fork S (fork N leaf)`.
  Several failure reasons share the output `stem Z`; the outcome tags are NOT
  claimed to be exclusive. The output itself is unique (`gfpw_unique`, by
  `EvalC.det`).
- `gfpw_converse`, `gfpw_cert_converse`: on encoded inputs with a canonical
  network, every `gfpwGate` (and every `gfpcGate`) run comes from a PeerGate
  run with the same output. The proof is EvalC inversion of the `If` steps
  plus det.
- `gfpw_seed_success`, `gfpw_seed_success_cert`: an executed positive success
  through `gfpwGate` and through `gfpcGate`.
- Isolated controls:
  - `gfpw_ctrl_offimage_B`: an off-image certificate on peer B;
  - `gfpw_ctrl_history_only`: an off-image HISTORY certificate while the
    current certificate IS an image;
  - `gfpw_ctrl_valid_current_invalid_history`: an image-valid current
    certificate and an image-but-invalid history entry. Both pre-checks pass,
    the network passes, PeerGate's original checker returns `leaf`, and the
    gate refuses.

## Not claimed

- No event-trace or "no call" theorem.
- No physical cost bound, no authentication and no replay protection.
- The installed receipt checker downstream is still unguarded (CG3).
- RP2 (returned-state re-entry) is unchanged.
- Counts are existential. EvalC only.

Imports only the compiled CertGate. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushCertGate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Executed recognizer for the exact network layout -/

def gfpwTestKs : List Tree := [r15NetTest false, r15NetTest true]

def gfpwTestTab : Tree := r15NetTableCode (gfprTT gfpwTestKs)

def gfpwT2 : Tree := gfprIfFork (gfprAP gfpwTestTab gfpwTestTab)
def gfpwT3 : Tree := gfprIfFork (gfprAP gfpwTestTab gfpwT2)
def gfpwNet : Tree := gfprIfFork (gfprAP gfpwT3 gfpnIsNum)

/-- On `Z = fork X N`: the network recognizer on the actual field `N`. -/
def gfpwNetC : Tree := gfbComp gfpwNet Tree.sndT

def gfpwT2B : Tree → Bool
  | .fork b c => gfprKey gfpwTestKs b && gfprKey gfpwTestKs c
  | _ => false

def gfpwT3B : Tree → Bool
  | .fork a y => gfprKey gfpwTestKs a && gfpwT2B y
  | _ => false

def gfpwNetOk : Tree → Bool
  | .fork x n => gfpwT3B x && gfprIsNumB n
  | _ => false

theorem gfpw_t2_exec (t : Tree) : ∃ c, Tree.EvalC gfpwT2 t (gtBool (gfpwT2B t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork b c =>
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfpwTestKs b) (gfpr_tab gfpwTestKs c)
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpw_t3_exec (t : Tree) : ∃ c, Tree.EvalC gfpwT3 t (gtBool (gfpwT3B t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a y =>
    obtain ⟨_, hy⟩ := gfpw_t2_exec y
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfpwTestKs a) hy
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpw_net_exec (t : Tree) : ∃ c, Tree.EvalC gfpwNet t (gtBool (gfpwNetOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork x n =>
    obtain ⟨_, hx⟩ := gfpw_t3_exec x
    obtain ⟨_, hn⟩ := gfpr_isnum_exec n
    obtain ⟨_, h⟩ := gfpr_ap hx hn
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpw_netc_exec (X N : Tree) : ∃ c, Tree.EvalC gfpwNetC (.fork X N) (gtBool (gfpwNetOk N)) c := by
  obtain ⟨c, h⟩ := gfpw_net_exec N
  exact ⟨_, r15NetCompose_cost (Tree.gcSnd X N) h⟩

theorem gfpw_test_ok (f : Bool) : gfprKey gfpwTestKs (r15NetTest f) = true :=
  (gfpr_key_iff _ _).2 (by cases f <;> simp [gfpwTestKs])

theorem gfpw_test_sound (a : Tree) (h : gfprKey gfpwTestKs a = true) : ∃ f, a = r15NetTest f := by
  have hm := (gfpr_key_iff _ _).1 h
  simp only [gfpwTestKs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

theorem gfpw_net_complete (f0 f1 f2 : Bool) (t : Nat) : gfpwNetOk (gfpNetCode f0 f1 f2 t) = true := by
  show ((gfprKey gfpwTestKs (r15NetTest f0) &&
      (gfprKey gfpwTestKs (r15NetTest f1) && gfprKey gfpwTestKs (r15NetTest f2))) &&
    gfprIsNumB (Tree.num t)) = true
  rw [gfpw_test_ok f0, gfpw_test_ok f1, gfpw_test_ok f2, gfpr_isnumB_num]
  try rfl

theorem gfpw_net_sound (N : Tree) (h : gfpwNetOk N = true) : ∃ f0 f1 f2 t, N = gfpNetCode f0 f1 f2 t := by
  cases N with
  | leaf => simp [gfpwNetOk] at h
  | stem u => simp [gfpwNetOk] at h
  | fork x n =>
    change (gfpwT3B x && gfprIsNumB n) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨t, rfl⟩ := gfpr_isnumB_sound n h2
    cases x with
    | leaf => simp [gfpwT3B] at h1
    | stem u => simp [gfpwT3B] at h1
    | fork a y =>
      change (gfprKey gfpwTestKs a && gfpwT2B y) = true at h1
      rw [Bool.and_eq_true] at h1
      obtain ⟨ha, hy⟩ := h1
      obtain ⟨f0, rfl⟩ := gfpw_test_sound a ha
      cases y with
      | leaf => simp [gfpwT2B] at hy
      | stem u => simp [gfpwT2B] at hy
      | fork b c =>
        change (gfprKey gfpwTestKs b && gfprKey gfpwTestKs c) = true at hy
        rw [Bool.and_eq_true] at hy
        obtain ⟨f1, rfl⟩ := gfpw_test_sound b hy.1
        obtain ⟨f2, rfl⟩ := gfpw_test_sound c hy.2
        exact ⟨f0, f1, f2, t, rfl⟩

theorem gfpw_net_iff (N : Tree) : gfpwNetOk N = true ↔ ∃ f0 f1 f2 t, N = gfpNetCode f0 f1 f2 t :=
  ⟨gfpw_net_sound N, fun ⟨f0, f1, f2, t, he⟩ => by rw [he]; exact gfpw_net_complete f0 f1 f2 t⟩

/-! ## The gate -/

def gfpwGate : Tree := gfpcIf gfprZ (gfpcIf gfpcCert (gfpcIf gfpwNetC gfpvGate))

/-- An encoded input. -/
abbrev gfpwZ (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree) : Tree :=
  .fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N

theorem gfpw_unique {Z R R' : Tree} {c c' : Nat} (h : Tree.EvalC gfpwGate Z R c)
    (h' : Tree.EvalC gfpwGate Z R' c') : R = R' :=
  (Tree.EvalC.det h h').1

/-- Every PeerGate run on an encoded input with a canonical network is a
`gfpwGate` run with the same output (all three pre-checks pass). -/
theorem gfpw_lift_encoded (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L : Tree)
    (f0 f1 f2 : Bool) (tn : Nat) {R : Tree} {k : Nat}
    (hv : Tree.EvalC gfpvGate (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn)) R k) :
    ∃ c, Tree.EvalC gfpwGate (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn)) R c := by
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn))
    ⟨tA, pA, tB, pB, L, gfpNetCode f0 f1 f2 tn, rfl⟩
  obtain ⟨c3, hn⟩ := gfpw_netc_exec (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L)
    (gfpNetCode f0 f1 f2 tn)
  rw [gfpw_net_complete] at hn
  exact ⟨_, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hn hv))⟩

/-- The supported outcomes on an encoded input. -/
abbrev gfpwEncOut (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N R : Tree) : Prop :=
  (R = .stem (gfpwZ tA pA tB pB L N) ∧ (∃ c, Tree.EvalC gfpwNetC (gfpwZ tA pA tB pB L N) .leaf c) ∧
      ¬ ∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn) ∨
  (∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn ∧
    ((R = .stem (gfpwZ tA pA tB pB L N) ∧ ¬ (gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB)) ∨
     (gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
      ((R = .stem (gfpwZ tA pA tB pB L N) ∧ ∃ ts u, L = gfpnSpine ts (.stem u)) ∨
       (∃ ts, L = Tree.encEnv ts ∧
        ((R = .stem (gfpwZ tA pA tB pB L N) ∧ gfpgPreSpec tA tB ts = none) ∨
         (∃ a1 b1 rs m n, ts = gfpReq a1 b1 :: gfpReqs rs ∧ tA = m + 2 * rs.length + 1 ∧
            tB = n + 2 * rs.length + 1 ∧
          ((∃ t' g0 g1 g2, tn = t' + 1 ∧
              gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2) ∧
              R = .fork (gfpFRSession pA pB a1 b1 rs m n)
                (.fork (gfpNetCode g0 g1 g2 t') (gfpRealizeOut g0 g1 g2)) ∧
              Tree.Eval gfpFormRepair (gfpwZ tA pA tB pB L N) R) ∨
           (gfpRepairOut (f0, f1, f2) tn (gfpLastPair (a1, b1) rs).2 = .leaf ∧
              R = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 tn) .leaf))))))))))

theorem gfpw_encoded (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree) :
    ∃ R c, Tree.EvalC gfpwGate (gfpwZ tA pA tB pB L N) R c ∧ gfpwEncOut tA pA tB pB L N R := by
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre (gfpwZ tA pA tB pB L N) ⟨tA, pA, tB, pB, L, N, rfl⟩
  obtain ⟨c3, hnet⟩ := gfpw_netc_exec (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N
  cases hn : gfpwNetOk N with
  | false =>
    rw [hn] at hnet
    refine ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_refuse hnet)), Or.inl ⟨rfl, ⟨c3, hnet⟩, ?_⟩⟩
    rintro ⟨f0, f1, f2, tn, he⟩
    rw [he, gfpw_net_complete] at hn
    cases hn
  | true =>
    rw [hn] at hnet
    obtain ⟨f0, f1, f2, tn, rfl⟩ := gfpw_net_sound N hn
    cases hv : (gfpvValidB pA && gfpvValidB pB) with
    | false =>
      have hinv : ¬ (gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB) := by
        rintro ⟨hA, hB⟩
        rw [(gfpv_valid_iff pA).2 hA, (gfpv_valid_iff pB).2 hB] at hv
        exact absurd hv (by decide)
      obtain ⟨k, hk⟩ := gfpv_gate_refuses_invalid pA pB tA tB L (gfpNetCode f0 f1 f2 tn) hinv
      exact ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hnet hk)),
        Or.inr ⟨f0, f1, f2, tn, rfl, Or.inl ⟨rfl, hinv⟩⟩⟩
    | true =>
      rw [Bool.and_eq_true] at hv
      have hvA := (gfpv_valid_iff pA).1 hv.1
      have hvB := (gfpv_valid_iff pB).1 hv.2
      rcases gfpn_list_cases L with ⟨ts, rfl⟩ | ⟨ts, u, rfl⟩
      · rcases gfpn_gate_classify pA pB hvA hvB tA tB ts f0 f1 f2 tn with
          ⟨hs, c0, hg⟩ | ⟨a1, b1, rs, m, n, hts, htA, htB, hout⟩
        · have hn' := gfpn_lift (gfpg_peer_tok tA pA) (gfpg_peer_tok tB pB) hg
          obtain ⟨cv, hv'⟩ := gfpv_gate_valid_pass pA pB hvA hvB tA tB _ _ _ hn'
          exact ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hnet hv')),
            Or.inr ⟨f0, f1, f2, tn, rfl, Or.inr ⟨hvA, hvB, Or.inr ⟨ts, rfl, Or.inl ⟨rfl, hs⟩⟩⟩⟩⟩
        · rcases hout with ⟨t', g0, g1, g2, htn, hsel, hf, hgE⟩ | ⟨hro, k, hg⟩
          · obtain ⟨k, hk⟩ := Tree.Eval.cost hgE
            have hn' := gfpn_lift (gfpg_peer_tok tA pA) (gfpg_peer_tok tB pB) hk
            obtain ⟨cv, hv'⟩ := gfpv_gate_valid_pass pA pB hvA hvB tA tB _ _ _ hn'
            exact ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hnet hv')),
              Or.inr ⟨f0, f1, f2, tn, rfl, Or.inr ⟨hvA, hvB, Or.inr ⟨ts, rfl, Or.inr
                ⟨a1, b1, rs, m, n, hts, htA, htB, Or.inl ⟨t', g0, g1, g2, htn, hsel, rfl, hf⟩⟩⟩⟩⟩⟩
          · have hn' := gfpn_lift (gfpg_peer_tok tA pA) (gfpg_peer_tok tB pB) hg
            obtain ⟨cv, hv'⟩ := gfpv_gate_valid_pass pA pB hvA hvB tA tB _ _ _ hn'
            exact ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hnet hv')),
              Or.inr ⟨f0, f1, f2, tn, rfl, Or.inr ⟨hvA, hvB, Or.inr ⟨ts, rfl, Or.inr
                ⟨a1, b1, rs, m, n, hts, htA, htB, Or.inr ⟨hro, rfl⟩⟩⟩⟩⟩⟩
      · obtain ⟨c0, hng⟩ := gfpn_numgate_stem_tail _ _ tA tB (gfpg_peer_tok tA pA) (gfpg_peer_tok tB pB)
          ts u (gfpNetCode f0 f1 f2 tn)
        obtain ⟨cv, hv'⟩ := gfpv_gate_valid_pass pA pB hvA hvB tA tB _ _ _ hng
        exact ⟨_, _, gfpc_if_pass hz (gfpc_if_pass hc (gfpc_if_pass hnet hv')),
          Or.inr ⟨f0, f1, f2, tn, rfl, Or.inr ⟨hvA, hvB, Or.inl ⟨rfl, ts, u, rfl⟩⟩⟩⟩

/-- WHOLE-GATE ALL-RAW CLASSIFICATION. For every tree `Z`, an actual run of
`gfpwGate` exists, with one of the supported outcomes. -/
theorem gfpw_allraw (Z : Tree) :
    ∃ R c, Tree.EvalC gfpwGate Z R c ∧
      ((R = .stem Z ∧ ((∃ c, Tree.EvalC gfprZ Z .leaf c) ∨
          (∃ c1 c2, Tree.EvalC gfprZ Z Tree.tt c1 ∧ Tree.EvalC gfpcCert Z .leaf c2))) ∨
       (∃ tA pA tB pB L N, Z = gfpwZ tA pA tB pB L N ∧ gfpwEncOut tA pA tB pB L N R)) := by
  obtain ⟨c1, hz1⟩ := gfpr_z_exec Z
  cases hzb : gfprZOk Z with
  | false =>
    rw [hzb] at hz1
    exact ⟨_, _, gfpc_if_refuse hz1, Or.inl ⟨rfl, Or.inl ⟨c1, hz1⟩⟩⟩
  | true =>
    rw [hzb] at hz1
    obtain ⟨tA, bA, DA, hA, tB, bB, DB, hB, L, N, rfl⟩ := gfpr_z_sound Z hzb
    obtain ⟨b, ⟨c2, hc2⟩, hi⟩ := gfpc_cert_run tA bA DA hA tB bB DB hB L N
    cases b with
    | false =>
      exact ⟨_, _, gfpc_if_pass hz1 (gfpc_if_refuse hc2), Or.inl ⟨rfl, Or.inr ⟨c1, c2, hz1, hc2⟩⟩⟩
    | true =>
      obtain ⟨hokA, hokB⟩ := hi.1 rfl
      obtain ⟨dA, hsA, rfl, rfl⟩ := gfpc_certs_decode DA hA hokA
      obtain ⟨dB, hsB, rfl, rfl⟩ := gfpc_certs_decode DB hB hokB
      have heq : Tree.fork (.fork (.fork (gfprEnvCode tA bA (gtDeriv dA) (hsA.map gfprDecEv))
            (gfprEnvCode tB bB (gtDeriv dB) (hsB.map gfprDecEv))) L) N =
          gfpwZ tA ⟨bA, dA, hsA⟩ tB ⟨bB, dB, hsB⟩ L N := by
        rw [gfpr_env_decode tA bA dA hsA, gfpr_env_decode tB bB dB hsB]
        try rfl
      rw [heq]
      obtain ⟨R, c, hrun, hout⟩ := gfpw_encoded tA ⟨bA, dA, hsA⟩ tB ⟨bB, dB, hsB⟩ L N
      exact ⟨R, c, hrun, Or.inr ⟨tA, _, tB, _, L, N, rfl, hout⟩⟩

/-! ## Converse lift (EvalC inversion of the executed `If`) -/

theorem gfpw_if_inv {C G Z R : Tree} {c c' : Nat} (hc : Tree.EvalC C Z Tree.tt c')
    (h : Tree.EvalC (gfpcIf C G) Z R c) : ∃ k, Tree.EvalC G Z R k := by
  have hd : Tree.EvalC (gfpcDispF G) Tree.tt G 2 :=
    Tree.EvalC.tstem (Tree.EvalC.tleaf G (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))
  have hx0 := r15NetCompose_cost hc hd
  unfold gfpcIf at h
  cases h with
  | s hx hy happ =>
    have e1 := (Tree.EvalC.det hx hx0).1
    have e2 := (Tree.EvalC.det hy (gtiI_run Z)).1
    subst e1
    subst e2
    exact ⟨_, happ⟩

theorem gfpw_converse (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L : Tree)
    (f0 f1 f2 : Bool) (tn : Nat) {R : Tree} {c : Nat}
    (h : Tree.EvalC gfpwGate (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn)) R c) :
    ∃ k, Tree.EvalC gfpvGate (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn)) R k := by
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre (gfpwZ tA pA tB pB L (gfpNetCode f0 f1 f2 tn))
    ⟨tA, pA, tB, pB, L, gfpNetCode f0 f1 f2 tn, rfl⟩
  obtain ⟨c3, hn⟩ := gfpw_netc_exec (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L)
    (gfpNetCode f0 f1 f2 tn)
  rw [gfpw_net_complete] at hn
  obtain ⟨k1, h1⟩ := gfpw_if_inv hz h
  obtain ⟨k2, h2⟩ := gfpw_if_inv hc h1
  exact gfpw_if_inv hn h2

theorem gfpw_cert_converse (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree)
    {R : Tree} {c : Nat} (h : Tree.EvalC gfpcGate (gfpwZ tA pA tB pB L N) R c) :
    ∃ k, Tree.EvalC gfpvGate (gfpwZ tA pA tB pB L N) R k := by
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre (gfpwZ tA pA tB pB L N) ⟨tA, pA, tB, pB, L, N, rfl⟩
  obtain ⟨k1, h1⟩ := gfpw_if_inv hz h
  exact gfpw_if_inv hc h1

/-! ## Positive success through the new gates -/

theorem gfpw_seed_success (a1 : Bool) (m n t : Nat) :
    Tree.Eval gfpwGate
      (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (gfpNetCode false false true (t + 1)))
      (.fork (gfpFRSession (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (.fork (gfpNetCode true false true t) (gfpRealizeOut true false true))) := by
  obtain ⟨k, hk⟩ := Tree.Eval.cost (gfpv_seed_success a1 m n t)
  obtain ⟨c, hc⟩ := gfpw_lift_encoded _ _ _ _ _ false false true (t + 1) hk
  exact hc.eval

theorem gfpw_seed_success_cert (a1 : Bool) (m n t : Nat) :
    Tree.Eval gfpcGate
      (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (gfpNetCode false false true (t + 1)))
      (.fork (gfpFRSession (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        (.fork (gfpNetCode true false true t) (gfpRealizeOut true false true))) := by
  obtain ⟨k, hk⟩ := Tree.Eval.cost (gfpv_seed_success a1 m n t)
  obtain ⟨⟨c1, hz⟩, ⟨c2, hc⟩⟩ := gfpc_encoded_pre
    (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
      (gfpNetCode false false true (t + 1)))
    ⟨_, gnpSignalPeerSeed false, _, gnpSignalPeerSeed true, _, gfpNetCode false false true (t + 1), rfl⟩
  exact (gfpc_if_pass hz (gfpc_if_pass hc hk)).eval

/-! ## Isolated controls -/

/-- Generic: an envelope pair whose certificates are not all images is refused
by the certificate pre-check, through both `gfpwGate` and `gfpcGate`. -/
theorem gfpw_refuses_certs (tA : Nat) (bA : Bool) (DA : Tree) (hA : List (Bool × Bool × Tree))
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree)
    (hbad : ¬ (gfpcCertsOK DA hA ∧ gfpcCertsOK DB hB)) :
    (∃ c, Tree.EvalC gfpcCert (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      .leaf c) ∧
    (∃ c, Tree.EvalC gfpwGate (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N)) c) ∧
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
  | false =>
    exact ⟨⟨c2, hc2⟩, ⟨_, gfpc_if_pass hz1 (gfpc_if_refuse hc2)⟩, ⟨_, gfpc_if_pass hz1 (gfpc_if_refuse hc2)⟩⟩
  | true => exact absurd (hi.1 rfl) hbad

/-- B-side: peer B's current certificate is off-image (tag 21). -/
theorem gfpw_ctrl_offimage_B (tA : Nat) (bA : Bool) (DA : Tree) (hA : List (Bool × Bool × Tree))
    (tB : Nat) (bB : Bool) (hB : List (Bool × Bool × Tree)) (L N : Tree) :
    (∃ c, Tree.EvalC gfpcCert
      (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB (.fork (Tree.num 21) .leaf) hB)) L) N)
      .leaf c) ∧
    (∃ c, Tree.EvalC gfpwGate
      (.fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB (.fork (Tree.num 21) .leaf) hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA DA hA)
        (gfprEnvCode tB bB (.fork (Tree.num 21) .leaf) hB)) L) N)) c) := by
  obtain ⟨h1, h2, _⟩ := gfpw_refuses_certs tA bA DA hA tB bB (.fork (Tree.num 21) .leaf) hB L N
    (fun h => gfpe_bad_tag21 h.2.1)
  exact ⟨h1, h2⟩

/-- History-only: the current certificate IS an image (`gtDeriv d`); only the
single history certificate is off-image. -/
theorem gfpw_ctrl_history_only (tA : Nat) (bA : Bool) (d : Deriv) (ph bj : Bool)
    (tB : Nat) (bB : Bool) (DB : Tree) (hB : List (Bool × Bool × Tree)) (L N : Tree) :
    gfpeIsD (gtDeriv d) ∧
    (∃ c, Tree.EvalC gfpcCert
      (.fork (.fork (.fork (gfprEnvCode tA bA (gtDeriv d) [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N) .leaf c) ∧
    (∃ c, Tree.EvalC gfpwGate
      (.fork (.fork (.fork (gfprEnvCode tA bA (gtDeriv d) [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N)
      (.stem (.fork (.fork (.fork (gfprEnvCode tA bA (gtDeriv d) [(ph, bj, .fork (Tree.num 21) .leaf)])
        (gfprEnvCode tB bB DB hB)) L) N)) c) := by
  obtain ⟨h1, h2, _⟩ := gfpw_refuses_certs tA bA (gtDeriv d) [(ph, bj, .fork (Tree.num 21) .leaf)]
    tB bB DB hB L N
    (fun h => gfpe_bad_tag21 (h.1.2 (ph, bj, .fork (Tree.num 21) .leaf) (by simp)))
  exact ⟨⟨d, rfl⟩, h1, h2⟩

/-- Image-valid current certificate, image-but-INVALID history entry
(`gfprHBad`). All three pre-checks pass, PeerGate's original checker returns
`leaf`, and the gate refuses. -/
theorem gfpw_ctrl_valid_current_invalid_history (b : Bool) (q : gnpSignalPeer) (tA tB : Nat) (L : Tree)
    (f0 f1 f2 : Bool) (tn : Nat) :
    check (gnpRepeatPres false) (gnpReceivedJ b) (gnpRepeatReceivedD false b) = true ∧
    (∃ c, Tree.EvalC gfpcCert (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn)) Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpwNetC (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn)) Tree.tt c) ∧
    (∃ c, Tree.EvalC gfpvCheck (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn)) .leaf c) ∧
    (∃ c, Tree.EvalC gfpwGate (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn))
      (.stem (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn))) c) := by
  have hinv : ¬ gnpSignalPeerValid (gfprHBad b) :=
    (gfpr_ctrl_hist_invalid b q tA tB L (gfpNetCode f0 f1 f2 tn)).2.2.1
  obtain ⟨_, ⟨c2, hc⟩⟩ := gfpc_encoded_pre (gfpwZ tA (gfprHBad b) tB q L (gfpNetCode f0 f1 f2 tn))
    ⟨tA, gfprHBad b, tB, q, L, gfpNetCode f0 f1 f2 tn, rfl⟩
  obtain ⟨c3, hn⟩ := gfpw_netc_exec (.fork (.fork (gnpSignalPeerCode tA (gfprHBad b)) (gnpSignalPeerCode tB q)) L)
    (gfpNetCode f0 f1 f2 tn)
  rw [gfpw_net_complete] at hn
  obtain ⟨c4, hchk⟩ := gfpv_check_exec (gfprHBad b) q tA tB L (gfpNetCode f0 f1 f2 tn)
  have hvb : gfpvValidB (gfprHBad b) = false := by
    cases hv : gfpvValidB (gfprHBad b) with
    | false => rfl
    | true => exact absurd ((gfpv_valid_iff _).1 hv) hinv
  rw [hvb] at hchk
  obtain ⟨k, hk⟩ := gfpv_gate_refuses_invalid (gfprHBad b) q tA tB L (gfpNetCode f0 f1 f2 tn) (fun h => hinv h.1)
  obtain ⟨c, hg⟩ := gfpw_lift_encoded tA (gfprHBad b) tB q L f0 f1 f2 tn hk
  exact ⟨gnpRepeat_received_checked false b, ⟨c2, hc⟩, ⟨c3, hn⟩, ⟨c4, hchk⟩, ⟨c, hg⟩⟩

end Gat
end TreeCalculus
