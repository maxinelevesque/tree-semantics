/-
# N5 lane 2: prefix preservation for the ORIGINAL checker, and its applications

HistInstall R1's next obligation. Prefix `gfpm`. This module imports the
compiled HistInstall. It adds no program and no checker, and edits nothing
frozen.

## The lemma

`gfpm_check_append`: for EVERY `P`, `X`, `d` and `J`,
`check P J d = true → check (P ++ X) J d = true`.
- It is proved by induction on `d` along `check`'s own cases. The case
  structure is copied from the compiled `check_sound`.
- Every presentation-dependent case of `check` is a `P[i]?` lookup whose
  `none` branch is `false`. A successful lookup is carried to `P ++ X` by the
  compiled `gm_get_append`.
- The checker is unchanged, and nothing is weakened.

## Applications

1. **Label-`false` history compatibility, for EVERY valid certificate**
   (`gfpm_label_false_accept`). `gnpRepeatPres false = gnpChangedPres` is a
   literal prefix of every `gfptExt c c'`. So a certificate that checks under
   label `false` is accepted by every A's ExtState extension check.
2. **Label `true`, only where the prefix premise genuinely holds**
   (`gfpm_label_true_accept_cfalse`). `gnpRepeatPres true` equals
   `gnpSignalPres false`, which is a prefix of `gfptExt false c'`. At
   `cA = true` slot 4 differs and the prefix premise FAILS. That case is left
   OPEN; no general redundancy is claimed.
3. **Exact shape of a gate-4 refusal** (`gfpm_gate4_refusal_shape`). If
   HistInstall's gate 4 refuses an admitted B, then the third entry has label
   `true` AND `cA = true`. No such refusal is exhibited, and none is ruled
   out.
4. **The canonical-only restriction is removed** (`gfpm_reach_run_any`,
   `gfpm_counterfactual_any`). The `rs = []` composite runs for EVERY valid
   `pB`. In the counterfactual, the peers are `⟨r, d_r, H⟩` with ANY valid
   certificates `d_r` and a shared valid history `H`.
5. **Translation necessity is settled NEGATIVELY for validity and answers.**
   - A's UNCHANGED old certificate already checks in `gfpsExt2 cA c'A c''`
     (`gfpm_old_cert_ext2`).
   - So the untranslated record `⟨cA, c'A, c'', bit, old, old, hist⟩` is
     admitted (`gfpm_untranslated_admitted`).
   - Its later use answers exactly as the installed record's does
     (`gfpm_untranslated_use`).
   - The executed translator is therefore NOT needed for admission or for any
     later answer.
   - Whether its output differs bytewise from the old certificate is not
     settled here.

## Not changed

- HR3 stands: the round is data-inert for the installation, and the
  selection is B's pre-session stored request, not an exchange.
- HR5 stands: no provenance; self-pairing is served.
- No emitter, no new layer, no RP2.
- All encoded-request, raw-domain, counter, host-data, receipt, cost and
  axiom limits stand.

Imports only the compiled HistInstall. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushHistInstall

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Prefix preservation for the original checker -/

theorem gfpm_check_append (P X : Pres) :
    ∀ (d : Deriv) {J : Judgement}, check P J d = true → check (P ++ X) J d = true := by
  intro d
  induction d with
  | teleNil =>
    intro J h
    rcases J with ⟨Γ, _ | _⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢ <;> rfl
  | teleCons dA dΔ ihA ihΔ =>
    intro J h
    rcases J with ⟨Γ, _ | ⟨A, Δ⟩⟩ | _ | _ | _ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ihA h.1, ihΔ h.2⟩
  | sortSym dσ ih =>
    intro J h
    rcases J with _ | ⟨Γ, ⟨S, σ⟩⟩ | _ | _ | _ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    split at h
    · next Δ hS =>
      rw [gm_get_append X hS]
      exact ih h
    · simp at h
  | var dΓ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | _, A⟩ | _ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | op dσ ih =>
    intro J h
    rcases J with _ | _ | ⟨Γ, _ | ⟨f, σ⟩, A⟩ | _ | _ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    split at h
    · next Δ B hf =>
      rw [gm_get_append X hf]
      show ((B.subst σ).beq A && check (P ++ X) (.args Γ σ σ Δ) dσ) = true
      rw [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩
    · simp at h
  | conv A dt dAB iht ihAB =>
    intro J h
    rcases J with _ | _ | ⟨Γ, t, B⟩ | _ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨iht h.1, ihAB h.2⟩
  | refl dt ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | symm d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    exact ih h
  | trans u d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, v, A⟩ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | convEq A d dAB ih ihAB =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, B⟩ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ih h.1, ihAB h.2⟩
  | opCong d ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, _ | ⟨f, σ⟩, _ | ⟨g, τ⟩, A⟩ | _ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    obtain ⟨hfg, h2⟩ := h
    refine ⟨hfg, ?_⟩
    split at h2
    · next Δ B hf =>
      rw [gm_get_append X hf]
      show ((B.subst σ).beq A && check (P ++ X) (.argsEq Γ σ σ τ Δ) d) = true
      rw [Bool.and_eq_true] at h2 ⊢
      exact ⟨h2.1, ih h2.2⟩
    · simp at h2
  | ax k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | ⟨Γ, t, u, A⟩ | _ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    split at h
    · next Δ l r B hk =>
      rw [gm_get_append X hk]
      show ((l.subst σ).beq t && (r.subst σ).beq u && (B.subst σ).beq A &&
          check (P ++ X) (.args Γ σ σ Δ) dσ) = true
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩
    · simp at h
  | sortRefl d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩
  | sortSymm d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    exact ih h
  | sortTrans B d1 d2 ih1 ih2 =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, C⟩ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | sortCong d ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, ⟨S, σ⟩, ⟨S', τ⟩⟩ | _ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    obtain ⟨hSS, h2⟩ := h
    refine ⟨hSS, ?_⟩
    split at h2
    · next Δ hS =>
      rw [gm_get_append X hS]
      exact ih h2
    · simp at h2
  | sortAx k σ dσ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | ⟨Γ, A, B⟩ | _ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    split at h
    · next Δ A' B' hk =>
      rw [gm_get_append X hk]
      show ((A'.subst σ).beq A && (B'.subst σ).beq B && check (P ++ X) (.args Γ σ σ Δ) dσ) = true
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩
    · simp at h
  | argsNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _⟩ | _ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    exact ih h
  | argsCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ | _ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ih h.1, ihs h.2⟩
  | argsEqNil dΓ ih =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | _, _ | _, _ | _⟩ <;>
      simp only [check, Bool.false_eq_true] at h ⊢
    exact ih h
  | argsEqCons d ds ih ihs =>
    intro J h
    rcases J with _ | _ | _ | _ | _ | _ | ⟨Γ, σ, _ | ⟨s, ss⟩, _ | ⟨t, ts⟩, _ | ⟨A, Δ⟩⟩ <;>
      simp only [check, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
    exact ⟨ih h.1, ihs h.2⟩

/-! ## 1–2. History-entry compatibility -/

/-- Label `false`: every A's ExtState extension accepts every certificate that
checks under `gnpRepeatPres false`. -/
theorem gfpm_label_false_accept (cA c'A r : Bool) (d : Deriv)
    (hd : check (gnpRepeatPres false) (gnpReceivedJ r) d = true) :
    check (gfptExt cA c'A) (gnpReceivedJ r) d = true :=
  gfpm_check_append (gnpSignalPres cA) [.op (gnpSignalArity c'A) gnpSort] d
    (gfpm_check_append gnpChangedPres [.op (gnpSignalArity cA) gnpSort] d hd)

/-- Label `true`, only at `cA = false`, where `gnpRepeatPres true` IS a prefix.
At `cA = true` the prefix premise fails; that case is left open. -/
theorem gfpm_label_true_accept_cfalse (c'A r : Bool) (d : Deriv)
    (hd : check (gnpRepeatPres true) (gnpReceivedJ r) d = true) :
    check (gfptExt false c'A) (gnpReceivedJ r) d = true :=
  gfpm_check_append (gnpSignalPres false) [.op (gnpSignalArity c'A) gnpSort] d hd

/-- Every check in `gfptExt` carries over to `gfpsExt2`. -/
theorem gfpm_ext2_of_ext (c c' c'' : Bool) (J : Judgement) (d : Deriv)
    (h : check (gfptExt c c') J d = true) : check (gfpsExt2 c c' c'') J d = true :=
  gfpm_check_append (gfptExt c c') [.op (gnpSignalArity c'') gnpSort] d h

/-! ## 3. Exact shape of a gate-4 refusal on an admitted B -/

/-- Gate 4 passes on every admitted B whose third entry has label `false`. -/
theorem gfpm_gate4_pass_false (ea eb : gfpxData) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hl : e3.1 = false) :
    check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = true := by
  have hm : e3 ∈ eb.history := by rw [hh]; simp
  have hv := heb.2 e3 hm
  rw [hl] at hv
  exact gfpm_label_false_accept ea.choice ea.fresh e3.2.1 e3.2.2 hv

/-- If gate 4 refuses an admitted B, the third entry has label `true` AND
`cA = true`. Nothing here says such a refusal exists. -/
theorem gfpm_gate4_refusal_shape (ea eb : gfpxData) (heb : gfpxInvariant eb)
    (e1 e2 e3 : gnpRepeatEvidence) (rest : List gnpRepeatEvidence) (hh : eb.history = e1 :: e2 :: e3 :: rest)
    (hrej : check (gfptExt ea.choice ea.fresh) (gnpReceivedJ e3.2.1) e3.2.2 = false) :
    e3.1 = true ∧ ea.choice = true := by
  have hm : e3 ∈ eb.history := by rw [hh]; simp
  have hv := heb.2 e3 hm
  have hcase : ∀ b : Bool, b = true ∨ b = false := fun b => by cases b <;> decide
  rcases hcase e3.1 with hph | hph
  · rw [hph] at hv
    rcases hcase ea.choice with hc | hc
    · exact ⟨hph, hc⟩
    · rw [hc] at hrej
      rw [gfpm_label_true_accept_cfalse ea.fresh e3.2.1 e3.2.2 hv] at hrej
      exact absurd hrej (by decide)
  · rw [hph] at hv
    rw [gfpm_label_false_accept ea.choice ea.fresh e3.2.1 e3.2.2 hv] at hrej
    exact absurd hrej (by decide)

/-! ## 4. The rs = [] composite and counterfactual for EVERY valid pB -/

/-- The composite on the `rs = []` images, for ANY valid `pB`; gate 4 is
discharged by the prefix lemma. -/
theorem gfpm_reach_run_any (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 c' : Bool) (m n : Nat) (J : Judgement) (d : Deriv) :
    ∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA pB a1 b1 c'))) (r15NetProofPair J d))
      (.fork (.fork (gtBool (check (gfpsExt2 (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh pB.request) J d))
          (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') pB.request)))
        (.fork (gfpxCode n (gfpsB pA pB a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA pB a1 b1 c')))) N := by
  obtain ⟨_, _, _, _, _, hfA, _⟩ := gfp_driver_exec pA pB hA hB a1 b1 [] 0 0
  have hea : gfpxInvariant (gfphA pA a1 b1 c') := gfpx_of_invariant _ hfA c'
  have heb := gfps_B_valid pA pB hA hB a1 b1 c'
  have hh := (gfps_B_fields pA pB a1 b1 c').2.2.2.2
  have hB1 : check (gnpRepeatPres false) (gnpReceivedJ pB.request) pB.certificate = true := hB.1
  exact gfph_all_served m n (gfphA pA a1 b1 c') (gfpsB pA pB a1 b1 c') hea heb
    (false, a1, gnpRepeatReceivedD false a1) (false, b1, gnpRepeatReceivedD false b1)
    (false, pB.request, pB.certificate) pB.history hh
    (gfpm_label_false_accept (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh pB.request pB.certificate hB1)
    J d

theorem gfpm_peer_valid (r : Bool) (dr : Deriv) (H : List gnpRepeatEvidence)
    (hdr : check (gnpRepeatPres false) (gnpReceivedJ r) dr = true)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true) :
    gnpSignalPeerValid ⟨r, dr, H⟩ :=
  ⟨hdr, hH⟩

/-- Fixed `pA`, `a1`, `b1`, `c'`, counters, `pB.history = H` and the query;
the B peers are `⟨false, d0, H⟩` and `⟨true, d1, H⟩` with ANY valid
certificates. A before installation is identical; both composed runs answer
`tt` vs `leaf` on `gfpsQ6`, against a pre-install `false`. -/
theorem gfpm_counterfactual_any (pA : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (a1 b1 c' : Bool)
    (H : List gnpRepeatEvidence)
    (hH : ∀ e ∈ H, check (gnpRepeatPres e.1) (gnpReceivedJ e.2.1) e.2.2 = true)
    (d0 d1 : Deriv) (hd0 : check (gnpRepeatPres false) (gnpReceivedJ false) d0 = true)
    (hd1 : check (gnpRepeatPres false) (gnpReceivedJ true) d1 = true) (m n : Nat) :
    gfpxOf (gfpSessionFinal pA ⟨false, d0, H⟩ a1 b1 []).1 c' =
      gfpxOf (gfpSessionFinal pA ⟨true, d1, H⟩ a1 b1 []).1 c' ∧
    check (gfptExt (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh) gfpsJ6 gfpsD6 = false ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA ⟨false, d0, H⟩ a1 b1 c'))) gfpsQ6)
      (.fork (.fork Tree.tt (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') false)))
        (.fork (gfpxCode n (gfpsB pA ⟨false, d0, H⟩ a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA ⟨false, d0, H⟩ a1 b1 c')))) N) ∧
    (∃ N, Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA ⟨true, d1, H⟩ a1 b1 c'))) gfpsQ6)
      (.fork (.fork .leaf (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') true)))
        (.fork (gfpxCode n (gfpsB pA ⟨true, d1, H⟩ a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA ⟨true, d1, H⟩ a1 b1 c')))) N) := by
  obtain ⟨N0, h0⟩ := gfpm_reach_run_any pA ⟨false, d0, H⟩ hA (gfpm_peer_valid false d0 H hd0 hH)
    a1 b1 c' m n gfpsJ6 gfpsD6
  obtain ⟨N1, h1⟩ := gfpm_reach_run_any pA ⟨true, d1, H⟩ hA (gfpm_peer_valid true d1 H hd1 hH)
    a1 b1 c' m n gfpsJ6 gfpsD6
  have h0' : Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA ⟨false, d0, H⟩ a1 b1 c'))) gfpsQ6)
      (.fork (.fork (gtBool (check (gfpsExt2 (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh false)
            gfpsJ6 gfpsD6))
          (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') false)))
        (.fork (gfpxCode n (gfpsB pA ⟨false, d0, H⟩ a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA ⟨false, d0, H⟩ a1 b1 c')))) N0 := h0
  have h1' : Tree.EvalC gfphAll
      (.fork (.fork (gfpxCode (m + 1 + 1 + 1) (gfphA pA a1 b1 c'))
        (gfpxCode (n + 1) (gfpsB pA ⟨true, d1, H⟩ a1 b1 c'))) gfpsQ6)
      (.fork (.fork (gtBool (check (gfpsExt2 (gfphA pA a1 b1 c').choice (gfphA pA a1 b1 c').fresh true)
            gfpsJ6 gfpsD6))
          (gfpiCode m (gfpsOf (gfphA pA a1 b1 c') true)))
        (.fork (gfpxCode n (gfpsB pA ⟨true, d1, H⟩ a1 b1 c'))
          (gfpyEv (gfphA pA a1 b1 c') (gfpsB pA ⟨true, d1, H⟩ a1 b1 c')))) N1 := h1
  rw [gfps_op6_nullary] at h0'
  rw [gfps_op6_unary] at h1'
  exact ⟨rfl, gfps_op6_absent _ _, ⟨N0, h0'⟩, ⟨N1, h1'⟩⟩

/-! ## 5. Translation necessity: negative for validity and answers -/

/-- A's UNCHANGED old certificate already checks in every `gfpsExt2`. -/
theorem gfpm_old_cert_ext2 (ea : gfpxData) (hea : gfpxInvariant ea) (c'' : Bool) :
    check (gfpsExt2 ea.choice ea.fresh c'') (gnpReceivedJ ea.bit) ea.certificate = true :=
  gfpm_ext2_of_ext ea.choice ea.fresh c'' (gnpReceivedJ ea.bit) ea.certificate hea.1

/-- The record with the UNTRANSLATED certificate (and the same archive). -/
abbrev gfpmUntranslated (ea : gfpxData) (c'' : Bool) : gfpsData :=
  ⟨ea.choice, ea.fresh, c'', ea.bit, ea.certificate, ea.certificate, ea.history⟩

theorem gfpm_untranslated_inv (ea : gfpxData) (hea : gfpxInvariant ea) (c'' : Bool) :
    gfpsInvariant (gfpmUntranslated ea c'') :=
  ⟨gfpm_old_cert_ext2 ea hea c'', hea.1, hea.2⟩

/-- The untranslated record is admitted by SecondInstall's admission. -/
theorem gfpm_untranslated_admitted (k : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (c'' : Bool) :
    ∃ n, Tree.EvalC gfpiAdmit (gfpiCode k (gfpmUntranslated ea c'')) Tree.tt n :=
  gfpi_admit_ok k _ (gfpm_untranslated_inv ea hea c'')

/-- Its later use answers exactly as the installed record's use does. -/
theorem gfpm_untranslated_use (k : Nat) (ea : gfpxData) (hea : gfpxInvariant ea) (c'' : Bool)
    (J : Judgement) (d : Deriv) :
    ∃ n, Tree.EvalC gfpiUse (.fork (gfpiCode (k + 1) (gfpmUntranslated ea c'')) (r15NetProofPair J d))
      (.fork (gtBool (check (gfpsExt2 ea.choice ea.fresh c'') J d)) (gfpiCode k (gfpmUntranslated ea c''))) n :=
  gfpi_use_served k _ (gfpm_untranslated_inv ea hea c'') J d

end Gat
end TreeCalculus
