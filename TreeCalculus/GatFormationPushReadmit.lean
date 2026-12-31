/-
# N5 lane 2: returned-state readmission and two gated formations (RP2)

NetGate review R1's decisive obligation: re-enter the ACTUAL output of one
`gfpwGate` formation into a second `gfpwGate` formation, using the same
programs and the same returned data. Nothing is assumed about the second
outcome.

## Obstruction to choice-preserving reuse

The old admission contract cannot accept a returned state as it stands.
- A returned peer state is `gnpSignalDataCode k s`, with installed metadata
  `gnpSignalMeta s.choice`. Its current certificate checks in
  `gnpSignalPres s.choice`.
- The gate's envelope pins `gnpRepeatMeta false`, and peer validity
  (`gnpSignalPeerValid`) requires the current certificate to check in
  `gnpRepeatPres false = gnpChangedPres`.
- History evidence is labelled by a Boolean phase and is checked in
  `gnpRepeatPres phase`. Those presentations cover the base and the NULLARY
  installed presentation (`gnpSignalPres false = gnpRepeatPres true`,
  `gfp_retract_nullary_is_repeat`), but not the UNARY one
  (`gnpSignalPres true`). A `choice = true` certificate therefore cannot be
  archived verbatim under the old history contract.
- Executed control `gfpq_ctrl_raw_choice`: re-feeding a raw `choice = true`
  returned state, with no conversion, is refused by `gfpwGate` at the
  envelope, for EVERY allowance, other peer, request and network. For the
  seed, the first formation's A state has `choice = true` (`gfpq_seed_choice`,
  `gfpq_ctrl_raw_seed`). The `choice = false` raw refusal is not proved here.

## Admission contract used

A returned state is readmitted ONLY through the accepted, compiled, paid and
checked retraction `gfpRetract` (GatFormationPushRetract). The frozen session
driver already uses that same program between its own rounds
(`gfpRetractBoth`). It is not a silent reset:
- it validates the full installed metadata against `gnpSignalMeta choice` for
  the state's ACTUAL choice (both choices are handled);
- it checks the current certificate in the current installed presentation and
  transports it by the checked regular morphism `gfpRetractMorph choice`
  (`choice = true`: unary `op4(x)` ↦ `op2(x)`); `gfpRetractD_checked`;
- the protected judgement is fixed (`gfp_retract_protected`) and the protected
  public observation survives (`gfp_retract_protected_observation`);
- it DECREMENTS the actual allowance by exactly one (no reset);
  zero allowance is a real refusal returning `leaf`;
- it keeps the history unchanged (`gfpq_carry`). The transported certificate
  becomes the next current certificate, and the next load pushes it into
  history (`gfpq_second_history`).
Disclosed loss: the private capability is withdrawn (`gfp_base_rejects_private`),
and the unary original certificate is retained only as its checked base
transport.

## Programs

- `gfpqAdapt` is an executed adapter. On input `fork R1 Q`, where
  `R1 = fork (fork DA DB) (fork N2 X)` is the first formation's actual output
  and `Q` is the explicit next request list, it returns
  `fork (fork (fork (gfpRetract DA) (gfpRetract DB)) Q) N2`. That is: both
  returned states are retracted, `Q` is placed in the request slot, and the
  returned network `N2` is projected. The count is exactly
  `kA + kB + 70` (`gfpq_adapt_exec`).
- `gfpqAdaptG = If gfpqShape gfpqAdapt` guards on the output's shape. Every
  first-step refusal output is `stem Z1`, a tag shared by all refusal reasons.
  Such outputs are NOT adapted: the guard returns `stem (fork (stem Z1) Q)`,
  and the second gate refuses that (P). Z1 and Q are retained.
  - Success (S) and repair refusal (R) are both forks, and both are
    readmitted.
  - The step-1 component `X` is dropped from the next input: it is the
    realization readout in S and `leaf` in R, not peer or network state.
    Whether step 1 repaired the network is therefore recoverable from step 1's
    output, not from `Z2` alone.
- `gfpqTwice = gfbComp gfpwGate (gfbComp gfpqAdaptG (pair (gfpwGate ∘ fst) snd))`
  is one executed tree on `fork Z1 Q`. Its count is exactly
  `c1 + a + c2 + 20` (`gfpq_twice_exec`).

## Evidence (UNCOMPILED)

- `gfpq_twice_allraw`: for EVERY `Z1` and `Q`, actual runs exist of step 1, the
  guarded adapter, step 2 and the composed tree. Both steps are classified by
  NetGate's all-raw outcome (`gfpqAllOut`). Either:
  - step 1 refused (`stem Z1`), and step 2 refuses the guard's `stem`; or
  - step 1 is S or R from valid peers with a canonical returned network, the
    adapter retracts each returned state (`gfpqRet`: allowance 0 gives
    `leaf`; allowance `m'+1` gives the retracted peer at `m'`), and both
    retracted peers are valid.
- `gfpq_two_anyQ`: funded readmission (both returned allowances ≥ 1) for any
  `Q`. Step 2 runs on encoded valid peers with a canonical network, and its
  outcome is DERIVED in `gfpqPassOut` (T/F/S/R; the N and V outcomes are
  excluded): `gfpq_pass_classified`.
- `gfpq_funded_two`: with `Q` a canonical request list and matching allowance,
  both steps are S or R (`gfpqSR`), derived from the actual selections.
- `gfpq_seed_two_success`: an executed seed two-step positive run,
  `(false,false,true)` → `(true,false,true)` → `(true,false,false)`.
- `gfpq_seed_step2_refused`: an executed step-2 repair refusal (R) on the
  returned network, which is retained.
- `gfpq_ctrl_exhausted`: if A's returned allowance is 0, the adapter's actual
  retraction refuses (`leaf`) and step 2 refuses at the envelope (P). The
  allowance is not reset.

## Not claimed

- No trace or "no call" theorem. The downstream installed receipt checker
  remains unguarded (CG3).
- No authentication, provenance, replay, funding or physical claims. `Q` and
  the first input are caller-supplied, as before.
- No monotone capability preservation: retraction withdraws the private
  capability.
- No persistence beyond two steps; no general n-step theorem.
- Outcome exclusivity is not stated, and refusals share `stem` tags.
- Retraction counts `kA`, `kB` and gate counts are existential. EvalC only.
- No axiom audit.

Imports only the compiled NetGate. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushNetGate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Data views -/

/-- The first input: valid-shaped peers with both session allowances `≥ 1`. -/
abbrev gfpqZ1 (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (tn : Nat) : Tree :=
  .fork (gfpFRInput pA pB a1 b1 rs (m + 1) (n + 1)) (gfpNetCode f0 f1 f2 tn)

/-- An explicit canonical next request list. -/
abbrev gfpqReq (a b : Bool) (rs : List (Bool × Bool)) : Tree := Tree.encEnv (gfpReq a b :: gfpReqs rs)

/-- The next peers: the paid retraction of the ACTUAL returned states. -/
abbrev gfpqNextA (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) : gnpSignalPeer :=
  gfpRetractPeer (gfpSessionFinal pA pB a1 b1 rs).1

abbrev gfpqNextB (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) : gnpSignalPeer :=
  gfpRetractPeer (gfpSessionFinal pA pB a1 b1 rs).2

/-- Retraction keeps the history and transports the current certificate at the
state's actual choice. -/
theorem gfpq_carry (s : gnpSignalData) :
    (gfpRetractPeer s).request = s.bit ∧
    (gfpRetractPeer s).certificate = gfpRetractD s.choice s.bit s.certificate ∧
    (gfpRetractPeer s).history = s.history := ⟨rfl, rfl, rfl⟩

/-- The second formation's first load archives the transported certificate on
top of the unchanged retained history. -/
theorem gfpq_second_history (s : gnpSignalData) (own received : Bool) :
    (gfpFirstResult (gfpRetractPeer s) own received).history =
      (false, received, gnpRepeatReceivedD false received) ::
        (false, own, gnpRepeatReceivedD false own) ::
          (false, s.bit, gfpRetractD s.choice s.bit s.certificate) :: s.history := rfl

/-! ## The executed adapter -/

def gfpqGetA : Tree := gfbComp Tree.fstT (gfbComp Tree.fstT Tree.fstT)
def gfpqGetB : Tree := gfbComp Tree.sndT (gfbComp Tree.fstT Tree.fstT)
def gfpqGetN : Tree := gfbComp Tree.fstT (gfbComp Tree.sndT Tree.fstT)

/-- Input `fork R1 Q`; output `fork (fork (fork A' B') Q) N2`. -/
def gfpqAdapt : Tree :=
  gnpPairPrograms
    (gnpPairPrograms
      (gnpPairPrograms (gfbComp gfpRetract gfpqGetA) (gfbComp gfpRetract gfpqGetB))
      Tree.sndT)
    gfpqGetN

theorem gfpq_adapt_exec {DA DB N X Q PA PB : Tree} {kA kB : Nat}
    (ha : Tree.EvalC gfpRetract DA PA kA) (hb : Tree.EvalC gfpRetract DB PB kB) :
    Tree.EvalC gfpqAdapt (.fork (.fork (.fork DA DB) (.fork N X)) Q)
      (.fork (.fork (.fork PA PB) Q) N) (kA + kB + 70) := by
  have hR := Tree.gcFst (.fork (.fork DA DB) (.fork N X)) Q
  have hS := r15NetCompose_cost hR (Tree.gcFst (.fork DA DB) (.fork N X))
  have hGA := r15NetCompose_cost hS (Tree.gcFst DA DB)
  have hGB := r15NetCompose_cost hS (Tree.gcSnd DA DB)
  have hT := r15NetCompose_cost hR (Tree.gcSnd (.fork DA DB) (.fork N X))
  have hGN := r15NetCompose_cost hT (Tree.gcFst N X)
  have hQ := Tree.gcSnd (.fork (.fork DA DB) (.fork N X)) Q
  have hP := gnpPairPrograms_exec (r15NetCompose_cost hGA ha) (r15NetCompose_cost hGB hb)
  exact (gnpPairPrograms_exec (gnpPairPrograms_exec hP hQ) hGN).cast (by omega)

/-- Shape guard: is the first component a fork? -/
def gfpqKT : Tree := .fork .leaf Tree.tt
def gfpqShape : Tree := gfbComp (gfprIfFork gfpqKT) Tree.fstT

theorem gfpq_shape_fork (a b Q : Tree) : Tree.EvalC gfpqShape (.fork (.fork a b) Q) Tree.tt 14 :=
  (r15NetCompose_cost (Tree.gcFst (.fork a b) Q)
    (gfpr_if_fork (Tree.EvalC.k Tree.tt (.fork a b)))).cast (by omega)

theorem gfpq_shape_stem (u Q : Tree) : Tree.EvalC gfpqShape (.fork (.stem u) Q) .leaf 13 :=
  (r15NetCompose_cost (Tree.gcFst (.stem u) Q) (gfpr_if_stem gfpqKT u)).cast (by omega)

def gfpqAdaptG : Tree := gfpcIf gfpqShape gfpqAdapt

theorem gfpq_adaptG_exec {DA DB N X Q PA PB : Tree} {kA kB : Nat}
    (ha : Tree.EvalC gfpRetract DA PA kA) (hb : Tree.EvalC gfpRetract DB PB kB) :
    Tree.EvalC gfpqAdaptG (.fork (.fork (.fork DA DB) (.fork N X)) Q)
      (.fork (.fork (.fork PA PB) Q) N) (kA + kB + 93) :=
  (gfpc_if_pass (gfpq_shape_fork (.fork DA DB) (.fork N X) Q) (gfpq_adapt_exec ha hb)).cast (by omega)

/-- A refused first step (`stem`) is not adapted. -/
theorem gfpq_adaptG_stem (u Q : Tree) :
    Tree.EvalC gfpqAdaptG (.fork (.stem u) Q) (.stem (.fork (.stem u) Q)) 22 :=
  gfpc_if_refuse (gfpq_shape_stem u Q)

/-- Retraction of a valid returned state at ANY allowance: refusal at 0,
the retracted peer one token lower otherwise. -/
abbrev gfpqRet (s : gnpSignalData) (m : Nat) (P : Tree) : Prop :=
  (m = 0 ∧ P = .leaf) ∨ (∃ m', m = m' + 1 ∧ P = gnpSignalPeerCode m' (gfpRetractPeer s))

theorem gfpq_retract_total (s : gnpSignalData) (h : gnpSignalInvariant s) (m : Nat) :
    ∃ P k, Tree.EvalC gfpRetract (gnpSignalDataCode m s) P k ∧ gfpqRet s m P := by
  cases m with
  | zero =>
    obtain ⟨k, hk⟩ := gfp_retract_data_no_allowance s
    exact ⟨_, k, hk, Or.inl ⟨rfl, rfl⟩⟩
  | succ m' =>
    obtain ⟨k, hk⟩ := gfp_retract_data_exec s m' h.1
    exact ⟨_, k, hk, Or.inr ⟨m', rfl, rfl⟩⟩

/-! ## The two-formation tree -/

/-- Input `fork Z1 Q`: run the gate on `Z1`, keep `Q`. -/
def gfpqFirst : Tree := gnpPairPrograms (gfbComp gfpwGate Tree.fstT) Tree.sndT

def gfpqTwice : Tree := gfbComp gfpwGate (gfbComp gfpqAdaptG gfpqFirst)

theorem gfpq_twice_exec {Z1 Q R1 Z2 R2 : Tree} {c1 a c2 : Nat}
    (h1 : Tree.EvalC gfpwGate Z1 R1 c1) (ha : Tree.EvalC gfpqAdaptG (.fork R1 Q) Z2 a)
    (h2 : Tree.EvalC gfpwGate Z2 R2 c2) :
    Tree.EvalC gfpqTwice (.fork Z1 Q) R2 (c1 + a + c2 + 20) := by
  have hf := gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst Z1 Q) h1) (Tree.gcSnd Z1 Q)
  exact (r15NetCompose_cost (r15NetCompose_cost hf ha) h2).cast (by omega)

theorem gfpq_twice_unique {I R R' : Tree} {c c' : Nat} (h : Tree.EvalC gfpqTwice I R c)
    (h' : Tree.EvalC gfpqTwice I R' c') : R = R' :=
  (Tree.EvalC.det h h').1

/-! ## Classification views -/

/-- NetGate's all-raw outcome, verbatim. -/
abbrev gfpqAllOut (Z R : Tree) : Prop :=
  (R = .stem Z ∧ ((∃ c, Tree.EvalC gfprZ Z .leaf c) ∨
      (∃ c1 c2, Tree.EvalC gfprZ Z Tree.tt c1 ∧ Tree.EvalC gfpcCert Z .leaf c2))) ∨
  (∃ tA pA tB pB L N, Z = gfpwZ tA pA tB pB L N ∧ gfpwEncOut tA pA tB pB L N R)

/-- The valid-peer, canonical-network part of `gfpwEncOut` (T/F/S/R). -/
abbrev gfpqPassOut (tA : Nat) (pA : gnpSignalPeer) (tB : Nat) (pB : gnpSignalPeer) (L N : Tree)
    (f0 f1 f2 : Bool) (tn : Nat) (R : Tree) : Prop :=
  (R = .stem (gfpwZ tA pA tB pB L N) ∧ ∃ ts u, L = gfpnSpine ts (.stem u)) ∨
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
          R = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 tn) .leaf))))))

theorem gfpq_refine {tA : Nat} {pA : gnpSignalPeer} {tB : Nat} {pB : gnpSignalPeer} {L N R : Tree}
    (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (hN : ∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn) (h : gfpwEncOut tA pA tB pB L N R) :
    ∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn ∧ gfpqPassOut tA pA tB pB L N f0 f1 f2 tn R := by
  rcases h with ⟨_, _, hn⟩ | ⟨f0, f1, f2, tn, he, ⟨_, hinv⟩ | ⟨_, _, hrest⟩⟩
  · exact absurd hN hn
  · exact (hinv ⟨hA, hB⟩).elim
  · exact ⟨f0, f1, f2, tn, he, hrest⟩

/-- Any actual `gfpwGate` run on encoded VALID peers with a canonical network
has a T/F/S/R outcome. -/
theorem gfpq_pass_classified {tA : Nat} {pA : gnpSignalPeer} {tB : Nat} {pB : gnpSignalPeer}
    {L N R : Tree} {c : Nat} (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (hN : ∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn)
    (h : Tree.EvalC gfpwGate (gfpwZ tA pA tB pB L N) R c) :
    ∃ f0 f1 f2 tn, N = gfpNetCode f0 f1 f2 tn ∧ gfpqPassOut tA pA tB pB L N f0 f1 f2 tn R := by
  obtain ⟨R', c', h', hout⟩ := gfpw_encoded tA pA tB pB L N
  have he : R = R' := (Tree.EvalC.det h h').1
  subst he
  exact gfpq_refine hA hB hN hout

/-- Every NetGate outcome is a shared `stem` refusal or a fork from valid peers
with a canonical returned network (S or R). -/
theorem gfpq_out_cases {Z R : Tree} (h : gfpqAllOut Z R) :
    R = .stem Z ∨
    ∃ pA pB a1 b1 rs m n N2 X, gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
      R = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X) ∧
      ∃ g0 g1 g2 t2, N2 = gfpNetCode g0 g1 g2 t2 := by
  rcases h with ⟨hR, _⟩ | ⟨tA, pA, tB, pB, L, N, hZ, hout⟩
  · exact Or.inl hR
  · rcases hout with ⟨hR, _, _⟩ | ⟨f0, f1, f2, tn, _, hrest⟩
    · exact Or.inl (by rw [hZ]; exact hR)
    · rcases hrest with ⟨hR, _⟩ | ⟨hA, hB, hpass⟩
      · exact Or.inl (by rw [hZ]; exact hR)
      · rcases hpass with ⟨hR, _⟩ | ⟨ts, _, hpre⟩
        · exact Or.inl (by rw [hZ]; exact hR)
        · rcases hpre with ⟨hR, _⟩ | ⟨a1, b1, rs, m, n, _, _, _, hfin⟩
          · exact Or.inl (by rw [hZ]; exact hR)
          · rcases hfin with ⟨t', g0, g1, g2, _, _, hR, _⟩ | ⟨_, hR⟩
            · exact Or.inr ⟨pA, pB, a1, b1, rs, m, n, _, _, hA, hB, hR, g0, g1, g2, t', rfl⟩
            · exact Or.inr ⟨pA, pB, a1, b1, rs, m, n, _, _, hA, hB, hR, f0, f1, f2, tn, rfl⟩

/-! ## Whole two-formation all-raw theorem -/

/-- For EVERY first input and EVERY next request tree, the composed tree runs;
both steps are classified, and the adapter's input is the actual first output. -/
theorem gfpq_twice_allraw (Z1 Q : Tree) :
    ∃ R1 Z2 R2 c1 a c2,
      Tree.EvalC gfpwGate Z1 R1 c1 ∧ Tree.EvalC gfpqAdaptG (.fork R1 Q) Z2 a ∧
      Tree.EvalC gfpwGate Z2 R2 c2 ∧ Tree.EvalC gfpqTwice (.fork Z1 Q) R2 (c1 + a + c2 + 20) ∧
      gfpqAllOut Z1 R1 ∧ gfpqAllOut Z2 R2 ∧
      ((R1 = .stem Z1 ∧ Z2 = .stem (.fork R1 Q) ∧ R2 = .stem Z2) ∨
       (∃ pA pB a1 b1 rs m n N2 X PA PB,
          gnpSignalPeerValid pA ∧ gnpSignalPeerValid pB ∧
          R1 = .fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X) ∧
          (∃ g0 g1 g2 t2, N2 = gfpNetCode g0 g1 g2 t2) ∧
          gfpqRet (gfpSessionFinal pA pB a1 b1 rs).1 m PA ∧
          gfpqRet (gfpSessionFinal pA pB a1 b1 rs).2 n PB ∧
          gnpSignalPeerValid (gfpqNextA pA pB a1 b1 rs) ∧
          gnpSignalPeerValid (gfpqNextB pA pB a1 b1 rs) ∧
          Z2 = .fork (.fork (.fork PA PB) Q) N2)) := by
  obtain ⟨R1, c1, h1, hout1⟩ := gfpw_allraw Z1
  rcases gfpq_out_cases hout1 with hR | ⟨pA, pB, a1, b1, rs, m, n, N2, X, hA, hB, hR, hN⟩
  · subst hR
    have ha := gfpq_adaptG_stem Z1 Q
    obtain ⟨cz, hz⟩ := gfpr_z_exec (.stem (.fork (.stem Z1) Q))
    have hz' : Tree.EvalC gfprZ (.stem (.fork (.stem Z1) Q)) .leaf cz := hz
    have h2 : Tree.EvalC gfpwGate (.stem (.fork (.stem Z1) Q)) (.stem (.stem (.fork (.stem Z1) Q)))
        (cz + 9) := gfpc_if_refuse hz'
    exact ⟨_, _, _, c1, _, _, h1, ha, h2, gfpq_twice_exec h1 ha h2, hout1,
      Or.inl ⟨rfl, Or.inl ⟨cz, hz'⟩⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  · subst hR
    obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs m n
    obtain ⟨PA, kA, hkA, hrA⟩ := gfpq_retract_total _ hfA m
    obtain ⟨PB, kB, hkB, hrB⟩ := gfpq_retract_total _ hfB n
    have ha := gfpq_adaptG_exec (N := N2) (X := X) (Q := Q) hkA hkB
    obtain ⟨R2, c2, h2, hout2⟩ := gfpw_allraw (.fork (.fork (.fork PA PB) Q) N2)
    exact ⟨_, _, R2, c1, _, c2, h1, ha, h2, gfpq_twice_exec h1 ha h2, hout1, hout2,
      Or.inr ⟨pA, pB, a1, b1, rs, m, n, N2, X, PA, PB, hA, hB, rfl, hN, hrA, hrB,
        gfp_retract_peer_valid _ hfA, gfp_retract_peer_valid _ hfB, rfl⟩⟩

/-! ## Funded steps with derived outcomes -/

/-- S/R outcome of one funded formation, as a function of the actual selection. -/
abbrev gfpqSR (f0 f1 f2 : Bool) (tn : Nat) (c : Bool) (N2 X : Tree) : Prop :=
  (∃ t' g0 g1 g2, tn = t' + 1 ∧ gfpSelChange (f0, f1, f2) c = some (g0, g1, g2) ∧
     N2 = gfpNetCode g0 g1 g2 t' ∧ X = gfpRealizeOut g0 g1 g2) ∨
  (gfpRepairOut (f0, f1, f2) tn c = .leaf ∧ N2 = gfpNetCode f0 f1 f2 tn ∧ X = .leaf)

theorem gfpq_sr_net {f0 f1 f2 : Bool} {tn : Nat} {c : Bool} {N2 X : Tree}
    (h : gfpqSR f0 f1 f2 tn c N2 X) : ∃ g0 g1 g2 t2, N2 = gfpNetCode g0 g1 g2 t2 := by
  rcases h with ⟨t', g0, g1, g2, _, _, hN, _⟩ | ⟨_, hN, _⟩
  · exact ⟨g0, g1, g2, t', hN⟩
  · exact ⟨f0, f1, f2, tn, hN⟩

theorem gfpq_first_cases (f0 f1 f2 c : Bool) (tn : Nat) :
    gfpRepairOut (f0, f1, f2) tn c = .leaf ∨
    ∃ t' g0 g1 g2, tn = t' + 1 ∧ gfpSelChange (f0, f1, f2) c = some (g0, g1, g2) := by
  cases tn with
  | zero => left; cases f0 <;> cases f1 <;> cases f2 <;> cases c <;> rfl
  | succ t' =>
    cases f0 <;> cases f1 <;> cases f2 <;> cases c <;>
      first
      | exact Or.inl rfl
      | exact Or.inr ⟨t', _, _, _, rfl, rfl⟩

theorem gfpq_step_success (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2)) :
    ∃ c, Tree.EvalC gfpwGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) c := by
  have hc := (gfpv_admits_iff pA pB (m + 2 * rs.length + 1) (n + 2 * rs.length + 1)
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)) (gfpNetCode f0 f1 f2 (t + 1))).2 ⟨hA, hB⟩
  obtain ⟨k, hk⟩ := Tree.Eval.cost (gfpv_gate_success pA pB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel hc).2.2.2
  exact gfpw_lift_encoded _ _ _ _ _ f0 f1 f2 (t + 1) hk

theorem gfpq_step_refused (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (tn : Nat)
    (hro : gfpRepairOut (f0, f1, f2) tn (gfpLastPair (a1, b1) rs).2 = .leaf) :
    ∃ c, Tree.EvalC gfpwGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 tn))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode f0 f1 f2 tn) .leaf)) c := by
  have hc := (gfpv_admits_iff pA pB (m + 2 * rs.length + 1) (n + 2 * rs.length + 1)
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)) (gfpNetCode f0 f1 f2 tn)).2 ⟨hA, hB⟩
  obtain ⟨_, _, k, hk⟩ := gfpv_gate_repair_refused pA pB a1 b1 rs m n f0 f1 f2 tn hro hc
  exact gfpw_lift_encoded _ _ _ _ _ f0 f1 f2 tn hk

/-- One funded formation from valid peers: an actual run, S or R derived. -/
theorem gfpq_first (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    ∃ N2 X c, Tree.EvalC gfpwGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 tn))
        (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork N2 X)) c ∧
      gfpqSR f0 f1 f2 tn (gfpLastPair (a1, b1) rs).2 N2 X := by
  rcases gfpq_first_cases f0 f1 f2 (gfpLastPair (a1, b1) rs).2 tn with hro | ⟨t', g0, g1, g2, rfl, hsel⟩
  · obtain ⟨c, hc⟩ := gfpq_step_refused pA pB hA hB a1 b1 rs m n f0 f1 f2 tn hro
    exact ⟨_, _, c, hc, Or.inr ⟨hro, rfl, rfl⟩⟩
  · obtain ⟨c, hc⟩ := gfpq_step_success pA pB hA hB a1 b1 rs m n f0 f1 f2 t' g0 g1 g2 hsel
    exact ⟨_, _, c, hc, Or.inl ⟨t', g0, g1, g2, rfl, hsel, rfl, rfl⟩⟩

/-- Chaining: any actual first run ending in the returned session states at
allowances `m+1, n+1`, and any actual second run on the adapter's output,
compose through the single tree `gfpqTwice` with the actual retractions. -/
theorem gfpq_chain (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (Z1 N2 X Q R2 : Tree) {c1 c2 : Nat}
    (h1 : Tree.EvalC gfpwGate Z1
      (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) (n + 1)) (.fork N2 X)) c1)
    (h2 : Tree.EvalC gfpwGate
      (gfpwZ m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2) R2 c2) :
    ∃ kA kB,
      Tree.EvalC gfpRetract (gnpSignalDataCode (m + 1) (gfpSessionFinal pA pB a1 b1 rs).1)
        (gnpSignalPeerCode m (gfpqNextA pA pB a1 b1 rs)) kA ∧
      Tree.EvalC gfpRetract (gnpSignalDataCode (n + 1) (gfpSessionFinal pA pB a1 b1 rs).2)
        (gnpSignalPeerCode n (gfpqNextB pA pB a1 b1 rs)) kB ∧
      Tree.EvalC gfpqAdaptG (.fork (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) (n + 1)) (.fork N2 X)) Q)
        (gfpwZ m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2) (kA + kB + 93) ∧
      Tree.EvalC gfpqTwice (.fork Z1 Q) R2 (c1 + (kA + kB + 93) + c2 + 20) := by
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs (m + 1) (n + 1)
  obtain ⟨kA, hkA⟩ := gfp_retract_data_exec (gfpSessionFinal pA pB a1 b1 rs).1 m hfA.1
  obtain ⟨kB, hkB⟩ := gfp_retract_data_exec (gfpSessionFinal pA pB a1 b1 rs).2 n hfB.1
  have ha : Tree.EvalC gfpqAdaptG
      (.fork (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) (n + 1)) (.fork N2 X)) Q)
      (gfpwZ m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2) (kA + kB + 93) :=
    gfpq_adaptG_exec hkA hkB
  exact ⟨kA, kB, hkA, hkB, ha, gfpq_twice_exec h1 ha h2⟩

/-- Funded readmission for ANY next request tree `Q`: step 2 runs on the
retracted (valid) peers and the projected canonical network; its outcome is
derived in T/F/S/R. -/
theorem gfpq_two_anyQ (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA) (hB : gnpSignalPeerValid pB)
    (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) (Q : Tree) :
    ∃ N2 X R2 c1 kA kB c2,
      Tree.EvalC gfpwGate (gfpqZ1 pA pB a1 b1 rs m n f0 f1 f2 tn)
        (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) (n + 1)) (.fork N2 X)) c1 ∧
      gfpqSR f0 f1 f2 tn (gfpLastPair (a1, b1) rs).2 N2 X ∧
      Tree.EvalC gfpqAdaptG (.fork (.fork (gfpFRSession pA pB a1 b1 rs (m + 1) (n + 1)) (.fork N2 X)) Q)
        (gfpwZ m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2) (kA + kB + 93) ∧
      Tree.EvalC gfpwGate (gfpwZ m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2) R2 c2 ∧
      Tree.EvalC gfpqTwice (.fork (gfpqZ1 pA pB a1 b1 rs m n f0 f1 f2 tn) Q) R2
        (c1 + (kA + kB + 93) + c2 + 20) ∧
      gnpSignalPeerValid (gfpqNextA pA pB a1 b1 rs) ∧ gnpSignalPeerValid (gfpqNextB pA pB a1 b1 rs) ∧
      ∃ g0 g1 g2 t2, N2 = gfpNetCode g0 g1 g2 t2 ∧
        gfpqPassOut m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2 g0 g1 g2 t2 R2 := by
  obtain ⟨N2, X, c1, h1, hsr⟩ := gfpq_first pA pB hA hB a1 b1 rs (m + 1) (n + 1) f0 f1 f2 tn
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs (m + 1) (n + 1)
  have hvA : gnpSignalPeerValid (gfpqNextA pA pB a1 b1 rs) := gfp_retract_peer_valid _ hfA
  have hvB : gnpSignalPeerValid (gfpqNextB pA pB a1 b1 rs) := gfp_retract_peer_valid _ hfB
  obtain ⟨R2, c2, h2, _⟩ :=
    gfpw_encoded m (gfpqNextA pA pB a1 b1 rs) n (gfpqNextB pA pB a1 b1 rs) Q N2
  obtain ⟨kA, kB, _, _, ha, ht⟩ := gfpq_chain pA pB hA hB a1 b1 rs m n _ N2 X Q R2 h1 h2
  exact ⟨N2, X, R2, c1, kA, kB, c2, h1, hsr, ha, h2, ht, hvA, hvB,
    gfpq_pass_classified hvA hvB (gfpq_sr_net hsr) h2⟩

/-- Funded two-step with a canonical next request list and matching allowance:
BOTH outcomes are S or R, derived from the actual selections. -/
theorem gfpq_funded_two (pA pB : gnpSignalPeer) (hA : gnpSignalPeerValid pA)
    (hB : gnpSignalPeerValid pB) (a1 b1 : Bool) (rs : List (Bool × Bool)) (a2 b2 : Bool)
    (rs2 : List (Bool × Bool)) (m n : Nat) (f0 f1 f2 : Bool) (tn : Nat) :
    ∃ N2 X N3 X2 c1 kA kB c2,
      Tree.EvalC gfpwGate
        (gfpqZ1 pA pB a1 b1 rs (m + 2 * rs2.length + 1) (n + 2 * rs2.length + 1) f0 f1 f2 tn)
        (.fork (gfpFRSession pA pB a1 b1 rs (m + 2 * rs2.length + 1 + 1) (n + 2 * rs2.length + 1 + 1))
          (.fork N2 X)) c1 ∧
      gfpqSR f0 f1 f2 tn (gfpLastPair (a1, b1) rs).2 N2 X ∧
      Tree.EvalC gfpqAdaptG
        (.fork (.fork (gfpFRSession pA pB a1 b1 rs (m + 2 * rs2.length + 1 + 1)
          (n + 2 * rs2.length + 1 + 1)) (.fork N2 X)) (gfpqReq a2 b2 rs2))
        (.fork (gfpFRInput (gfpqNextA pA pB a1 b1 rs) (gfpqNextB pA pB a1 b1 rs) a2 b2 rs2 m n) N2)
        (kA + kB + 93) ∧
      Tree.EvalC gfpwGate
        (.fork (gfpFRInput (gfpqNextA pA pB a1 b1 rs) (gfpqNextB pA pB a1 b1 rs) a2 b2 rs2 m n) N2)
        (.fork (gfpFRSession (gfpqNextA pA pB a1 b1 rs) (gfpqNextB pA pB a1 b1 rs) a2 b2 rs2 m n)
          (.fork N3 X2)) c2 ∧
      (∃ g0 g1 g2 t2, N2 = gfpNetCode g0 g1 g2 t2 ∧
        gfpqSR g0 g1 g2 t2 (gfpLastPair (a2, b2) rs2).2 N3 X2) ∧
      Tree.EvalC gfpqTwice
        (.fork (gfpqZ1 pA pB a1 b1 rs (m + 2 * rs2.length + 1) (n + 2 * rs2.length + 1) f0 f1 f2 tn)
          (gfpqReq a2 b2 rs2))
        (.fork (gfpFRSession (gfpqNextA pA pB a1 b1 rs) (gfpqNextB pA pB a1 b1 rs) a2 b2 rs2 m n)
          (.fork N3 X2)) (c1 + (kA + kB + 93) + c2 + 20) := by
  obtain ⟨N2, X, c1, h1, hsr1⟩ := gfpq_first pA pB hA hB a1 b1 rs (m + 2 * rs2.length + 1 + 1)
    (n + 2 * rs2.length + 1 + 1) f0 f1 f2 tn
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec pA pB hA hB a1 b1 rs
    (m + 2 * rs2.length + 1 + 1) (n + 2 * rs2.length + 1 + 1)
  have hvA : gnpSignalPeerValid (gfpqNextA pA pB a1 b1 rs) := gfp_retract_peer_valid _ hfA
  have hvB : gnpSignalPeerValid (gfpqNextB pA pB a1 b1 rs) := gfp_retract_peer_valid _ hfB
  obtain ⟨g0, g1, g2, t2, hN⟩ := gfpq_sr_net hsr1
  subst hN
  obtain ⟨N3, X2, c2, h2, hsr2⟩ := gfpq_first _ _ hvA hvB a2 b2 rs2 m n g0 g1 g2 t2
  obtain ⟨kA, kB, _, _, ha, ht⟩ := gfpq_chain pA pB hA hB a1 b1 rs (m + 2 * rs2.length + 1)
    (n + 2 * rs2.length + 1) _ _ X (gfpqReq a2 b2 rs2) _ h1 h2
  exact ⟨_, X, N3, X2, c1, kA, kB, c2, h1, hsr1, ha, h2, ⟨g0, g1, g2, t2, rfl, hsr2⟩, ht⟩

/-! ## Seed instances -/

/-- The seed's returned A state carries `choice = true` metadata. -/
theorem gfpq_seed_choice (a1 : Bool) :
    (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).1.choice = true := rfl

/-- Two successful formations in sequence from the seed:
`(false,false,true)` → `(true,false,true)` → `(true,false,false)`. -/
theorem gfpq_seed_two_success (a1 a2 : Bool) (m n t : Nat) :
    ∃ c, Tree.EvalC gfpqTwice
      (.fork (gfpqZ1 (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []
          (m + 2 * ([] : List (Bool × Bool)).length + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1)
          false false true (t + 1 + 1))
        (gfpqReq a2 false []))
      (.fork (gfpFRSession (gfpqNextA (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
          (gfpqNextB (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []) a2 false [] m n)
        (.fork (gfpNetCode true false false t) (gfpRealizeOut true false false))) c := by
  have hv0 := gnpSignal_peer_seed_valid false
  have hv1 := gnpSignal_peer_seed_valid true
  obtain ⟨c1, h1⟩ := gfpq_step_success _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1 + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1 + 1)
    false false true (t + 1) true false true rfl
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1 + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1 + 1)
  obtain ⟨c2, h2⟩ := gfpq_step_success
    (gfpqNextA (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
    (gfpqNextB (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
    (gfp_retract_peer_valid _ hfA) (gfp_retract_peer_valid _ hfB) a2 false [] m n
    true false true t true false false rfl
  obtain ⟨_, _, _, _, _, ht⟩ := gfpq_chain _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1)
    _ _ _ (gfpqReq a2 false []) _ h1 h2
  exact ⟨_, ht⟩

/-- Step-2 repair refusal (R) on the returned network, which is retained. -/
theorem gfpq_seed_step2_refused (a1 a2 : Bool) (m n t : Nat) :
    ∃ c, Tree.EvalC gfpqTwice
      (.fork (gfpqZ1 (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []
          (m + 2 * ([] : List (Bool × Bool)).length + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1)
          false false true (t + 1 + 1))
        (gfpqReq a2 true []))
      (.fork (gfpFRSession (gfpqNextA (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
          (gfpqNextB (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []) a2 true [] m n)
        (.fork (gfpNetCode true false true (t + 1)) .leaf)) c := by
  have hv0 := gnpSignal_peer_seed_valid false
  have hv1 := gnpSignal_peer_seed_valid true
  obtain ⟨c1, h1⟩ := gfpq_step_success _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1 + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1 + 1)
    false false true (t + 1) true false true rfl
  obtain ⟨_, _, _, _, _, hfA, hfB⟩ := gfp_driver_exec _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1 + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1 + 1)
  obtain ⟨c2, h2⟩ := gfpq_step_refused
    (gfpqNextA (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
    (gfpqNextB (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [])
    (gfp_retract_peer_valid _ hfA) (gfp_retract_peer_valid _ hfB) a2 true [] m n
    true false true (t + 1) rfl
  obtain ⟨_, _, _, _, _, ht⟩ := gfpq_chain _ _ hv0 hv1 a1 true []
    (m + 2 * ([] : List (Bool × Bool)).length + 1) (n + 2 * ([] : List (Bool × Bool)).length + 1)
    _ _ _ (gfpqReq a2 true []) _ h1 h2
  exact ⟨_, ht⟩

/-! ## Controls -/

/-- Necessity of conversion for `choice = true`: a raw returned state in the A
slot is refused at the envelope, whatever the other slots hold. -/
theorem gfpq_ctrl_raw_choice (s : gnpSignalData) (hs : s.choice = true) (k : Nat) (DB Q N : Tree) :
    ∃ c, Tree.EvalC gfpwGate (.fork (.fork (.fork (gnpSignalDataCode k s) DB) Q) N)
      (.stem (.fork (.fork (.fork (gnpSignalDataCode k s) DB) Q) N)) c := by
  obtain ⟨c, hc⟩ := gfpr_z_exec (.fork (.fork (.fork (gnpSignalDataCode k s) DB) Q) N)
  cases hz : gfprZOk (.fork (.fork (.fork (gnpSignalDataCode k s) DB) Q) N) with
  | false =>
    rw [hz] at hc
    exact ⟨_, gfpc_if_refuse hc⟩
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := gfpr_z_sound _ hz
    have h1 := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).1).1).1
    unfold gnpSignalDataCode gnpSignalConfig gfprEnvCode at h1
    have h2 := (Tree.fork.inj (Tree.fork.inj h1).1).1
    unfold gnpSignalMeta gnpRepeatMeta at h2
    have h3 := (Tree.fork.inj h2).1
    rw [hs] at h3
    exact absurd (gfp_gtBool_injective true false h3) (by decide)

/-- The seed's actual returned states, re-fed with no conversion, are refused. -/
theorem gfpq_ctrl_raw_seed (a1 : Bool) (m n : Nat) (Q N : Tree) :
    ∃ c, Tree.EvalC gfpwGate
      (.fork (.fork (gfpFRSession (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n) Q) N)
      (.stem (.fork (.fork (gfpFRSession (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] m n)
        Q) N)) c :=
  gfpq_ctrl_raw_choice _ (gfpq_seed_choice a1) m _ Q N

/-- A `leaf` (refused retraction) in the A slot is refused at the envelope. -/
theorem gfpq_leafA_refused (PB Q N : Tree) :
    ∃ c, Tree.EvalC gfpwGate (.fork (.fork (.fork .leaf PB) Q) N)
      (.stem (.fork (.fork (.fork .leaf PB) Q) N)) c := by
  obtain ⟨c, hc⟩ := gfpr_z_exec (.fork (.fork (.fork .leaf PB) Q) N)
  cases hz : gfprZOk (.fork (.fork (.fork .leaf PB) Q) N) with
  | false =>
    rw [hz] at hc
    exact ⟨_, gfpc_if_refuse hc⟩
  | true =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := gfpr_z_sound _ hz
    have h1 := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).1).1).1
    unfold gfprEnvCode at h1
    cases h1

/-- No allowance reset: when A's returned allowance is 0, the adapter's actual
retraction refuses and the second formation is refused (P). -/
theorem gfpq_ctrl_exhausted (a1 : Bool) (n t : Nat) (Q : Tree) :
    ∃ Z2 c, Tree.EvalC gfpqTwice
        (.fork (.fork (gfpFRInput (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true [] 0 (n + 1))
          (gfpNetCode false false true (t + 1))) Q) (.stem Z2) c ∧
      Z2 = .fork (.fork (.fork .leaf
        (gnpSignalPeerCode n (gfpqNextB (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []))) Q)
        (gfpNetCode true false true t) := by
  have hv0 := gnpSignal_peer_seed_valid false
  have hv1 := gnpSignal_peer_seed_valid true
  obtain ⟨c1, h1⟩ := gfpq_step_success _ _ hv0 hv1 a1 true [] 0 (n + 1) false false true t
    true false true rfl
  obtain ⟨_, _, _, _, _, _, hfB⟩ := gfp_driver_exec _ _ hv0 hv1 a1 true [] 0 (n + 1)
  obtain ⟨kA, hkA⟩ := gfp_retract_data_no_allowance
    (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).1
  obtain ⟨kB, hkB⟩ := gfp_retract_data_exec
    (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).2 n hfB.1
  have ha := gfpq_adaptG_exec (N := gfpNetCode true false true t) (X := gfpRealizeOut true false true)
    (Q := Q) hkA hkB
  obtain ⟨c2, h2⟩ := gfpq_leafA_refused
    (gnpSignalPeerCode n (gfpRetractPeer
      (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).2)) Q
    (gfpNetCode true false true t)
  exact ⟨_, _, gfpq_twice_exec h1 ha h2, rfl⟩

end Gat
end TreeCalculus
