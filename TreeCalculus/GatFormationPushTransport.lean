/-
# N5 lane 2: checked current-to-current transport into an extended installed presentation

Roadmap B prerequisite for a positive RP2-strong. This is NOT itself
RP2-strong. It is the checked transport that a non-retracting second
installation would need. Erase R1 showed that the frozen formation discards
installed peer slots, so any positive route needs new programs. This layer
builds the first one: a migration out of the ACTUAL installed presentation
that keeps the installed private operation.

## The extension (an explicit minimal choice)

`gfptExt c c' = gnpSignalPres c ++ [.op (gnpSignalArity c') gnpSort]`.
- Slots 0–3 are the protected public base `gnpChangedPres`.
- Slot 4 is the installed private operation at its ACTUAL arity
  `gnpSignalArity c`, unchanged.
- Slot 5 is a FRESH operation at arity `gnpSignalArity c'`.
It is a pure append, so every existing declaration keeps its index and
signature. This is why the old arity and the protected laws are preserved
(see `gfpt_protected` and `gfpt_private_fixed`). The fresh arity `c'` is a
parameter of the extension, not data read from the state.

The morphism is the identity inclusion `gmIdM (gnpSignalPres c)` with
obligation derivations `gmInclD (gfptExt c c') (gnpSignalPres c)`. This is
exactly the accepted pattern of `gnpSignalMorph`/`gnpSignalDs` (base into the
installed presentation), one level up.

## Contracts (original checkers, no assumed endpoint)

- `gfpt_ext_scoped`, `gfpt_checked`, `gfpt_regular`: the ORIGINAL
  `scoped`/`gmCheck`/`gmRegular`, decided by the kernel for all four `(c, c')`.
- `gfpt_protected`: protected public judgements `gnpReceivedJ bit` are fixed.
  `gfpt_private_fixed`: the installed private judgement is fixed at its own
  arity.
- `gfptD_checked`: the transported current certificate checks in the
  extension. It comes from `gmD_ok` and the actual current check; nothing is
  assumed about the target.
- `gfpt_generic`: for ANY scoped `P`, `Q`, checked regular `F`/`ds`, `J` with
  `gmArgsOK`, and a checked `d`, the composed ACTUAL translator-then-receiver
  tree on `r15NetProofPair J d` runs to `tt`.

## Executed migration of the ACTUAL installed state

- `gfptMigrate c'`: on a state record `D`, it reads `D`'s own choice tag,
  selects the matching translator (same `P`, `Q`, `F`, `ds`), fetches `D`'s
  actual current pair, and runs the frozen executed `r15NetTranslate`.
- `gfptCheckExt c'`: the same, followed by the matching extension receiver
  (`r15NetReceiver P Q F ds`, which checks in `Q`).
- `gfpt_migrate_exec`, `gfpt_check_ext_exec`: on every encoded invariant
  installed state (both choices), the migration outputs the transported pair
  and the target receiver answers `tt`. The premise needed is the current
  check `h.1`.
- `gfpt_admitted_migrates`: from an ACTUAL `gfpkAdmit` run to `tt` on ANY
  tree `D` (Installed's every-tree admission), `D` is an invariant installed
  state and the migration and target check run.

## The old capability is kept, and the fresh slot adds something

- **Kept (behaviour, not only data).**
  - `gfpt_private_ext_check`, `gfpt_private_receipts`: the extension receipt
    answers the canonical private query `gnpSignalPrivatePair w` EXACTLY as
    the installed receipt does: `gtBool (decide (c = w))`.
  - `gfpt_private_kept`, `gfpt_private_transported`: the TRANSPORTED private
    derivation is accepted.
- **Added.** `gfpt_fresh_new`, `gfpt_fresh_receipts`: the fresh-slot term
  `op 5` checks in the extension (`tt` from the extension receipt), while
  the same canonical pair is refused by the installed receipt (`leaf`).
- **Inhabited.** `gfpt_seed_example`: the seed's actual returned A state
  (`choice = true`) is admitted. Its migration is accepted by the target. The
  extension receipt still serves its private request `true`, and it newly
  serves the fresh slot that the old receipt refuses.

## Missing bridge to positive RP2-strong (not built here)

- An installed-state representation for the extension: metadata carrying
  `gtPres (gfptExt c c')`, the extension receipt and capability code, plus
  its recognizer.
- A failure-aware ingest or installer whose route table has rows for
  `gnpSignalMeta c` and produces that state, testing success before
  continuing (Erase R1 ER2).
- A session round consuming still-installed returned states, and its
  repair/realize stage.
- A gated paid use after the second formation, with the second network and
  requests held fixed and only the step-1 capability differing, plus an
  all-pair theorem with a counter ledger.
- What history does with the original current certificate is not decided
  here. The transported certificate would become current; whether and how
  the original unary certificate is archived remains open.

## Limits

- Costs: the tag fetch (13) and the selection dispatch (1/2) are exact; the
  translator, receiver and pair-fetch counts are existential. No cost bound.
- "Fresh adds something" is shown for the canonical derivation `tmD` only.
  General non-derivability of `op 5` in the old presentation is not claimed.
- No authentication, provenance, replay or funding. No CG3 change. No axiom
  audit. The frozen Erase/Readmit programs are not used, and no retraction is
  involved.

Imports only the compiled Installed. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushInstalled

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Generic executed transport contract -/

/-- For ANY checked regular morphism between scoped presentations, the actual
translator followed by the actual target receiver accepts the translated
certificate. -/
theorem gfpt_generic (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement) (d : Deriv)
    (hP : P.scoped = true) (hQ : Q.scoped = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) (hc : check P J d = true) (hA : gmArgsOK J) :
    ∃ n, Tree.EvalC (gfbComp (r15NetReceiver P Q F ds) (r15NetTranslate P Q F ds))
      (r15NetProofPair J d) Tree.tt n := by
  obtain ⟨u, hu⟩ := r15NetTranslate_total P Q F ds J d hc hF hR
  obtain ⟨v, hv⟩ := r15NetReceiver_total P Q F ds (gmJ F J) (gmD P Q F ds J d)
  rw [gmD_ok hP hQ hF hR d hc hA] at hv
  exact ⟨_, r15NetCompose_cost hu hv⟩

/-! ## The minimal extension and its checked inclusion -/

def gfptExt (c c' : Bool) : Pres := gnpSignalPres c ++ [.op (gnpSignalArity c') gnpSort]

def gfptMorph (c : Bool) : GmMorph := gmIdM (gnpSignalPres c)

def gfptDs (c c' : Bool) : List Deriv := gmInclD (gfptExt c c') (gnpSignalPres c)

theorem gfpt_ext_scoped (c c' : Bool) : (gfptExt c c').scoped = true := by
  cases c <;> cases c' <;> decide +kernel

theorem gfpt_checked (c c' : Bool) :
    gmCheck (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c') = true := by
  cases c <;> cases c' <;> decide +kernel

theorem gfpt_regular (c c' : Bool) : gmRegular (gnpSignalPres c) (gfptDs c c') = true := by
  cases c <;> cases c' <;> decide +kernel

/-- The protected public judgements are fixed by the inclusion. -/
theorem gfpt_protected (c bit : Bool) : gmJ (gfptMorph c) (gnpReceivedJ bit) = gnpReceivedJ bit := by
  cases c <;> cases bit <;> first | rfl | decide +kernel

/-- The installed private judgement is fixed at its own actual arity. -/
theorem gfpt_private_fixed (c : Bool) : gmJ (gfptMorph c) (gnpSignalPrivateJ c) = gnpSignalPrivateJ c := by
  cases c <;> first | rfl | decide +kernel

/-! ## Transport of a current certificate -/

def gfptD (c c' bit : Bool) (d : Deriv) : Deriv :=
  gmD (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c') (gnpReceivedJ bit) d

theorem gfptD_checked (c c' bit : Bool) (d : Deriv)
    (hc : check (gnpSignalPres c) (gnpReceivedJ bit) d = true) :
    check (gfptExt c c') (gnpReceivedJ bit) (gfptD c c' bit d) = true := by
  have h := gmD_ok (gnpSignal_scoped c) (gfpt_ext_scoped c c') (gfpt_checked c c') (gfpt_regular c c') d hc
    (show gmArgsOK (gnpReceivedJ bit) from by cases bit <;> trivial)
  rwa [gfpt_protected c bit] at h

/-! ## The installed private capability in the extension -/

def gfptPrivD (c c' : Bool) : Deriv :=
  gmD (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c') (gnpSignalPrivateJ c) (gnpSignalPrivateD c)

theorem gfpt_private_kept (c c' : Bool) :
    check (gfptExt c c') (gnpSignalPrivateJ c) (gfptPrivD c c') = true := by
  have h := gmD_ok (gnpSignal_scoped c) (gfpt_ext_scoped c c') (gfpt_checked c c') (gfpt_regular c c')
    (gnpSignalPrivateD c) (gnpSignal_private_self c) trivial
  rwa [gfpt_private_fixed c] at h

/-- The canonical private query is answered in the extension exactly as in the
installed presentation (`gnpSignal_private_check`). -/
theorem gfpt_private_ext_check (c c' w : Bool) :
    check (gfptExt c c') (gnpSignalPrivateJ w) (gnpSignalPrivateD w) = decide (c = w) := by
  cases c <;> cases c' <;> cases w <;> decide +kernel

/-! ## The fresh slot -/

def gfptFreshTerm (c' : Bool) : Tm := .op 5 (if c' then [gnpZero] else [])

def gfptFreshJ (c' : Bool) : Judgement := .tm [] (gfptFreshTerm c') gnpSort

def gfptFreshD (c c' : Bool) : Deriv := tmD (gfptExt c c') [] (gfptFreshTerm c')

def gfptFreshPair (c c' : Bool) : Tree := r15NetProofPair (gfptFreshJ c') (gfptFreshD c c')

theorem gfpt_fresh_new (c c' : Bool) :
    check (gfptExt c c') (gfptFreshJ c') (gfptFreshD c c') = true ∧
    check (gnpSignalPres c) (gfptFreshJ c') (gfptFreshD c c') = false := by
  cases c <;> cases c' <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-! ## The executed programs -/

def gfptTranslate (c c' : Bool) : Tree :=
  r15NetTranslate (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c')

def gfptReceipt (c c' : Bool) : Tree :=
  r15NetReceiver (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c')

/-- Selection of the translator by the record's own choice tag. -/
def gfptSel (c' : Bool) : Tree :=
  .fork (.fork (gfptTranslate false c') (.fork .leaf (gfptTranslate true c'))) .leaf

def gfptSelR (c' : Bool) : Tree :=
  .fork (.fork (gfptReceipt false c') (.fork .leaf (gfptReceipt true c'))) .leaf

theorem gfpt_sel (c' c : Bool) : ∃ n, Tree.EvalC (gfptSel c') (gtBool c) (gfptTranslate c c') n := by
  cases c
  · exact ⟨1, Tree.EvalC.tleaf (gfptTranslate false c') (.fork .leaf (gfptTranslate true c')) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k (gfptTranslate true c') .leaf)⟩

theorem gfpt_selR (c' c : Bool) : ∃ n, Tree.EvalC (gfptSelR c') (gtBool c) (gfptReceipt c c') n := by
  cases c
  · exact ⟨1, Tree.EvalC.tleaf (gfptReceipt false c') (.fork .leaf (gfptReceipt true c')) .leaf⟩
  · exact ⟨2, Tree.EvalC.tstem (Tree.EvalC.k (gfptReceipt true c') .leaf)⟩

/-- On a state record: the selected translator applied to its ACTUAL current pair. -/
def gfptMigrate (c' : Bool) : Tree := .fork (.stem (gfbComp (gfptSel c') gfpkGetTag)) gnpSignalGetPair

/-- The selected extension receiver applied to the migrated pair. -/
def gfptCheckExt (c' : Bool) : Tree := .fork (.stem (gfbComp (gfptSelR c') gfpkGetTag)) (gfptMigrate c')

theorem gfpt_get_tag (k : Nat) (s : gnpSignalData) :
    Tree.EvalC gfpkGetTag (gnpSignalDataCode k s) (gtBool s.choice) 13 :=
  r15NetCompose_cost (r15NetCompose_cost (Tree.gcFst _ _) (Tree.gcFst _ _)) (Tree.gcFst _ _)

theorem gfpt_migrate_exec (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    ∃ n, Tree.EvalC (gfptMigrate c') (gnpSignalDataCode k s)
      (r15NetProofPair (gnpReceivedJ s.bit) (gfptD s.choice c' s.bit s.certificate)) n := by
  obtain ⟨n1, hsel⟩ := gfpt_sel c' s.choice
  obtain ⟨u, hu⟩ := r15NetTranslate_total (gnpSignalPres s.choice) (gfptExt s.choice c')
    (gfptMorph s.choice) (gfptDs s.choice c') (gnpReceivedJ s.bit) s.certificate h.1
    (gfpt_checked s.choice c') (gfpt_regular s.choice c')
  rw [gfpt_protected] at hu
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost (gfpt_get_tag k s) hsel) (gnpSignal_get_pair s k) hu⟩

theorem gfpt_check_ext_exec (k : Nat) (s : gnpSignalData) (h : gnpSignalInvariant s) (c' : Bool) :
    ∃ n, Tree.EvalC (gfptCheckExt c') (gnpSignalDataCode k s) Tree.tt n := by
  obtain ⟨n1, hsel⟩ := gfpt_selR c' s.choice
  obtain ⟨n2, hm⟩ := gfpt_migrate_exec k s h c'
  obtain ⟨v, hv⟩ := r15NetReceiver_total (gnpSignalPres s.choice) (gfptExt s.choice c')
    (gfptMorph s.choice) (gfptDs s.choice c') (gnpReceivedJ s.bit) (gfptD s.choice c' s.bit s.certificate)
  rw [gfptD_checked s.choice c' s.bit s.certificate h.1] at hv
  exact ⟨_, Tree.EvalC.s (r15NetCompose_cost (gfpt_get_tag k s) hsel) hm hv⟩

/-- From an ACTUAL admission run on ANY tree: the record is an invariant
installed state, and its migration and target check run. -/
theorem gfpt_admitted_migrates (D : Tree) {a : Nat} (ha : Tree.EvalC gfpkAdmit D Tree.tt a) (c' : Bool) :
    ∃ (k : Nat) (s : gnpSignalData), D = gnpSignalDataCode k s ∧ gnpSignalInvariant s ∧
      (∃ n, Tree.EvalC (gfptMigrate c') D
        (r15NetProofPair (gnpReceivedJ s.bit) (gfptD s.choice c' s.bit s.certificate)) n) ∧
      (∃ n, Tree.EvalC (gfptCheckExt c') D Tree.tt n) := by
  obtain ⟨b, c, h, hiff⟩ := gfpk_admit_iff D
  have hb : b = true := gfp_gtBool_injective b true (Tree.EvalC.det h ha).1
  obtain ⟨k, s, rfl, hs⟩ := hiff.1 hb
  exact ⟨k, s, rfl, hs, gfpt_migrate_exec k s hs c', gfpt_check_ext_exec k s hs c'⟩

/-! ## Receipt-level preservation and addition -/

theorem gfpt_private_receipts (c c' w : Bool) :
    (∃ n, Tree.EvalC (gfptReceipt c c') (gnpSignalPrivatePair w) (gtBool (decide (c = w))) n) ∧
    (∃ n, Tree.EvalC (gnpSignalReceipt c) (gnpSignalPrivatePair w) (gtBool (decide (c = w))) n) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c')
    (gnpSignalPrivateJ w) (gnpSignalPrivateD w)
  rw [gfpt_private_ext_check] at hu
  obtain ⟨v, hv⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres c) gnpSignalMorph (gnpSignalDs c)
    (gnpSignalPrivateJ w) (gnpSignalPrivateD w)
  rw [gnpSignal_private_check] at hv
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- The transported private derivation is accepted through the actual
translator and extension receiver. -/
theorem gfpt_private_transported (c c' : Bool) :
    ∃ n, Tree.EvalC (gfbComp (gfptReceipt c c') (gfptTranslate c c')) (gnpSignalPrivatePair c) Tree.tt n :=
  gfpt_generic (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c') (gnpSignalPrivateJ c)
    (gnpSignalPrivateD c) (gnpSignal_scoped c) (gfpt_ext_scoped c c') (gfpt_checked c c')
    (gfpt_regular c c') (gnpSignal_private_self c) trivial

theorem gfpt_fresh_receipts (c c' : Bool) :
    (∃ n, Tree.EvalC (gfptReceipt c c') (gfptFreshPair c c') Tree.tt n) ∧
    (∃ n, Tree.EvalC (gnpSignalReceipt c) (gfptFreshPair c c') .leaf n) := by
  obtain ⟨u, hu⟩ := r15NetReceiver_total (gnpSignalPres c) (gfptExt c c') (gfptMorph c) (gfptDs c c')
    (gfptFreshJ c') (gfptFreshD c c')
  obtain ⟨v, hv⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres c) gnpSignalMorph (gnpSignalDs c)
    (gfptFreshJ c') (gfptFreshD c c')
  rw [(gfpt_fresh_new c c').1] at hu
  rw [(gfpt_fresh_new c c').2] at hv
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-! ## Inhabited example on an actual returned state -/

abbrev gfptSeedA (a1 : Bool) : gnpSignalData :=
  (gfpSessionFinal (gnpSignalPeerSeed false) (gnpSignalPeerSeed true) a1 true []).1

theorem gfpt_seed_example (a1 : Bool) (k : Nat) (c' : Bool) :
    (gfptSeedA a1).choice = true ∧
    (∃ n, Tree.EvalC gfpkAdmit (gnpSignalDataCode k (gfptSeedA a1)) Tree.tt n) ∧
    (∃ n, Tree.EvalC (gfptCheckExt c') (gnpSignalDataCode k (gfptSeedA a1)) Tree.tt n) ∧
    (∃ n, Tree.EvalC (gfptReceipt true c') (gnpSignalPrivatePair true) Tree.tt n) ∧
    (∃ n, Tree.EvalC (gfptReceipt true c') (gfptFreshPair true c') Tree.tt n) ∧
    (∃ n, Tree.EvalC (gnpSignalReceipt true) (gfptFreshPair true c') .leaf n) := by
  obtain ⟨_, _, _, _, _, hfA, _⟩ := gfp_driver_exec _ _ (gnpSignal_peer_seed_valid false)
    (gnpSignal_peer_seed_valid true) a1 true [] 0 0
  exact ⟨rfl, gfpk_admit_ok k _ hfA, gfpt_check_ext_exec k _ hfA c',
    (gfpt_private_receipts true c' true).1, (gfpt_fresh_receipts true c').1, (gfpt_fresh_receipts true c').2⟩

end Gat
end TreeCalculus
