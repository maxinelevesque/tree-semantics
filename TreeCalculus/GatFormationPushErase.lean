/-
# N5 lane 2: the frozen formation ERASES an installed peer state (program-level obstruction)

Installed review R1's decisive obligation, the obstruction branch: "carry an
admitted installed capability through a second actual formation, or prove at
program level that the frozen formation itself cannot". This module proves
the latter for the UNGATED frozen programs `gfpDriver` and `gfpFormRepair`.
The earlier `gfpwGate` refusal (`gfpk_obstruction_A/_B`) is not reused for
this.

## What the frozen driver does with a peer slot

`gfpDriver = gfpLoop gfpRoundN ∘ gfpFirst`, and
`gfpFirst = ⟨gfpRound1 ∘ ⟨fst, fst ∘ snd⟩, snd ∘ snd⟩`, with
`gfpRound1 = gnpSignalReciprocal ∘ gfpLoadBoth`. The ONLY program that reads
the A (or B) peer slot is the accepted ingest `gnpRepeatIngest`, applied to
`fork A ra` (or `fork B rb`).

`gfpz_driver_factor`: EVERY run of `gfpDriver` on
`fork (fork A B) (fork (fork ra rb) rest)` factors as follows, with no
hypothesis:
- `zA := ingest (fork A ra)` and `zB := ingest (fork B rb)`;
- `y1 := gnpSignalReciprocal (fork zA zB)`;
- `R := gfpLoop gfpRoundN (fork y1 rest)`.
The proof is EvalC inversion of the S-rule (`gfpz_comp_inv`,
`gfpz_pair_inv`) plus det.

## The ingest maps every installed state to `leaf`

`gfpz_ingest_installed`: for EVERY `k`, `s` (both choices) and EVERY message
`M`, `gnpRepeatIngest (fork (gnpSignalDataCode k s) M)` runs to `leaf`. The
steps are:
- its route table is keyed only on `gnpRepeatMeta false` and
  `gnpRepeatMeta true`, and `gnpSignalMeta c` differs from both
  (`gfpk_meta_ne`, `gfpz_meta_ne_true`, each by an executed receipt
  distinguisher or a tag);
- so the lookup misses, giving `gnpReject`, which gives `leaf`;
- the installed state's own stored receipt receives `leaf` and returns
  `leaf`, so the check fails;
- the refresh of `leaf` is `leaf`.
`gfpz_ingest_leaf`: the empty tree `leaf` in the peer slot is ingested to
`leaf` as well.

## Obstruction theorems

- `gfpz_driver_erases_A` / `_B` / `_AB`, `gfpz_form_erases_A` / `_B` /
  `_AB`: any two runs of `gfpDriver`, or of `gfpFormRepair` on
  `fork (fork (fork A B) L) N`, whose A (respectively B, or both) slots hold
  ERASED states, have EQUAL outputs. A state is erased when its ingest
  returns `leaf`; this covers all installed states and `leaf`. The other slot,
  the remaining request list and the network are held fixed. Even the
  message delivered to the erased peer may differ.
- Consequences:
  - `gfpz_form_installed_as_leaf`: the frozen formation treats every
    installed A state exactly as the empty tree `leaf`;
  - `gfpz_form_choice_invisible`: with the second network and requests held
    FIXED, a returned `choice = true` versus `choice = false` installed state
    cannot change any frozen second-formation output;
  - `gfpz_erased_capability` (nonvacuity of the erased information): the
    SAME two states ARE distinguished by the gated use API (`gfpkAsk` answers
    `tt` versus `leaf`), yet every pair of `gfpFormRepair` runs on them
    coincides.
- Control: `gfpz_base_not_erased`. A base peer record is NOT erased, since its
  ingest returns the loaded base record, which is a fork. So the erasure is
  specific to installed (or empty) slots.

So the frozen formation does not reset the installed capability to anything
observable: it DISCARDS the installed state. Neither the capability's
behaviour nor its data can influence a frozen second formation.
Retraction (Readmit) and a post-formation use outside the formation
(Installed) are the only ways the frozen chain carries anything from it.

## Not claimed

- No run of `gfpDriver`/`gfpFormRepair` on installed inputs is shown to EXIST.
  The theorems quantify over all runs (if none exists, the formation also
  cannot use the capability). `gnpSignalReciprocal` on `leaf` peers is not
  characterized.
- No positive RP2-strong construction: no non-retracting installer,
  extended-presentation transport, or second formation is built. The
  missing bridge is an installer from installed metadata into a presentation
  that keeps the old private slot and adds a fresh one, a receipt for it, a
  session round consuming such states, and a repair stage that reads it.
- Session-internal later rounds (`gfpRoundN`) consume their OWN installed
  states via the accepted paid retraction. That is unchanged and is not
  covered by these input-slot theorems.
- Only first request entries of the form `fork ra rb` are covered.
- Output equality only: no costs, traces or trust claims. EvalC only.
- No axiom audit.
-/
import TreeCalculus.GatFormationPushInstalled

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Inversion of the two combinators -/

theorem gfpz_comp_inv {g f x z : Tree} {n : Nat} (h : Tree.EvalC (gfbComp g f) x z n) :
    ∃ y n1 n2, Tree.EvalC f x y n1 ∧ Tree.EvalC g y z n2 := by
  unfold gfbComp at h
  cases h with
  | s hx hy happ =>
    cases hx
    exact ⟨_, _, _, hy, happ⟩

theorem gfpz_pair_inv {f g x r : Tree} {n : Nat} (h : Tree.EvalC (gnpPairPrograms f g) x r n) :
    ∃ a b n1 n2, r = .fork a b ∧ Tree.EvalC f x a n1 ∧ Tree.EvalC g x b n2 := by
  unfold gnpPairPrograms at h
  cases h with
  | s hx hy happ =>
    obtain ⟨y, n1, n2, hf, hl⟩ := gfpz_comp_inv hx
    cases hl
    cases happ
    exact ⟨_, _, _, _, rfl, hf, hy⟩

/-! ## Every driver run factors through the two ingests -/

theorem gfpz_driver_factor (DA PB ra rb rest R : Tree) {c : Nat}
    (h : Tree.EvalC gfpDriver (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) R c) :
    ∃ zA zB y1 n0 n1 n2 n3, Tree.EvalC gnpRepeatIngest (.fork DA ra) zA n0 ∧
      Tree.EvalC gnpRepeatIngest (.fork PB rb) zB n1 ∧
      Tree.EvalC gnpSignalReciprocal (.fork zA zB) y1 n2 ∧
      Tree.EvalC (gfpLoop gfpRoundN) (.fork y1 rest) R n3 := by
  obtain ⟨y, _, _, hF, hL⟩ := gfpz_comp_inv h
  obtain ⟨y1, y2, _, _, rfl, h1, h2⟩ := gfpz_pair_inv hF
  have e2 : y2 = rest := (Tree.EvalC.det h2
    (r15NetCompose_cost (Tree.gcSnd (.fork DA PB) (.fork (.fork ra rb) rest))
      (Tree.gcSnd (.fork ra rb) rest))).1
  rw [e2] at hL
  obtain ⟨m, _, _, hm, hr⟩ := gfpz_comp_inv h1
  have em : m = .fork (.fork DA PB) (.fork ra rb) := (Tree.EvalC.det hm
    (gnpPairPrograms_exec (Tree.gcFst (.fork DA PB) (.fork (.fork ra rb) rest))
      (r15NetCompose_cost (Tree.gcSnd (.fork DA PB) (.fork (.fork ra rb) rest))
        (Tree.gcFst (.fork ra rb) rest)))).1
  rw [em] at hr
  obtain ⟨z, _, _, hz, hrec⟩ := gfpz_comp_inv hr
  obtain ⟨zA, zB, _, _, rfl, hA, hB⟩ := gfpz_pair_inv hz
  obtain ⟨q, _, _, hq, hi⟩ := gfpz_comp_inv hA
  have eqq : q = .fork DA ra := (Tree.EvalC.det hq
    (gnpPairPrograms_exec
      (r15NetCompose_cost (Tree.gcFst (.fork DA PB) (.fork ra rb)) (Tree.gcFst DA PB))
      (r15NetCompose_cost (Tree.gcSnd (.fork DA PB) (.fork ra rb)) (Tree.gcFst ra rb)))).1
  rw [eqq] at hi
  obtain ⟨q', _, _, hq', hi'⟩ := gfpz_comp_inv hB
  have eqq' : q' = .fork PB rb := (Tree.EvalC.det hq'
    (gnpPairPrograms_exec
      (r15NetCompose_cost (Tree.gcFst (.fork DA PB) (.fork ra rb)) (Tree.gcSnd DA PB))
      (r15NetCompose_cost (Tree.gcSnd (.fork DA PB) (.fork ra rb)) (Tree.gcSnd ra rb)))).1
  rw [eqq'] at hi'
  exact ⟨zA, zB, y1, _, _, _, _, hi, hi', hrec, hL⟩

/-! ## The ingest on installed states and on `leaf` -/

theorem gfpz_meta_ne_true (c : Bool) : gnpSignalMeta c ≠ gnpRepeatMeta true := by
  intro he
  unfold gnpSignalMeta gnpRepeatMeta at he
  cases c with
  | false => exact absurd (gfp_gtBool_injective _ _ (Tree.fork.inj he).1) (by decide)
  | true =>
    have hr := (Tree.fork.inj (Tree.fork.inj (Tree.fork.inj he).2).2).1
    obtain ⟨u, hu⟩ := r15NetReceiver_total gnpChangedPres (gnpSignalPres true) gnpSignalMorph
      (gnpSignalDs true) (gnpSignalPrivateJ true) (gnpSignalPrivateD true)
    rw [gnpSignal_private_self true] at hu
    obtain ⟨v, hv⟩ := r15NetReceiver_total gnpSourcePres (gnpRepeatPres true) gnpForeignMorph
      (gnpRepeatForeignDs true) (gnpSignalPrivateJ true) (gnpSignalPrivateD true)
    have hm : check (gnpRepeatPres true) (gnpSignalPrivateJ true) (gnpSignalPrivateD true) = false :=
      gnpSignal_private_check false true
    rw [hm] at hv
    have hu' : Tree.EvalC (gnpRepeatReceipt true) (gnpSignalPrivatePair true) (gtBool true) u := by
      rw [← hr]
      exact hu
    exact absurd (gfp_gtBool_injective _ _ (Tree.EvalC.det hu' hv).1) (by decide)

theorem gfpz_lookup_installed (c : Bool) : r15NetLookup gnpRepeatIngestRows (gnpSignalMeta c) = .leaf := by
  change (if gnpSignalMeta c = gnpRepeatMeta false then Tree.stem (gnpRepeatForeign false)
    else if gnpSignalMeta c = gnpRepeatMeta true then Tree.stem (gnpRepeatForeign true)
    else Tree.leaf) = Tree.leaf
  rw [if_neg (gfpk_meta_ne c), if_neg (gfpz_meta_ne_true c)]

theorem gfpz_lookup_leaf : r15NetLookup gnpRepeatIngestRows .leaf = .leaf := by
  have h0 : (Tree.leaf : Tree) ≠ gnpRepeatMeta false := by
    unfold gnpRepeatMeta
    intro h
    cases h
  have h1 : (Tree.leaf : Tree) ≠ gnpRepeatMeta true := by
    unfold gnpRepeatMeta
    intro h
    cases h
  change (if (Tree.leaf : Tree) = gnpRepeatMeta false then Tree.stem (gnpRepeatForeign false)
    else if (Tree.leaf : Tree) = gnpRepeatMeta true then Tree.stem (gnpRepeatForeign true)
    else Tree.leaf) = Tree.leaf
  rw [if_neg h0, if_neg h1]

/-- Any accepted receiver on the malformed input `leaf` returns `leaf`. -/
theorem gfpz_receiver_leaf (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    ∃ n, Tree.EvalC (r15NetReceiver P Q F ds) .leaf .leaf n := by
  have hs : (r15NetTransferProg P Q F ds)[guProg.length + 1]? = some (r15NetReceiverF Q) := by
    unfold r15NetTransferProg
    rw [List.getElem?_append_right (by omega)]
    simp
  have h : Tree.Run (r15NetTransferProg P Q F ds) [Tree.leaf] (r15NetReceiverF Q) Tree.leaf := by
    unfold r15NetReceiverF
    exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf
  exact gnpEntry_exec hs h

theorem gfpz_refresh_leaf : ∃ p, Tree.EvalC gnpRepeatRefresh .leaf .leaf p := by
  apply gnpEntry_exec (P := [gnpRepeatRefreshF]) (f := 0) (body := gnpRepeatRefreshF) rfl
  unfold gnpRepeatRefreshF
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

theorem gfpz_refresh_ll : ∃ p, Tree.EvalC gnpRepeatRefresh (.fork .leaf .leaf) .leaf p := by
  apply gnpEntry_exec (P := [gnpRepeatRefreshF]) (f := 0) (body := gnpRepeatRefreshF) rfl
  unfold gnpRepeatRefreshF
  apply Tree.Run.caseFork (Tree.Run.var rfl)
  exact Tree.Run.caseLeaf (Tree.Run.var rfl) Tree.Run.leaf

/-- EVERY installed state (either choice, any allowance, certificate or
history), with ANY message, is ingested to `leaf`. -/
theorem gfpz_ingest_installed (k : Nat) (s : gnpSignalData) (M : Tree) :
    ∃ n, Tree.EvalC gnpRepeatIngest (.fork (gnpSignalDataCode k s) M) .leaf n := by
  have ht := r15NetTable_evalC gnpRepeatIngestRows (gnpSignalMeta s.choice)
  rw [gfpz_lookup_installed] at ht
  have hroute := r15NetCompose_cost ht gnpRoute_unwrap_missing
  have hmeta := r15NetCompose_cost (Tree.gcFst (gnpSignalDataCode k s) M) (gnpSignal_get_meta s k)
  have htr := Tree.EvalC.s (r15NetCompose_cost hmeta hroute) (Tree.gcSnd (gnpSignalDataCode k s) M)
    (Tree.EvalC.k Tree.leaf M)
  have hp := gnpPairPrograms_exec htr (Tree.gcFst (gnpSignalDataCode k s) M)
  obtain ⟨u, hu⟩ := gfpz_receiver_leaf gnpChangedPres (gnpSignalPres s.choice) gnpSignalMorph
    (gnpSignalDs s.choice)
  have hcd := Tree.EvalC.s
    (r15NetCompose_cost (Tree.gcSnd Tree.leaf (gnpSignalDataCode k s)) (gnpSignal_get_receipt s k))
    (Tree.gcFst Tree.leaf (gnpSignalDataCode k s)) hu
  have hck := gnpCheckKeep_no hcd
  obtain ⟨p, hrf⟩ := gfpz_refresh_leaf
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost hp hck) hrf⟩

/-- The empty tree in the peer slot is ingested to `leaf` as well. -/
theorem gfpz_ingest_leaf (M : Tree) : ∃ n, Tree.EvalC gnpRepeatIngest (.fork .leaf M) .leaf n := by
  have hf0 : Tree.EvalC Tree.fstT .leaf .leaf 1 := Tree.EvalC.tleaf _ _ _
  have hs0 : Tree.EvalC Tree.sndT .leaf .leaf 1 := Tree.EvalC.tleaf _ _ _
  have hmeta := r15NetCompose_cost (Tree.gcFst Tree.leaf M) (r15NetCompose_cost hf0 hf0)
  have ht := r15NetTable_evalC gnpRepeatIngestRows Tree.leaf
  rw [gfpz_lookup_leaf] at ht
  have hroute := r15NetCompose_cost ht gnpRoute_unwrap_missing
  have htr := Tree.EvalC.s (r15NetCompose_cost hmeta hroute) (Tree.gcSnd Tree.leaf M) (Tree.EvalC.k Tree.leaf M)
  have hp := gnpPairPrograms_exec htr (Tree.gcFst Tree.leaf M)
  have hrc := r15NetCompose_cost (r15NetCompose_cost hf0 hf0)
    (r15NetCompose_cost (r15NetCompose_cost hs0 hs0) hf0)
  have hcd := Tree.EvalC.s (r15NetCompose_cost (Tree.gcSnd Tree.leaf Tree.leaf) hrc)
    (Tree.gcFst Tree.leaf Tree.leaf) (Tree.EvalC.leaf Tree.leaf)
  have hck := gnpCheckKeep_yes hcd
  obtain ⟨p, hrf⟩ := gfpz_refresh_ll
  exact ⟨_, r15NetCompose_cost (r15NetCompose_cost hp hck) hrf⟩

/-- A peer slot is ERASED for a message when the frozen ingest returns `leaf`. -/
abbrev gfpzErased (D M : Tree) : Prop := ∃ n, Tree.EvalC gnpRepeatIngest (.fork D M) .leaf n

theorem gfpz_erased_installed (k : Nat) (s : gnpSignalData) (M : Tree) :
    gfpzErased (gnpSignalDataCode k s) M :=
  gfpz_ingest_installed k s M

theorem gfpz_erased_leaf (M : Tree) : gfpzErased .leaf M := gfpz_ingest_leaf M

/-- Control: a base peer record is NOT erased (its ingest is the loaded record). -/
theorem gfpz_base_not_erased (t : Nat) (p : gnpSignalPeer) (own : Bool) :
    ¬ gfpzErased (gnpSignalPeerCode t p) (gnpSourcePair own) := by
  rintro ⟨n, hn⟩
  obtain ⟨c, hc⟩ := gfp_load_exec p t own
  have he := (Tree.EvalC.det hc hn).1
  unfold gnpSignalPeerCode gnpRepeatDataCode gnpRepeatConfig at he
  cases he

/-! ## Driver erasure -/

theorem gfpz_driver_erases_A {DA DA' PB ra ra' rb rest R R' : Tree} {c c' : Nat}
    (hA : gfpzErased DA ra) (hA' : gfpzErased DA' ra')
    (h : Tree.EvalC gfpDriver (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) R c)
    (h' : Tree.EvalC gfpDriver (.fork (.fork DA' PB) (.fork (.fork ra' rb) rest)) R' c') : R = R' := by
  obtain ⟨zA, zB, y1, _, _, _, _, hiA, hiB, hrec, hL⟩ := gfpz_driver_factor DA PB ra rb rest R h
  obtain ⟨zA', zB', y1', _, _, _, _, hiA', hiB', hrec', hL'⟩ := gfpz_driver_factor DA' PB ra' rb rest R' h'
  obtain ⟨n0, h0⟩ := hA
  obtain ⟨n0', h0'⟩ := hA'
  have e1 : zA = zA' := ((Tree.EvalC.det hiA h0).1).trans ((Tree.EvalC.det hiA' h0').1).symm
  have e2 : zB = zB' := (Tree.EvalC.det hiB hiB').1
  rw [e1, e2] at hrec
  have e3 : y1 = y1' := (Tree.EvalC.det hrec hrec').1
  rw [e3] at hL
  exact (Tree.EvalC.det hL hL').1

theorem gfpz_driver_erases_B {DA PB PB' ra rb rb' rest R R' : Tree} {c c' : Nat}
    (hB : gfpzErased PB rb) (hB' : gfpzErased PB' rb')
    (h : Tree.EvalC gfpDriver (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) R c)
    (h' : Tree.EvalC gfpDriver (.fork (.fork DA PB') (.fork (.fork ra rb') rest)) R' c') : R = R' := by
  obtain ⟨zA, zB, y1, _, _, _, _, hiA, hiB, hrec, hL⟩ := gfpz_driver_factor DA PB ra rb rest R h
  obtain ⟨zA', zB', y1', _, _, _, _, hiA', hiB', hrec', hL'⟩ := gfpz_driver_factor DA PB' ra rb' rest R' h'
  obtain ⟨n0, h0⟩ := hB
  obtain ⟨n0', h0'⟩ := hB'
  have e1 : zA = zA' := (Tree.EvalC.det hiA hiA').1
  have e2 : zB = zB' := ((Tree.EvalC.det hiB h0).1).trans ((Tree.EvalC.det hiB' h0').1).symm
  rw [e1, e2] at hrec
  have e3 : y1 = y1' := (Tree.EvalC.det hrec hrec').1
  rw [e3] at hL
  exact (Tree.EvalC.det hL hL').1

/-- Both slots erased: the output depends on the remaining request list only. -/
theorem gfpz_driver_erases_AB {DA DA' PB PB' ra ra' rb rb' rest R R' : Tree} {c c' : Nat}
    (hA : gfpzErased DA ra) (hA' : gfpzErased DA' ra') (hB : gfpzErased PB rb) (hB' : gfpzErased PB' rb')
    (h : Tree.EvalC gfpDriver (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) R c)
    (h' : Tree.EvalC gfpDriver (.fork (.fork DA' PB') (.fork (.fork ra' rb') rest)) R' c') : R = R' := by
  obtain ⟨zA, zB, y1, _, _, _, _, hiA, hiB, hrec, hL⟩ := gfpz_driver_factor DA PB ra rb rest R h
  obtain ⟨zA', zB', y1', _, _, _, _, hiA', hiB', hrec', hL'⟩ := gfpz_driver_factor DA' PB' ra' rb' rest R' h'
  obtain ⟨n0, h0⟩ := hA
  obtain ⟨n0', h0'⟩ := hA'
  obtain ⟨n1, h1⟩ := hB
  obtain ⟨n1', h1'⟩ := hB'
  have e1 : zA = zA' := ((Tree.EvalC.det hiA h0).1).trans ((Tree.EvalC.det hiA' h0').1).symm
  have e2 : zB = zB' := ((Tree.EvalC.det hiB h1).1).trans ((Tree.EvalC.det hiB' h1').1).symm
  rw [e1, e2] at hrec
  have e3 : y1 = y1' := (Tree.EvalC.det hrec hrec').1
  rw [e3] at hL
  exact (Tree.EvalC.det hL hL').1

/-! ## Formation erasure -/

/-- Any `gfpFormRepair` run factors through a driver run on the first
component; equal driver outputs give equal formation outputs. -/
theorem gfpz_form_congr {Zd Zd' N R R' : Tree} {c c' : Nat}
    (hd : ∀ (d d' : Tree) (n n' : Nat), Tree.EvalC gfpDriver Zd d n → Tree.EvalC gfpDriver Zd' d' n' → d = d')
    (h : Tree.EvalC gfpFormRepair (.fork Zd N) R c) (h' : Tree.EvalC gfpFormRepair (.fork Zd' N) R' c') :
    R = R' := by
  obtain ⟨y, _, _, h12, hS3⟩ := gfpz_comp_inv h
  obtain ⟨y', _, _, h12', hS3'⟩ := gfpz_comp_inv h'
  obtain ⟨w, _, _, hS1, hS2⟩ := gfpz_comp_inv h12
  obtain ⟨w', _, _, hS1', hS2'⟩ := gfpz_comp_inv h12'
  obtain ⟨d1, n1, _, _, rfl, hd1, hn1⟩ := gfpz_pair_inv hS1
  obtain ⟨d1', n1', _, _, rfl, hd1', hn1'⟩ := gfpz_pair_inv hS1'
  obtain ⟨x, _, _, hx, hdrv⟩ := gfpz_comp_inv hd1
  obtain ⟨x', _, _, hx', hdrv'⟩ := gfpz_comp_inv hd1'
  have ex : x = Zd := (Tree.EvalC.det hx (Tree.gcFst Zd N)).1
  have ex' : x' = Zd' := (Tree.EvalC.det hx' (Tree.gcFst Zd' N)).1
  rw [ex] at hdrv
  rw [ex'] at hdrv'
  have ed : d1 = d1' := hd _ _ _ _ hdrv hdrv'
  have en : n1 = N := (Tree.EvalC.det hn1 (Tree.gcSnd Zd N)).1
  have en' : n1' = N := (Tree.EvalC.det hn1' (Tree.gcSnd Zd' N)).1
  rw [ed, en] at hS2
  rw [en'] at hS2'
  have ey : y = y' := (Tree.EvalC.det hS2 hS2').1
  rw [ey] at hS3
  exact (Tree.EvalC.det hS3 hS3').1

theorem gfpz_form_erases_A {DA DA' PB ra ra' rb rest N R R' : Tree} {c c' : Nat}
    (hA : gfpzErased DA ra) (hA' : gfpzErased DA' ra')
    (h : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) N) R c)
    (h' : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA' PB) (.fork (.fork ra' rb) rest)) N) R' c') :
    R = R' :=
  gfpz_form_congr (Zd := .fork (.fork DA PB) (.fork (.fork ra rb) rest))
    (Zd' := .fork (.fork DA' PB) (.fork (.fork ra' rb) rest))
    (fun _ _ _ _ hd hd' => gfpz_driver_erases_A hA hA' hd hd') h h'

theorem gfpz_form_erases_B {DA PB PB' ra rb rb' rest N R R' : Tree} {c c' : Nat}
    (hB : gfpzErased PB rb) (hB' : gfpzErased PB' rb')
    (h : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) N) R c)
    (h' : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA PB') (.fork (.fork ra rb') rest)) N) R' c') :
    R = R' :=
  gfpz_form_congr (Zd := .fork (.fork DA PB) (.fork (.fork ra rb) rest))
    (Zd' := .fork (.fork DA PB') (.fork (.fork ra rb') rest))
    (fun _ _ _ _ hd hd' => gfpz_driver_erases_B hB hB' hd hd') h h'

theorem gfpz_form_erases_AB {DA DA' PB PB' ra ra' rb rb' rest N R R' : Tree} {c c' : Nat}
    (hA : gfpzErased DA ra) (hA' : gfpzErased DA' ra') (hB : gfpzErased PB rb) (hB' : gfpzErased PB' rb')
    (h : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA PB) (.fork (.fork ra rb) rest)) N) R c)
    (h' : Tree.EvalC gfpFormRepair (.fork (.fork (.fork DA' PB') (.fork (.fork ra' rb') rest)) N) R' c') :
    R = R' :=
  gfpz_form_congr (Zd := .fork (.fork DA PB) (.fork (.fork ra rb) rest))
    (Zd' := .fork (.fork DA' PB') (.fork (.fork ra' rb') rest))
    (fun _ _ _ _ hd hd' => gfpz_driver_erases_AB hA hA' hB hB' hd hd') h h'

/-! ## Consequences -/

/-- The frozen formation treats an installed A state exactly as `leaf`. -/
theorem gfpz_form_installed_as_leaf (k : Nat) (s : gnpSignalData) (PB ra rb rest N R R' : Tree) {c c' : Nat}
    (h : Tree.EvalC gfpFormRepair
      (.fork (.fork (.fork (gnpSignalDataCode k s) PB) (.fork (.fork ra rb) rest)) N) R c)
    (h' : Tree.EvalC gfpFormRepair (.fork (.fork (.fork .leaf PB) (.fork (.fork ra rb) rest)) N) R' c') :
    R = R' :=
  gfpz_form_erases_A (gfpz_erased_installed k s ra) (gfpz_erased_leaf ra) h h'

/-- With the second network and every request held FIXED, the returned A
capability (`choice = true` versus `false`) cannot change any frozen
second-formation output. -/
theorem gfpz_form_choice_invisible (k k' : Nat) (s s' : gnpSignalData) (PB ra rb rest N R R' : Tree)
    {c c' : Nat}
    (h : Tree.EvalC gfpFormRepair
      (.fork (.fork (.fork (gnpSignalDataCode k s) PB) (.fork (.fork ra rb) rest)) N) R c)
    (h' : Tree.EvalC gfpFormRepair
      (.fork (.fork (.fork (gnpSignalDataCode k' s') PB) (.fork (.fork ra rb) rest)) N) R' c') :
    R = R' :=
  gfpz_form_erases_A (gfpz_erased_installed k s ra) (gfpz_erased_installed k' s' ra) h h'

/-- Nonvacuity of the erased information: the gated use API distinguishes the
two installed states, yet every pair of frozen formation runs on them
coincides. -/
theorem gfpz_erased_capability (k k' : Nat) (s s' : gnpSignalData) (hc : s.choice ≠ s'.choice) :
    (∃ n, Tree.EvalC gfpkAsk (.fork (gnpSignalDataCode k s) (gtBool s.choice)) Tree.tt n) ∧
    (∃ n, Tree.EvalC gfpkAsk (.fork (gnpSignalDataCode k' s') (gtBool s.choice)) .leaf n) ∧
    (∀ (PB ra rb rest N R R' : Tree) (c c' : Nat),
      Tree.EvalC gfpFormRepair
        (.fork (.fork (.fork (gnpSignalDataCode k s) PB) (.fork (.fork ra rb) rest)) N) R c →
      Tree.EvalC gfpFormRepair
        (.fork (.fork (.fork (gnpSignalDataCode k' s') PB) (.fork (.fork ra rb) rest)) N) R' c' →
      R = R') := by
  refine ⟨?_, ?_, fun PB ra rb rest N R R' c c' h h' =>
    gfpz_form_choice_invisible k k' s s' PB ra rb rest N R R' h h'⟩
  · obtain ⟨n, hn⟩ := gfpk_ask_installed k s s.choice
    rw [decide_eq_true (rfl : s.choice = s.choice)] at hn
    exact ⟨n, hn⟩
  · obtain ⟨n, hn⟩ := gfpk_ask_installed k' s' s.choice
    rw [decide_eq_false (Ne.symm hc)] at hn
    exact ⟨n, hn⟩

/-- On the frozen formation's own canonical input layout: the returned states
of a first formation, re-fed with any second request list and network, are
erased in BOTH slots. -/
theorem gfpz_form_returned_erased (kA kB kA' kB' : Nat) (sA sB sA' sB' : gnpSignalData)
    (a b a' b' : Bool) (rs : List (Bool × Bool)) (N R R' : Tree) {c c' : Nat}
    (h : Tree.EvalC gfpFormRepair
      (.fork (.fork (.fork (gnpSignalDataCode kA sA) (gnpSignalDataCode kB sB))
        (Tree.encEnv (gfpReq a b :: gfpReqs rs))) N) R c)
    (h' : Tree.EvalC gfpFormRepair
      (.fork (.fork (.fork (gnpSignalDataCode kA' sA') (gnpSignalDataCode kB' sB'))
        (Tree.encEnv (gfpReq a' b' :: gfpReqs rs))) N) R' c') :
    R = R' :=
  gfpz_form_erases_AB (gfpz_erased_installed kA sA _) (gfpz_erased_installed kA' sA' _)
    (gfpz_erased_installed kB sB _) (gfpz_erased_installed kB' sB' _) h h'

end Gat
end TreeCalculus
