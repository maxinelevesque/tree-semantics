/-
# N5 lane 2: an executed raw-record ENVELOPE recognizer before any `gxCheckT`

Addresses PeerGate review R1 findings PV1 and PV2 as far as the accepted codecs
allow. It adds a DISTINCT program `gfprGate`. PeerGate, NumGate, Gate and the
frozen composite are unchanged and run unmodified inside it.

## What is recognized (total, on EVERY tree)

`gfprZ` takes the whole input `Z`, which may be any tree, and returns `tt`
iff `Z = fork (fork (fork A B) L) N` and both peer slots `A` and `B` are
ENVELOPES. An envelope is

  `fork (fork (gnpRepeatMeta false) (num t))
        (fork (fork (gtJ (gnpReceivedJ b)) D)
              (encEnv [fork (gtBool ph) (fork (gtJ (gnpReceivedJ b')) D'), …]))`

with arbitrary trees `D` and `D'` in the certificate slots
(`gfpr_z_sound`, `gfpr_env_ok`). The checks are:
- metadata EXACTLY `gnpRepeatMeta false` (executed equality table);
- allowance a numeral (the compiled total recognizer `gfpnIsNum`);
- every judgement slot one of the two protected received judgements (an
  executed table);
- every history tag `gtBool` (an executed table);
- record, pair and entry spines are forks, and the history spine is a proper
  `encEnv` list. A `stem` tail at any depth fails (the compiled loop's
  malformed branch).

The recognizer contains NO `gxCheckT`. On every tree it returns
`gtBool (gfprZOk Z)` (`gfpr_z_exec`).

## The gate

`gfprGate` runs `gfprZ`:
- `tt` runs the UNCHANGED `gfpvGate` on the same whole input;
- `leaf` selects the program `leaf`, and the output is `stem Z`. In that case
  NO checker has been invoked: the derivation consists only of the recognizer
  and `leaf`.

`gfpr_gate_refuses_raw`: EVERY tree `Z` whose envelope check fails is refused
verbatim, before any checker. This covers forged metadata, non-received
judgement slots, non-Boolean history tags (including the `fork` tag that
PeerGate's dispatch would have used as a presentation), malformed spines and
non-numeral allowances. It restores NumGate's raw-field refusal for the
wrapped program (PV2).

`gfpr_gate_encoded` and `gfpr_gate_success`: on encoded peers
`gnpSignalPeerCode`, the output is exactly PeerGate's. Success still derives
validity CONDITIONALLY, from an actual PeerGate check run.

## Residual, stated exactly (not claimed)

Certificate slots `D` and `D'` are NOT decoded. The accepted codecs give
injectivity of `gtDeriv` (`gtDeriv_eq`) but no decoder and no executed
derivation recognizer. `gxCheckT`'s spec and totality are stated only on
`gtEnc P J d`. So on an envelope whose certificate trees are not in the range
of `gtDeriv`:
- the recognizer passes;
- `gxCheckT` receives `fork (gtPres P) (fork (gtJ J) D)`, which is NOT a
  `gtEnc`;
- the subsequent behaviour is uncharacterized.
`gfpr_env_decode` / `gfpr_hist_decode` show this is the ONLY gap: an
envelope whose certificate trees are `gtDeriv d` images is exactly
`gnpSignalPeerCode t ⟨b, d, hs⟩`. No claim of safe all-raw composition is
made. No authentication, provenance or replay inference is drawn from
syntactic membership.

Costs: the table counts are exact (`W+18`); recognizer totals are
existential; the gate overhead is exact (`+9`). EvalC only.
Imports only the compiled PeerGate. One unchecked layer. UNCOMPILED.
-/
import TreeCalculus.GatFormationPushPeerGate

namespace TreeCalculus
namespace Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option autoImplicit false

/-! ## Executed key tables (exact, total on raw trees) -/

def gfprTT (ks : List Tree) : List (Tree × Tree) := ks.map (fun k => (k, Tree.tt))

def gfprKey : List Tree → Tree → Bool
  | [], _ => false
  | k :: ks, q => if q = k then true else gfprKey ks q

theorem gfpr_lookup (ks : List Tree) (q : Tree) : r15NetLookup (gfprTT ks) q = gtBool (gfprKey ks q) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    show (if q = k then Tree.tt else r15NetLookup (gfprTT ks) q) = gtBool (if q = k then true else gfprKey ks q)
    by_cases hq : q = k
    · rw [if_pos hq, if_pos hq]
      try rfl
    · rw [if_neg hq, if_neg hq]
      exact ih

theorem gfpr_key_iff (ks : List Tree) (q : Tree) : gfprKey ks q = true ↔ q ∈ ks := by
  induction ks with
  | nil => simp [gfprKey]
  | cons k ks ih =>
    by_cases hq : q = k
    · simp [gfprKey, hq]
    · simp [gfprKey, hq, ih]

theorem gfpr_key_false (ks : List Tree) (q : Tree) (h : q ∉ ks) : gfprKey ks q = false := by
  cases hk : gfprKey ks q with
  | false => rfl
  | true => exact absurd ((gfpr_key_iff ks q).1 hk) h

theorem gfpr_tab (ks : List Tree) (q : Tree) :
    Tree.EvalC (r15NetTableCode (gfprTT ks)) q (gtBool (gfprKey ks q)) (r15NetTableW (gfprTT ks) q + 18) := by
  have h := r15NetTable_evalC (gfprTT ks) q
  rw [gfpr_lookup] at h
  exact h

def gfprMetaKs : List Tree := [gnpRepeatMeta false]
def gfprJKs : List Tree := [gtJ (gnpReceivedJ false), gtJ (gnpReceivedJ true)]
def gfprTagKs : List Tree := [Tree.leaf, Tree.stem Tree.leaf]

def gfprMetaTab : Tree := r15NetTableCode (gfprTT gfprMetaKs)
def gfprJTab : Tree := r15NetTableCode (gfprTT gfprJKs)
def gfprTagTab : Tree := r15NetTableCode (gfprTT gfprTagKs)

theorem gfpr_meta_ok : gfprKey gfprMetaKs (gnpRepeatMeta false) = true :=
  (gfpr_key_iff _ _).2 (by simp [gfprMetaKs])

theorem gfpr_j_ok (b : Bool) : gfprKey gfprJKs (gtJ (gnpReceivedJ b)) = true :=
  (gfpr_key_iff _ _).2 (by cases b <;> simp [gfprJKs])

theorem gfpr_tag_ok (ph : Bool) : gfprKey gfprTagKs (gtBool ph) = true :=
  (gfpr_key_iff _ _).2 (by cases ph <;> simp [gfprTagKs, gtBool])

/-! ## Native envelope specification -/

def gfprIsNumB : Tree → Bool
  | .leaf => true
  | .stem u => gfprIsNumB u
  | .fork _ _ => false

def gfprPairOk : Tree → Bool
  | .fork j _ => gfprKey gfprJKs j
  | _ => false

def gfprEntryOk : Tree → Bool
  | .fork g p => gfprKey gfprTagKs g && gfprPairOk p
  | _ => false

def gfprListOk : Tree → Bool
  | .leaf => true
  | .stem _ => false
  | .fork e rest => gfprEntryOk e && gfprListOk rest

def gfprHeadOk : Tree → Bool
  | .fork m t => gfprKey gfprMetaKs m && gfprIsNumB t
  | _ => false

def gfprBodyOk : Tree → Bool
  | .fork p h => gfprPairOk p && gfprListOk h
  | _ => false

def gfprRecOk : Tree → Bool
  | .fork hd bd => gfprHeadOk hd && gfprBodyOk bd
  | _ => false

def gfprPPOk : Tree → Bool
  | .fork a b => gfprRecOk a && gfprRecOk b
  | _ => false

def gfprXOk : Tree → Bool
  | .fork pp _ => gfprPPOk pp
  | _ => false

def gfprZOk : Tree → Bool
  | .fork x _ => gfprXOk x
  | _ => false

theorem gfpr_isnumB_num (n : Nat) : gfprIsNumB (Tree.num n) = true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem gfpr_isnumB_spine (k : Nat) (a b : Tree) : gfprIsNumB (gfpnStems k (.fork a b)) = false := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem gfpr_isnumB_sound (t : Tree) (h : gfprIsNumB t = true) : ∃ n, t = Tree.num n := by
  induction t with
  | leaf => exact ⟨0, rfl⟩
  | stem u ih =>
    obtain ⟨n, rfl⟩ := ih h
    exact ⟨n + 1, rfl⟩
  | fork a b _ _ => simp [gfprIsNumB] at h

/-! ## Executed recognizers -/

def gfprDispF (C : Tree) : Tree := .fork (.fork gfpgKL (.fork .leaf gfpgKL)) (.fork .leaf (.fork .leaf C))

/-- Run `C` on a fork; `leaf` on `leaf` or `stem`. -/
def gfprIfFork (C : Tree) : Tree := .fork (.stem (gfprDispF C)) Tree.idT

theorem gfpr_if_fork {C a b r : Tree} {k : Nat} (h : Tree.EvalC C (.fork a b) r k) :
    Tree.EvalC (gfprIfFork C) (.fork a b) r (k + 8) := by
  have hd : Tree.EvalC (gfprDispF C) (.fork a b) C 3 :=
    Tree.EvalC.tfork (Tree.EvalC.k (.fork .leaf C) a) (Tree.EvalC.k C b)
  exact (Tree.EvalC.s hd (gtiI_run (.fork a b)) h).cast (by omega)

theorem gfpr_if_leaf (C : Tree) : Tree.EvalC (gfprIfFork C) .leaf .leaf 7 := by
  have hd : Tree.EvalC (gfprDispF C) .leaf gfpgKL 1 :=
    Tree.EvalC.tleaf gfpgKL (.fork .leaf gfpgKL) (.fork .leaf (.fork .leaf C))
  exact (Tree.EvalC.s hd (gtiI_run .leaf) (gfpg_kl .leaf)).cast (by omega)

theorem gfpr_if_stem (C u : Tree) : Tree.EvalC (gfprIfFork C) (.stem u) .leaf 8 := by
  have hd : Tree.EvalC (gfprDispF C) (.stem u) gfpgKL 2 := Tree.EvalC.tstem (Tree.EvalC.k gfpgKL u)
  exact (Tree.EvalC.s hd (gtiI_run (.stem u)) (gfpg_kl (.stem u))).cast (by omega)

/-- AND of `F` on the left and `G` on the right component. -/
def gfprAP (F G : Tree) : Tree := gfbComp gfpvAnd (gnpPairPrograms (gfbComp F Tree.fstT) (gfbComp G Tree.sndT))

theorem gfpr_ap {F G a b : Tree} {x y : Bool} {u v : Nat}
    (hF : Tree.EvalC F a (gtBool x) u) (hG : Tree.EvalC G b (gtBool y) v) :
    ∃ c, Tree.EvalC (gfprAP F G) (.fork a b) (gtBool (x && y)) c := by
  obtain ⟨c, hc⟩ := gfpv_and x y
  exact ⟨_, r15NetCompose_cost
    (gnpPairPrograms_exec (r15NetCompose_cost (Tree.gcFst a b) hF) (r15NetCompose_cost (Tree.gcSnd a b) hG)) hc⟩

theorem gfpr_isnum_exec (t : Tree) : ∃ c, Tree.EvalC gfpnIsNum t (gtBool (gfprIsNumB t)) c := by
  rcases gfpn_tree_cases t with ⟨n, rfl⟩ | ⟨k, a, b, rfl⟩
  · rw [gfpr_isnumB_num]
    exact ⟨_, gfpn_is_num n⟩
  · rw [gfpr_isnumB_spine]
    exact ⟨_, gfpn_is_not_num k a b⟩

def gfprPair : Tree := gfprIfFork (gfbComp gfprJTab Tree.fstT)

theorem gfpr_pair_exec (t : Tree) : ∃ c, Tree.EvalC gfprPair t (gtBool (gfprPairOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork j d => exact ⟨_, gfpr_if_fork (r15NetCompose_cost (Tree.gcFst j d) (gfpr_tab gfprJKs j))⟩

def gfprEntry : Tree := gfprIfFork (gfprAP gfprTagTab gfprPair)

theorem gfpr_entry_exec (t : Tree) : ∃ c, Tree.EvalC gfprEntry t (gtBool (gfprEntryOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork g p =>
    obtain ⟨_, hp⟩ := gfpr_pair_exec p
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfprTagKs g) hp
    exact ⟨_, gfpr_if_fork h⟩

def gfprEStep : Tree := gfbComp gfpvAnd (gnpPairPrograms Tree.fstT (gfbComp gfprEntry Tree.sndT))

theorem gfpr_estep (acc : Bool) (e : Tree) :
    ∃ c, Tree.EvalC gfprEStep (.fork (gtBool acc) e) (gtBool (acc && gfprEntryOk e)) c := by
  obtain ⟨_, he⟩ := gfpr_entry_exec e
  obtain ⟨_, ha⟩ := gfpv_and acc (gfprEntryOk e)
  exact ⟨_, r15NetCompose_cost
    (gnpPairPrograms_exec (Tree.gcFst (gtBool acc) e) (r15NetCompose_cost (Tree.gcSnd (gtBool acc) e) he)) ha⟩

/-- The compiled loop body on ANY list-slot tree: proper lists AND, `stem`
tails at any depth give `leaf`. -/
theorem gfpr_list_body (L : Tree) :
    ∀ acc : Bool, ∃ k, Tree.EvalC (gfpLoopBody gfprEStep)
      (.fork (gfpLoopBody gfprEStep) (.fork (gtBool acc) L)) (gtBool (acc && gfprListOk L)) k := by
  induction L with
  | leaf =>
    intro acc
    rw [show (acc && gfprListOk .leaf) = acc by cases acc <;> rfl]
    exact ⟨_, gfp_loop_body_exec (gfpSession.nil (R := gfprEStep) (gtBool acc))⟩
  | stem u _ =>
    intro acc
    rw [show (acc && gfprListOk (.stem u)) = false by cases acc <;> rfl]
    exact ⟨_, gfp_loop_body_malformed gfprEStep (gtBool acc) u⟩
  | fork e rest _ ihr =>
    intro acc
    obtain ⟨c, hc⟩ := gfpr_estep acc e
    obtain ⟨k, hk⟩ := ihr (acc && gfprEntryOk e)
    rw [show (acc && gfprListOk (.fork e rest)) = ((acc && gfprEntryOk e) && gfprListOk rest) by
      cases acc <;> rfl]
    exact ⟨_, gfpn_loop_body_cons hc hk⟩

def gfprList : Tree := gfbComp (gfpLoop gfprEStep) (gnpPairPrograms (.fork .leaf Tree.tt) Tree.idT)

theorem gfpr_list_exec (L : Tree) : ∃ c, Tree.EvalC gfprList L (gtBool (gfprListOk L)) c := by
  obtain ⟨k, hk⟩ := gfpr_list_body L true
  have hx := gnpPairPrograms_exec (Tree.EvalC.k Tree.tt L) (gtiI_run L)
  have hl := r15NetCompose_cost (Tree.EvalC.stem (gfpLoopBody gfprEStep) (.fork Tree.tt L)) hk
  exact ⟨_, r15NetCompose_cost hx hl⟩

def gfprHead : Tree := gfprIfFork (gfprAP gfprMetaTab gfpnIsNum)
def gfprBody : Tree := gfprIfFork (gfprAP gfprPair gfprList)
def gfprRec : Tree := gfprIfFork (gfprAP gfprHead gfprBody)
def gfprPP : Tree := gfprIfFork (gfprAP gfprRec gfprRec)
def gfprX : Tree := gfprIfFork (gfbComp gfprPP Tree.fstT)
/-- The whole-input envelope recognizer. It contains no `gxCheckT`. -/
def gfprZ : Tree := gfprIfFork (gfbComp gfprX Tree.fstT)

theorem gfpr_head_exec (t : Tree) : ∃ c, Tree.EvalC gfprHead t (gtBool (gfprHeadOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork m n =>
    obtain ⟨_, hn⟩ := gfpr_isnum_exec n
    obtain ⟨_, h⟩ := gfpr_ap (gfpr_tab gfprMetaKs m) hn
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpr_body_exec (t : Tree) : ∃ c, Tree.EvalC gfprBody t (gtBool (gfprBodyOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork p h =>
    obtain ⟨_, hp⟩ := gfpr_pair_exec p
    obtain ⟨_, hl⟩ := gfpr_list_exec h
    obtain ⟨_, h'⟩ := gfpr_ap hp hl
    exact ⟨_, gfpr_if_fork h'⟩

theorem gfpr_rec_exec (t : Tree) : ∃ c, Tree.EvalC gfprRec t (gtBool (gfprRecOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a b =>
    obtain ⟨_, ha⟩ := gfpr_head_exec a
    obtain ⟨_, hb⟩ := gfpr_body_exec b
    obtain ⟨_, h⟩ := gfpr_ap ha hb
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpr_pp_exec (t : Tree) : ∃ c, Tree.EvalC gfprPP t (gtBool (gfprPPOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork a b =>
    obtain ⟨_, ha⟩ := gfpr_rec_exec a
    obtain ⟨_, hb⟩ := gfpr_rec_exec b
    obtain ⟨_, h⟩ := gfpr_ap ha hb
    exact ⟨_, gfpr_if_fork h⟩

theorem gfpr_x_exec (t : Tree) : ∃ c, Tree.EvalC gfprX t (gtBool (gfprXOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork pp l =>
    obtain ⟨_, h⟩ := gfpr_pp_exec pp
    exact ⟨_, gfpr_if_fork (r15NetCompose_cost (Tree.gcFst pp l) h)⟩

/-- TOTAL on every tree. -/
theorem gfpr_z_exec (t : Tree) : ∃ c, Tree.EvalC gfprZ t (gtBool (gfprZOk t)) c := by
  cases t with
  | leaf => exact ⟨_, gfpr_if_leaf _⟩
  | stem u => exact ⟨_, gfpr_if_stem _ u⟩
  | fork x n =>
    obtain ⟨_, h⟩ := gfpr_x_exec x
    exact ⟨_, gfpr_if_fork (r15NetCompose_cost (Tree.gcFst x n) h)⟩

/-! ## Envelopes: soundness, completeness and the exact decoding residual -/

/-- A history entry with a RAW certificate tree. -/
def gfprEntryCode (e : Bool × Bool × Tree) : Tree :=
  .fork (gtBool e.1) (.fork (gtJ (gnpReceivedJ e.2.1)) e.2.2)

/-- A peer-record envelope with RAW certificate trees. -/
def gfprEnvCode (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) : Tree :=
  .fork (.fork (gnpRepeatMeta false) (Tree.num t))
    (.fork (.fork (gtJ (gnpReceivedJ b)) D) (Tree.encEnv (hist.map gfprEntryCode)))

theorem gfpr_list_ok_env (hist : List (Bool × Bool × Tree)) :
    gfprListOk (Tree.encEnv (hist.map gfprEntryCode)) = true := by
  induction hist with
  | nil => rfl
  | cons x hist ih =>
    obtain ⟨ph, b, D⟩ := x
    show ((gfprKey gfprTagKs (gtBool ph) && gfprKey gfprJKs (gtJ (gnpReceivedJ b))) &&
      gfprListOk (Tree.encEnv (hist.map gfprEntryCode))) = true
    rw [gfpr_tag_ok, gfpr_j_ok, ih]
    try rfl

/-- Completeness on envelopes: EVERY certificate tree is accepted, which is
exactly why certificate decoding is the residual. -/
theorem gfpr_env_ok (t : Nat) (b : Bool) (D : Tree) (hist : List (Bool × Bool × Tree)) :
    gfprRecOk (gfprEnvCode t b D hist) = true := by
  show ((gfprKey gfprMetaKs (gnpRepeatMeta false) && gfprIsNumB (Tree.num t)) &&
    (gfprKey gfprJKs (gtJ (gnpReceivedJ b)) && gfprListOk (Tree.encEnv (hist.map gfprEntryCode)))) = true
  rw [gfpr_meta_ok, gfpr_isnumB_num, gfpr_j_ok, gfpr_list_ok_env]
  try rfl

def gfprDecEv (e : gnpRepeatEvidence) : Bool × Bool × Tree := (e.1, e.2.1, gtDeriv e.2.2)

theorem gfpr_hist_decode (hs : List gnpRepeatEvidence) :
    Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode) = gnpRepeatHistoryCode hs := by
  induction hs with
  | nil => rfl
  | cons e hs ih =>
    change Tree.fork (gnpRepeatEvidenceCode e) (Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode)) =
      Tree.fork (gnpRepeatEvidenceCode e) (gnpRepeatHistoryCode hs)
    rw [ih]

/-- Round trip: an envelope whose certificate trees are `gtDeriv` images IS
the encoded peer record. -/
theorem gfpr_env_decode (t : Nat) (b : Bool) (d : Deriv) (hs : List gnpRepeatEvidence) :
    gfprEnvCode t b (gtDeriv d) (hs.map gfprDecEv) = gnpSignalPeerCode t ⟨b, d, hs⟩ := by
  rw [gfpv_code]
  change Tree.fork (Tree.fork (gnpRepeatMeta false) (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (Tree.encEnv ((hs.map gfprDecEv).map gfprEntryCode))) =
    Tree.fork (Tree.fork (gnpRepeatMeta false) (Tree.num t))
      (Tree.fork (r15NetProofPair (gnpReceivedJ b) d) (gnpRepeatHistoryCode hs))
  rw [gfpr_hist_decode]

theorem gfpr_rec_ok_code (t : Nat) (p : gnpSignalPeer) : gfprRecOk (gnpSignalPeerCode t p) = true := by
  obtain ⟨b, d, hs⟩ := p
  have h := gfpr_env_ok t b (gtDeriv d) (hs.map gfprDecEv)
  rw [gfpr_env_decode] at h
  exact h

theorem gfpr_pair_sound (p : Tree) (h : gfprPairOk p = true) : ∃ b D, p = .fork (gtJ (gnpReceivedJ b)) D := by
  cases p with
  | leaf => simp [gfprPairOk] at h
  | stem u => simp [gfprPairOk] at h
  | fork j D =>
    have hm := (gfpr_key_iff gfprJKs j).1 h
    simp only [gfprJKs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨false, D, rfl⟩
    · exact ⟨true, D, rfl⟩

theorem gfpr_entry_sound (e : Tree) (h : gfprEntryOk e = true) : ∃ x, e = gfprEntryCode x := by
  cases e with
  | leaf => simp [gfprEntryOk] at h
  | stem u => simp [gfprEntryOk] at h
  | fork g p =>
    change (gfprKey gfprTagKs g && gfprPairOk p) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨b, D, rfl⟩ := gfpr_pair_sound p h.2
    have hm := (gfpr_key_iff gfprTagKs g).1 h.1
    simp only [gfprTagKs, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact ⟨(false, b, D), rfl⟩
    · exact ⟨(true, b, D), rfl⟩

theorem gfpr_list_sound (L : Tree) (h : gfprListOk L = true) :
    ∃ hist : List (Bool × Bool × Tree), L = Tree.encEnv (hist.map gfprEntryCode) := by
  induction L with
  | leaf => exact ⟨[], rfl⟩
  | stem u _ => simp [gfprListOk] at h
  | fork e rest _ ihr =>
    change (gfprEntryOk e && gfprListOk rest) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨x, rfl⟩ := gfpr_entry_sound e h.1
    obtain ⟨hist, rfl⟩ := ihr h.2
    exact ⟨x :: hist, rfl⟩

/-- Soundness: an accepted record is an envelope (certificates still raw). -/
theorem gfpr_rec_sound (R : Tree) (h : gfprRecOk R = true) :
    ∃ t b D hist, R = gfprEnvCode t b D hist := by
  cases R with
  | leaf => simp [gfprRecOk] at h
  | stem u => simp [gfprRecOk] at h
  | fork hd bd =>
    cases hd with
    | leaf => simp [gfprRecOk, gfprHeadOk] at h
    | stem u => simp [gfprRecOk, gfprHeadOk] at h
    | fork m n =>
      cases bd with
      | leaf => simp [gfprRecOk, gfprHeadOk, gfprBodyOk] at h
      | stem u => simp [gfprRecOk, gfprHeadOk, gfprBodyOk] at h
      | fork p hl =>
        change ((gfprKey gfprMetaKs m && gfprIsNumB n) && (gfprPairOk p && gfprListOk hl)) = true at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hm, hn⟩, hp, hlo⟩ := h
        have hm' := (gfpr_key_iff gfprMetaKs m).1 hm
        simp only [gfprMetaKs, List.mem_singleton] at hm'
        subst hm'
        obtain ⟨t, rfl⟩ := gfpr_isnumB_sound n hn
        obtain ⟨b, D, rfl⟩ := gfpr_pair_sound p hp
        obtain ⟨hist, rfl⟩ := gfpr_list_sound hl hlo
        exact ⟨t, b, D, hist, rfl⟩

theorem gfpr_z_sound (Z : Tree) (h : gfprZOk Z = true) :
    ∃ tA bA DA hA tB bB DB hB L N,
      Z = .fork (.fork (.fork (gfprEnvCode tA bA DA hA) (gfprEnvCode tB bB DB hB)) L) N := by
  cases Z with
  | leaf => simp [gfprZOk] at h
  | stem u => simp [gfprZOk] at h
  | fork x N =>
    cases x with
    | leaf => simp [gfprZOk, gfprXOk] at h
    | stem u => simp [gfprZOk, gfprXOk] at h
    | fork pp L =>
      cases pp with
      | leaf => simp [gfprZOk, gfprXOk, gfprPPOk] at h
      | stem u => simp [gfprZOk, gfprXOk, gfprPPOk] at h
      | fork a b =>
        change (gfprRecOk a && gfprRecOk b) = true at h
        rw [Bool.and_eq_true] at h
        obtain ⟨tA, bA, DA, hA, rfl⟩ := gfpr_rec_sound a h.1
        obtain ⟨tB, bB, DB, hB, rfl⟩ := gfpr_rec_sound b h.2
        exact ⟨tA, bA, DA, hA, tB, bB, DB, hB, L, N, rfl⟩

theorem gfpr_z_ok (pA pB : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    gfprZOk (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) = true := by
  change (gfprRecOk (gnpSignalPeerCode tA pA) && gfprRecOk (gnpSignalPeerCode tB pB)) = true
  rw [gfpr_rec_ok_code tA pA, gfpr_rec_ok_code tB pB]
  try rfl

/-! ## The gate -/

def gfprDisp : Tree :=
  .fork (.fork .leaf (.fork (.fork gfpvGate (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf))))
    (.fork .leaf (.fork .leaf .leaf))

def gfprGate : Tree := .fork (.stem (gfbComp gfprDisp gfprZ)) Tree.idT

theorem gfpr_gate_pass {Z R : Tree} {c k : Nat} (hz : Tree.EvalC gfprZ Z Tree.tt c)
    (hv : Tree.EvalC gfpvGate Z R k) : Tree.EvalC gfprGate Z R (c + k + 9) := by
  have hd : Tree.EvalC gfprDisp Tree.tt gfpvGate 2 :=
    Tree.EvalC.tstem (Tree.EvalC.tleaf gfpvGate (.fork .leaf .leaf) (.fork .leaf (.fork .leaf .leaf)))
  exact (Tree.EvalC.s (r15NetCompose_cost hz hd) (gtiI_run Z) hv).cast (by omega)

/-- Refusal: the derivation is the recognizer run plus the program `leaf`;
no checker is invoked. -/
theorem gfpr_gate_refuse {Z : Tree} {c : Nat} (hz : Tree.EvalC gfprZ Z .leaf c) :
    Tree.EvalC gfprGate Z (.stem Z) (c + 9) := by
  have hd : Tree.EvalC gfprDisp .leaf .leaf 1 :=
    Tree.EvalC.tleaf .leaf (.fork (.fork gfpvGate (.fork .leaf .leaf)) (.fork .leaf (.fork .leaf .leaf)))
      (.fork .leaf (.fork .leaf .leaf))
  exact (Tree.EvalC.s (r15NetCompose_cost hz hd) (gtiI_run Z) (Tree.EvalC.leaf Z)).cast (by omega)

/-- EVERY tree whose envelope check fails is refused verbatim. -/
theorem gfpr_gate_refuses_raw (Z : Tree) (h : gfprZOk Z = false) :
    ∃ c, Tree.EvalC gfprZ Z .leaf c ∧ Tree.EvalC gfprGate Z (.stem Z) (c + 9) := by
  obtain ⟨c, hz⟩ := gfpr_z_exec Z
  rw [h] at hz
  exact ⟨c, hz, gfpr_gate_refuse hz⟩

/-- On encoded peers, the output is exactly PeerGate's. -/
theorem gfpr_gate_encoded (pA pB : gnpSignalPeer) (tA tB : Nat) (L N R : Tree) {k : Nat}
    (hv : Tree.EvalC gfpvGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) R k) :
    ∃ c, Tree.EvalC gfprGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N) R c := by
  obtain ⟨c, hz⟩ := gfpr_z_exec (.fork (.fork (.fork (gnpSignalPeerCode tA pA) (gnpSignalPeerCode tB pB)) L) N)
  rw [gfpr_z_ok] at hz
  exact ⟨_, gfpr_gate_pass hz hv⟩

/-- Success carried from PeerGate, still CONDITIONAL on an actual PeerGate
check run returning `tt`. -/
theorem gfpr_gate_success (pA pB : gnpSignalPeer) (a1 b1 : Bool) (rs : List (Bool × Bool)) (m n : Nat)
    (f0 f1 f2 : Bool) (t : Nat) (g0 g1 g2 : Bool)
    (hsel : gfpSelChange (f0, f1, f2) (gfpLastPair (a1, b1) rs).2 = some (g0, g1, g2))
    (hc : ∃ c, Tree.EvalC gfpvCheck (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      Tree.tt c) :
    Tree.Eval gfpFormRepair (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) ∧
    Tree.Eval gfprGate (.fork (gfpFRInput pA pB a1 b1 rs m n) (gfpNetCode f0 f1 f2 (t + 1)))
      (.fork (gfpFRSession pA pB a1 b1 rs m n) (.fork (gfpNetCode g0 g1 g2 t) (gfpRealizeOut g0 g1 g2))) := by
  obtain ⟨_, _, hf, hg⟩ := gfpv_gate_success pA pB a1 b1 rs m n f0 f1 f2 t g0 g1 g2 hsel hc
  obtain ⟨k, hk⟩ := Tree.Eval.cost hg
  obtain ⟨c, hz⟩ := gfpr_gate_encoded pA pB (m + 2 * rs.length + 1) (n + 2 * rs.length + 1)
    (Tree.encEnv (gfpReq a1 b1 :: gfpReqs rs)) (gfpNetCode f0 f1 f2 (t + 1)) _ hk
  exact ⟨hf, hz.eval⟩

/-! ## Controls (each refused before any checker) -/

theorem gfpr_rec_bad_meta (M T rest : Tree) (h : M ≠ gnpRepeatMeta false) :
    gfprRecOk (.fork (.fork M T) rest) = false := by
  have hk : gfprKey gfprMetaKs M = false := gfpr_key_false _ _ (by simpa [gfprMetaKs] using h)
  simp [gfprRecOk, gfprHeadOk, hk]

theorem gfpr_rec_bad_tok (M T rest : Tree) (h : gfprIsNumB T = false) :
    gfprRecOk (.fork (.fork M T) rest) = false := by
  simp [gfprRecOk, gfprHeadOk, h]

theorem gfpr_rec_bad_j (HD J D H : Tree) (h : J ∉ gfprJKs) :
    gfprRecOk (.fork HD (.fork (.fork J D) H)) = false := by
  have hk : gfprKey gfprJKs J = false := gfpr_key_false _ _ h
  simp [gfprRecOk, gfprBodyOk, gfprPairOk, hk]

theorem gfpr_rec_bad_tag (HD P u v p rest : Tree) :
    gfprRecOk (.fork HD (.fork P (.fork (.fork (.fork u v) p) rest))) = false := by
  have hk : gfprKey gfprTagKs (.fork u v) = false := gfpr_key_false _ _ (by simp [gfprTagKs])
  simp [gfprRecOk, gfprBodyOk, gfprListOk, gfprEntryOk, hk]

theorem gfpr_list_stem_tail (es : List Tree) (u : Tree) : gfprListOk (gfpnSpine es (.stem u)) = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change (gfprEntryOk e && gfprListOk (gfpnSpine es (.stem u))) = false
    rw [ih]
    cases gfprEntryOk e <;> rfl

theorem gfpr_rec_stem_tail (HD P : Tree) (es : List Tree) (u : Tree) :
    gfprRecOk (.fork HD (.fork P (gfpnSpine es (.stem u)))) = false := by
  simp [gfprRecOk, gfprBodyOk, gfpr_list_stem_tail]

theorem gfpr_gtJ_ne_leaf (J : Judgement) : gtJ J ≠ Tree.leaf := by
  cases J <;> simp [gtJ]

theorem gfpr_leaf_not_j : (Tree.leaf : Tree) ∉ gfprJKs := by
  intro hm
  simp only [gfprJKs, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e
  · exact gfpr_gtJ_ne_leaf _ e.symm
  · exact gfpr_gtJ_ne_leaf _ e.symm

/-- A peer-A slot failing the envelope makes the whole input refused. -/
theorem gfpr_refuse_A (A B L N : Tree) (hA : gfprRecOk A = false) :
    ∃ c, Tree.EvalC gfprGate (.fork (.fork (.fork A B) L) N) (.stem (.fork (.fork (.fork A B) L) N)) c := by
  obtain ⟨c, _, hg⟩ := gfpr_gate_refuses_raw (.fork (.fork (.fork A B) L) N) (by
    change (gfprRecOk A && gfprRecOk B) = false
    rw [hA]
    try rfl)
  exact ⟨_, hg⟩

/-- Forged metadata, a non-numeral allowance, a `leaf` judgement slot, a
`fork` history tag and a `stem` history tail: all refused before any checker. -/
theorem gfpr_controls (M T R0 D H HD P u v p rest es w B L N : Tree)
    (hM : M ≠ gnpRepeatMeta false) :
    (∃ c, Tree.EvalC gfprGate (.fork (.fork (.fork (.fork (.fork M T) R0) B) L) N)
      (.stem (.fork (.fork (.fork (.fork (.fork M T) R0) B) L) N)) c) ∧
    (∃ c, Tree.EvalC gfprGate
      (.fork (.fork (.fork (.fork (.fork HD (.stem (.fork .leaf .leaf))) R0) B) L) N)
      (.stem (.fork (.fork (.fork (.fork (.fork HD (.stem (.fork .leaf .leaf))) R0) B) L) N)) c) ∧
    (∃ c, Tree.EvalC gfprGate (.fork (.fork (.fork (.fork HD (.fork (.fork .leaf D) H)) B) L) N)
      (.stem (.fork (.fork (.fork (.fork HD (.fork (.fork .leaf D) H)) B) L) N)) c) ∧
    (∃ c, Tree.EvalC gfprGate
      (.fork (.fork (.fork (.fork HD (.fork P (.fork (.fork (.fork u v) p) rest))) B) L) N)
      (.stem (.fork (.fork (.fork (.fork HD (.fork P (.fork (.fork (.fork u v) p) rest))) B) L) N)) c) ∧
    (∃ c, Tree.EvalC gfprGate (.fork (.fork (.fork (.fork HD (.fork P (.fork es (.stem w)))) B) L) N)
      (.stem (.fork (.fork (.fork (.fork HD (.fork P (.fork es (.stem w)))) B) L) N)) c) := by
  refine ⟨gfpr_refuse_A _ B L N (gfpr_rec_bad_meta M T R0 hM),
    gfpr_refuse_A _ B L N (gfpr_rec_bad_tok HD _ R0 rfl),
    gfpr_refuse_A _ B L N (gfpr_rec_bad_j HD .leaf D H gfpr_leaf_not_j),
    gfpr_refuse_A _ B L N (gfpr_rec_bad_tag HD P u v p rest),
    gfpr_refuse_A _ B L N ?_⟩
  exact gfpr_rec_stem_tail HD P [es] w

/-- Valid current evidence, invalid archived entry. -/
def gfprHBad (b : Bool) : gnpSignalPeer := ⟨b, gnpRepeatReceivedD false b, [(false, b, .teleNil)]⟩

/-- The envelope passes, the current certificate checks, the peer is invalid
because of its history, and the gate refuses it verbatim (via PeerGate). -/
theorem gfpr_ctrl_hist_invalid (b : Bool) (q : gnpSignalPeer) (tA tB : Nat) (L N : Tree) :
    gfprZOk (.fork (.fork (.fork (gnpSignalPeerCode tA (gfprHBad b)) (gnpSignalPeerCode tB q)) L) N) = true ∧
    check (gnpRepeatPres false) (gnpReceivedJ b) (gnpRepeatReceivedD false b) = true ∧
    ¬ gnpSignalPeerValid (gfprHBad b) ∧
    ∃ c, Tree.EvalC gfprGate
      (.fork (.fork (.fork (gnpSignalPeerCode tA (gfprHBad b)) (gnpSignalPeerCode tB q)) L) N)
      (.stem (.fork (.fork (.fork (gnpSignalPeerCode tA (gfprHBad b)) (gnpSignalPeerCode tB q)) L) N)) c := by
  have hinv : ¬ gnpSignalPeerValid (gfprHBad b) := by
    intro h
    have h2 := h.2 (false, b, Deriv.teleNil) (List.mem_singleton.2 rfl)
    have h3 : check (gnpRepeatPres false) (gnpReceivedJ b) Deriv.teleNil = true := h2
    rw [gfpv_bad_check] at h3
    cases h3
  obtain ⟨k, hk⟩ := gfpv_gate_refuses_invalid (gfprHBad b) q tA tB L N (fun h => hinv h.1)
  obtain ⟨c, hc⟩ := gfpr_gate_encoded (gfprHBad b) q tA tB L N _ hk
  exact ⟨gfpr_z_ok _ _ _ _ _ _, gnpRepeat_received_checked false b, hinv, _, hc⟩

end Gat
end TreeCalculus
