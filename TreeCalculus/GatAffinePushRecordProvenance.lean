/-
UNCOMPILED N2 push-wave draft (GuardCost review GC3, SelectBridge SB2: chained
selected-record provenance on the same run). No local Lean/lake was run; no
remote check. Imports ONLY the reviewed, targeted-compiled
`GatAffinePushRecordRecognizerCost` (and its reviewed closure); changes no prior
byte and no FO body. One new layer.

# Every edge of the guard's decoded instance is an initial peer record

Same frozen program `garProg ++ r15APIVQ` and trees `r15APIVGuardPipe`,
`r15APIVGuardSolveCheck`; same input tree `I = x.encode`.

* Host functions of the executed held-list semantics, with no choice:
  `r15APPVStep Rv L = (r15APRMerge Rv L).getD Rv` (merge; on a merge conflict the
  receiver KEEPS its old list, status 3), `r15APPVRecv` (the receives of one inbox
  in order), `r15APPVRound` (one synchronous round: every peer reads the same
  snapshot), `r15APPVIter ins K` (`K` rounds), `r15APPVFinal x`.
* Actual runs returning exactly those states, built from the frozen composition
  lemmas only: F12 `r15APPVRecvLog_run`, F15 `r15APPVRound_run`, F16
  `r15APPVAllRound_run`, F17 `r15APPVSched_run`, F26 `r15APPVPipe` (on `x.encode`).
  Recursion on the inbox, the peer index and `K`; no `Classical` choice.
* Invariants threaded through the same functions: `r15APCGOk` (sorted, in range)
  and provenance `r15APPVProv` (every held record of a peer `w < n` occurs in some
  initial list `x.Rs[u]`, `u < n`), by `r15APCG_merge` (`r15APPVFinal_inv`).
* Selection on those final states (`r15APPVSelect_get`): `leaf`, or `stem (fork ⌜n⌝
  (strip (L' v)))` with the cover check on the held list `L' v` of the selected
  peer itself. Cover decoding of that list (`r15APPV_cover_records`): a graph
  `G : r15AffineGraph n m` and offset `b` with that tree `= r15APInstance G b`, and
  for every edge `e` the record `⟨e, src e, dst e, b e⟩` is an element of `L' v`.
* `r15APPVGuard_every`, `r15APPVWrap_every`: for EVERY tree `I`, the SAME unique
  result and count as `r15APQCGuard_every` / `r15APQCWrap_every` (bound
  `r15APQCRecB + GuardC + 18` / `r15APQCRecB + WrapC` kept), and on accepted `I =
  x.encode` the result is `leaf` or the instance (guard) / the original solver's
  witness with the original verifier's `tt` (wrapper) for a `G : r15AffineGraph x.n
  x.m`, `b`, with `r15APPVEdgesFrom x G b`: every edge record of `(G, b)` occurs
  in some initial list `x.Rs.getD u []`, `u < x.n`.
* Riders: the linear rejected-branch bounds (`r15APPVGuard_rejected_linear`,
  `r15APPVWrap_rejected_linear`), and an actual wrapper control on the odd
  self-loop input with the original solver and verifier whose single edge record
  is exactly the initial record (`r15APPV_ctl_loop_wrap`).

Scope. Membership only: the initial records are host-supplied and
unauthenticated; membership is not authenticity, occurrence multiplicity, a
delivery trace, completeness (records may be dropped by conflicts or never
delivered), or an intended graph. Refusal: `leaf` (recognizer, history check or
cover failure) claims no records; a merge conflict keeps the receiver's old list
(no new record enters). The counts are EvalC upper bounds inherited unchanged
from RecognizerCost (unary node count; not physical cost). The provenance chain
itself uses no choice; the every-tree theorems inherit GuardCost's
`Classical.axiomOfChoice` through RecognizerCost's bound; no axiom audit.
-/
import TreeCalculus.GatAffinePushRecordRecognizerCost

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Host semantics of the executed held lists (no choice) -/

/-- One receive: the merged list, or the old list on a merge conflict. -/
def r15APPVStep (Rv L : List r15APRRec) : List r15APRRec := (r15APRMerge Rv L).getD Rv

/-- The receives of one inbox, in order. -/
def r15APPVRecv (L : Nat → List r15APRRec) : List r15APRRec → List Nat → List r15APRRec
  | Rv, [] => Rv
  | Rv, w :: ws => r15APPVRecv L (r15APPVStep Rv (L w)) ws

/-- One synchronous round: peer `v` receives its inbox from the common snapshot `L`. -/
def r15APPVRound (L : Nat → List r15APRRec) (ins : Nat → List Nat) (v : Nat) : List r15APRRec :=
  r15APPVRecv L (L v) (ins v)

/-- `K` rounds. -/
def r15APPVIter (ins : Nat → List Nat) : Nat → (Nat → List r15APRRec) → Nat → List r15APRRec
  | 0, L => L
  | K + 1, L => r15APPVIter ins K (r15APPVRound L ins)

/-- The held lists after the input's own `K` rounds. -/
abbrev r15APPVFinal (x : r15APIVRaw) : Nat → List r15APRRec :=
  r15APPVIter (fun v => x.ins.getD v []) x.K (fun u => x.Rs.getD u [])

/-- Provenance of held lists: every record of a peer `w < n` occurs in some `L0 u`, `u < n`. -/
abbrev r15APPVProv (L0 : Nat → List r15APRRec) (n : Nat) (L : Nat → List r15APRRec) : Prop :=
  ∀ w, w < n → ∀ r ∈ L w, ∃ u, u < n ∧ r ∈ L0 u

/-- Every edge record of `(G, b)` occurs in some initial peer list of `x`. -/
abbrev r15APPVEdgesFrom (x : r15APIVRaw) (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m) :
    Prop :=
  ∀ e : Fin x.m, ∃ u, u < x.n ∧
    (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) ∈ x.Rs.getD u []

/-! ## Invariants: well-formedness and provenance -/

theorem r15APPVStep_ok {n m : Nat} {Rv L : List r15APRRec} (hRv : r15APCGOk n m Rv)
    (hL : r15APCGOk n m L) : r15APCGOk n m (r15APPVStep Rv L) := by
  unfold r15APPVStep
  cases hm : r15APRMerge Rv L with
  | none => exact hRv
  | some C => exact r15APCG_mergeOk hRv hL hm

theorem r15APPVStep_mem {Rv L : List r15APRRec} (hRv : r15APRSorted 0 Rv = true)
    (hL : r15APRSorted 0 L = true) : ∀ r ∈ r15APPVStep Rv L, r ∈ Rv ∨ r ∈ L := by
  unfold r15APPVStep
  cases hm : r15APRMerge Rv L with
  | none => exact fun r hr => Or.inl hr
  | some C => exact fun r hr => (r15APCG_merge Rv L C 0 hRv hL hm).2 r hr

theorem r15APPVRecv_ok {n m : Nat} (L : Nat → List r15APRRec)
    (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec, r15APCGOk n m Rv →
      r15APCGOk n m (r15APPVRecv L Rv ws)
  | [], _, _, hRv => hRv
  | w :: ws, hw, Rv, hRv =>
    r15APPVRecv_ok L hL ws (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (r15APPVStep Rv (L w))
      (r15APPVStep_ok hRv (hL w (hw w List.mem_cons_self)))

theorem r15APPVRecv_mem {n m : Nat} (L : Nat → List r15APRRec)
    (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec, r15APCGOk n m Rv →
      ∀ r ∈ r15APPVRecv L Rv ws, r ∈ Rv ∨ ∃ w ∈ ws, r ∈ L w
  | [], _, _, _, _, hr => Or.inl hr
  | w :: ws, hw, Rv, hRv, r, hr => by
    have hwn : w < n := hw w List.mem_cons_self
    have hS := r15APPVStep_ok hRv (hL w hwn)
    rcases r15APPVRecv_mem L hL ws (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (r15APPVStep Rv (L w)) hS r hr with h | ⟨w', hw', h⟩
    · rcases r15APPVStep_mem hRv.1 (hL w hwn).1 r h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨w, List.mem_cons_self, h1⟩
    · exact Or.inr ⟨w', List.mem_cons_of_mem _ hw', h⟩

theorem r15APPVRound_ok {n m : Nat} (L : Nat → List r15APRRec)
    (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) : ∀ w, w < n → r15APCGOk n m (r15APPVRound L ins w) :=
  fun w hw => r15APPVRecv_ok L hL (ins w) (hins w) (L w) (hL w hw)

theorem r15APPVRound_prov {n m : Nat} (L0 L : Nat → List r15APRRec)
    (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) (hP : r15APPVProv L0 n L) :
    r15APPVProv L0 n (r15APPVRound L ins) := by
  intro w hw r hr
  rcases r15APPVRecv_mem L hL (ins w) (hins w) (L w) (hL w hw) r hr with h | ⟨w', hw', h⟩
  · exact hP w hw r h
  · exact hP w' (hins w w' hw') r h

theorem r15APPVIter_inv {n m : Nat} (L0 : Nat → List r15APRRec) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), (∀ w, w < n → r15APCGOk n m (L w)) →
      r15APPVProv L0 n L →
      (∀ w, w < n → r15APCGOk n m (r15APPVIter ins K L w)) ∧ r15APPVProv L0 n (r15APPVIter ins K L)
  | 0, _, hL, hP => ⟨hL, hP⟩
  | K + 1, L, hL, hP =>
    r15APPVIter_inv L0 ins hins K (r15APPVRound L ins) (r15APPVRound_ok L hL ins hins)
      (r15APPVRound_prov L0 L hL ins hins hP)

theorem r15APPV_initOk (x : r15APIVRaw) (hx : x.WF) :
    ∀ w, w < x.n → r15APCGOk x.n x.m (x.Rs.getD w []) := by
  obtain ⟨_, _, _, hRs, _⟩ := hx
  intro w _
  rcases r15APCG_getD_or x.Rs w [] with h | h
  · exact hRs _ h
  · rw [h]
    exact ⟨rfl, fun r hr => by simp at hr⟩

theorem r15APPV_insOk (x : r15APIVRaw) (hx : x.WF) : ∀ v, ∀ w ∈ x.ins.getD v [], w < x.n := by
  obtain ⟨_, _, _, _, hins⟩ := hx
  intro v w hw
  obtain ⟨row, hr, hw'⟩ := r15APBR_getD_mem x.ins v w hw
  exact hins row hr w hw'

/-- **Final held lists**: well-formed, and every held record of every peer occurs
in some initial list of the same input `x`. -/
theorem r15APPVFinal_inv (x : r15APIVRaw) (hx : x.WF) :
    (∀ w, w < x.n → r15APCGOk x.n x.m (r15APPVFinal x w)) ∧
      r15APPVProv (fun u => x.Rs.getD u []) x.n (r15APPVFinal x) :=
  r15APPVIter_inv (fun u => x.Rs.getD u []) (fun v => x.ins.getD v []) (r15APPV_insOk x hx) x.K
    (fun u => x.Rs.getD u []) (r15APPV_initOk x hx) (fun w hw r hr => ⟨w, hw, hr⟩)

/-! ## Actual runs returning exactly those states -/

theorem r15APPVRecvLog_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m v : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec,
    ∃ (lg : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRState v Rv) (r15APRTList (ws.map (fun w => r15APRMsg w v (L w))))]
      r15APRRecvLogF (.fork (r15APRState v (r15APPVRecv L Rv ws)) lg) k N
  | [], _, Rv => by
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_nil Q (r15APRState v Rv)
    exact ⟨.leaf, k, N, h⟩
  | w :: ws, hw, Rv => by
    have hwn : w < n := hw w List.mem_cons_self
    obtain ⟨k1, N1, h1, _⟩ := r15APRRecv_accepted Q HL.base v Rv (Tree.num w) (L w) (hL w hwn).1
    obtain ⟨st, hout⟩ : ∃ st : Tree, r15APRRecvOut v Rv (r15APRMerge Rv (L w)) =
        .fork st (r15APRState v (r15APPVStep Rv (L w))) := by
      unfold r15APPVStep
      cases r15APRMerge Rv (L w) with
      | none => exact ⟨Tree.num 3, rfl⟩
      | some C => exact ⟨Tree.num 1, rfl⟩
    rw [hout] at h1
    have h1' : Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) (r15APRMsg w v (L w))]
        r15APRRecvF (.fork st (r15APRState v (r15APPVStep Rv (L w)))) k1 N1 := h1
    obtain ⟨lg, k2, N2, h2⟩ := r15APPVRecvLog_run Q HL n m v L hL ws
      (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (r15APPVStep Rv (L w))
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_cons Q HL h1' h2
    exact ⟨.fork st lg, k, N, h⟩

theorem r15APPVRound_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) (v : Nat) (hv : v < n) :
    ∃ (lg : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList ((ins v).map Tree.num))] r15APRRoundF
      (.fork (r15APRState v (r15APPVRound L ins v)) lg) k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APRNth_run Q HL v
    (r15APRStates (fun u => r15APRState u (L u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, _⟩ := r15APRDeliver_run Q HL L n v (ins v) (hins v)
  obtain ⟨lg, k3, N3, h3⟩ := r15APPVRecvLog_run Q HL n m v L hL (ins v) (hins v) (L v)
  obtain ⟨k, N, h, _⟩ := r15APRRound_comp Q HL h1 h2 h3
  exact ⟨lg, k, N, h⟩

theorem r15APPVAllRound_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (cnt lo : Nat), lo + cnt ≤ n → ∃ (lgs : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
        (r15APRInboxes ins lo cnt)] r15APRAllRoundF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVRound L ins u)) lo cnt))
        lgs) k N
  | 0, lo, _ => by
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_nil Q
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
    exact ⟨.leaf, k, N, h⟩
  | cnt + 1, lo, hc => by
    obtain ⟨lg, k1, N1, h1⟩ := r15APPVRound_run Q HS.base n m L hL ins hins lo (by omega)
    obtain ⟨lgs, k2, N2, h2⟩ := r15APPVAllRound_run Q HS n m L hL ins hins cnt (lo + 1) (by omega)
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_cons Q HS h1 h2
    exact ⟨.fork lg lgs, k, N, h⟩

theorem r15APPVSched_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m : Nat)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), (∀ w, w < n → r15APCGOk n m (L w)) →
    ∃ (hist : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num K) (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n))
        (r15APRInboxes ins 0 n))] r15APRScheduleF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVIter ins K L u)) 0 n))
        hist) k N
  | 0, L, _ => by
    obtain ⟨k, N, h, _⟩ := r15APRSched_zero Q
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (r15APRInboxes ins 0 n)
    exact ⟨.leaf, k, N, h⟩
  | K + 1, L, hL => by
    obtain ⟨lgs, k1, N1, h1⟩ := r15APPVAllRound_run Q HS n m L hL ins hins n 0 (by omega)
    obtain ⟨hist, k2, N2, h2⟩ := r15APPVSched_run Q HS n m ins hins K (r15APPVRound L ins)
      (r15APPVRound_ok L hL ins hins)
    obtain ⟨k, N, h, _⟩ := r15APRSched_succ Q HS h1 h2
    exact ⟨.fork lgs hist, k, N, h⟩

/-- **The actual pipeline F26 on `x.encode`** returns the selector's output on the
final held lists `r15APPVFinal x`, with the run's own history. -/
theorem r15APPVPipe (x : r15APIVRaw) (hx : x.WF) :
    ∃ (hist : Tree) (k N : Nat), Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF
      (r15APRSelectSpec x.n x.m x.v
        (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n) hist) k N := by
  have hL0 := r15APPV_initOk x hx
  have hins' := r15APPV_insOk x hx
  obtain ⟨_, hR, hI, _, _⟩ := hx
  have V := r15APIVQ_hyp'.base
  have eS : r15APRTList (r15APIVStatesL 0 x.Rs) =
      r15APRTList (r15APRStates (fun u => r15APRState u (x.Rs.getD u [])) 0 x.n) := by
    have h0 := r15APBR_statesL x.Rs 0
    simp only [Nat.sub_zero] at h0
    rw [h0, hR]
  have eI : r15APIVInsTree x.ins =
      r15APRTList (r15APRStates (fun u => r15APRTList ((x.ins.getD u []).map Tree.num)) 0 x.n) := by
    have h0 := r15APBR_mapStates (fun row : List Nat => r15APRTList (row.map Tree.num)) [] x.ins 0
    simp only [Nat.sub_zero] at h0
    show r15APRTList (x.ins.map (fun row => r15APRTList (row.map Tree.num))) = _
    rw [h0, hI]
  obtain ⟨hist, k1, N1, h1⟩ := r15APPVSched_run r15APIVQ V.base x.n x.m
    (fun v => x.ins.getD v []) hins' x.K (fun u => x.Rs.getD u []) hL0
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u
      (r15APPVIter (fun v => x.ins.getD v []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n) hist
  obtain ⟨k, N, h, _⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  refine ⟨hist, k, N, ?_⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-! ## The selection is the selected peer's own held list -/

theorem r15APPVSelect_get {n m v : Nat} {sts : List Tree} {hist : Tree} {Lv : List r15APRRec}
    (hg : r15APRGetT sts v = .stem (.fork (Tree.num v) (r15APRList Lv))) :
    r15APRSelectSpec n m v sts hist = .leaf ∨
      (r15APRSelectSpec n m v sts hist =
          .stem (.fork (Tree.num n) (r15APRStripT (r15APRList Lv))) ∧
        r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Lv) = true) := by
  cases hh : r15APRHistOkT (Tree.num n) hist with
  | false => exact Or.inl (by simp [r15APRSelectSpec, hh])
  | true =>
    cases hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Lv) with
    | false => exact Or.inl (by simp [r15APRSelectSpec, hh, hg, hc])
    | true =>
      exact Or.inr ⟨by simp [r15APRSelectSpec, hh, hg, hc], by first | rfl | exact hc⟩

/-! ## Cover decoding of a held list, record by record -/

theorem r15APPV_strip : ∀ Ls : List r15APRRec,
    r15APRStripT (r15APRList Ls) = r15APList (Ls.map r15APRContent)
  | [] => rfl
  | a :: A => by
    show Tree.fork (r15APRContent a) (r15APRStripT (r15APRList A)) =
      Tree.fork (r15APRContent a) (r15APList (A.map r15APRContent))
    exact congrArg (Tree.fork (r15APRContent a)) (r15APPV_strip A)

theorem r15APPV_rec_eq (r : r15APRRec) (k s d : Nat) (bt : Bool) (hk : r.key = k)
    (hs : r.src = s) (hd : r.dst = d) (hb : r.bit = bt) : r = ⟨k, s, d, bt⟩ := by
  subst hk hs hd hb
  rfl

/-- An actual cover check on a record list: consecutive keys from `k`, endpoints `< n`. -/
theorem r15APPV_coverL (n : Nat) : ∀ (m k : Nat) (Ls : List r15APRRec),
    r15APRCoverT (Tree.num n) (Tree.num k) (Tree.num m) (r15APRList Ls) = true →
    Ls.length = m ∧ ∀ (i : Nat) (hi : i < Ls.length),
      (Ls[i]'hi).key = k + i ∧ (Ls[i]'hi).src < n ∧ (Ls[i]'hi).dst < n
  | 0, _, [], _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | 0, _, _ :: _, h => by simp [r15APRCoverT, Tree.num, r15APRList] at h
  | _ + 1, _, [], h => by simp [r15APRCoverT, Tree.num, r15APRList] at h
  | m + 1, k, a :: A, h => by
    have h2 : (decide (Tree.num a.key = Tree.num k) &&
        (r15APRContentLtT (Tree.num n) (r15APRContent a) &&
          r15APRCoverT (Tree.num n) (.stem (Tree.num k)) (Tree.num m) (r15APRList A))) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h2
    obtain ⟨hk, hc, hr⟩ := h2
    have hk' : a.key = k := Tree.num_injective _ _ (of_decide_eq_true hk)
    obtain ⟨s, d, b, hs, hd, he⟩ := r15APBR_contentLt_dec n (r15APRContent a) hc
    have he' : Tree.fork (Tree.num a.src) (Tree.fork (Tree.num a.dst) (gtBool a.bit)) =
        Tree.fork (Tree.num s) (Tree.fork (Tree.num d) (gtBool b)) := he
    obtain ⟨e1, e2⟩ := Tree.fork.inj he'
    obtain ⟨e3, _⟩ := Tree.fork.inj e2
    have has : a.src = s := Tree.num_injective _ _ e1
    have had : a.dst = d := Tree.num_injective _ _ e3
    obtain ⟨hl, hi⟩ := r15APPV_coverL n m (k + 1) A hr
    refine ⟨by simp [hl], ?_⟩
    intro i hi'
    cases i with
    | zero =>
      show a.key = k + 0 ∧ a.src < n ∧ a.dst < n
      exact ⟨by omega, by omega, by omega⟩
    | succ i =>
      have hiA : i < A.length := by simp at hi'; omega
      obtain ⟨f1, f2, f3⟩ := hi i hiA
      show (A[i]'hiA).key = k + (i + 1) ∧ (A[i]'hiA).src < n ∧ (A[i]'hiA).dst < n
      exact ⟨by omega, f2, f3⟩

/-- **Cover decoding, record by record**: the selected tree is a solver instance
`(G, b)` whose every edge record `⟨e, src e, dst e, b e⟩` is an element of `Ls`. -/
theorem r15APPV_cover_records (n m : Nat) (Ls : List r15APRRec)
    (h : r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Ls) = true) :
    ∃ (G : r15AffineGraph n m) (b : r15AffineOffset m),
      Tree.fork (Tree.num n) (r15APRStripT (r15APRList Ls)) = r15APInstance G b ∧
      ∀ e : Fin m, (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) ∈ Ls := by
  obtain ⟨hl, hk⟩ := r15APPV_coverL n m 0 Ls h
  subst hl
  refine ⟨⟨fun e => ⟨(Ls[e.val]).src, (hk e.val e.isLt).2.1⟩,
    fun e => ⟨(Ls[e.val]).dst, (hk e.val e.isLt).2.2⟩⟩, fun e => (Ls[e.val]).bit, ?_, ?_⟩
  · have hl2 : Ls.map r15APRContent = List.ofFn (fun e : Fin Ls.length =>
        r15APEdgeCode (Ls[e.val]).src (Ls[e.val]).dst (Ls[e.val]).bit) :=
      calc Ls.map r15APRContent
          = (List.ofFn (fun i : Fin Ls.length => Ls[i.val])).map r15APRContent := by
            rw [List.ofFn_getElem]
        _ = _ := List.map_ofFn
    calc Tree.fork (Tree.num n) (r15APRStripT (r15APRList Ls))
        = Tree.fork (Tree.num n) (r15APList (Ls.map r15APRContent)) := by rw [r15APPV_strip]
      _ = Tree.fork (Tree.num n) (r15APList (List.ofFn (fun e : Fin Ls.length =>
            r15APEdgeCode (Ls[e.val]).src (Ls[e.val]).dst (Ls[e.val]).bit))) := by rw [hl2]
      _ = _ := rfl
  · intro e
    have hrec := r15APPV_rec_eq (Ls[e.val]) e.val (Ls[e.val]).src (Ls[e.val]).dst (Ls[e.val]).bit
      ((hk e.val e.isLt).1.trans (Nat.zero_add _)) rfl rfl rfl
    have hm : Ls[e.val] ∈ Ls := List.getElem_mem e.isLt
    rw [hrec] at hm
    exact hm

/-! ## The guard run on every well-formed input, with provenance -/

/-- **Same run, provenance**: on every well-formed `x`, the guard's actual run on
`x.encode` returns `leaf` or `stem (r15APInstance G b)` with `G : r15AffineGraph
x.n x.m` whose every edge record occurs in some initial list of `x`. -/
theorem r15APPVGuard_run (x : r15APIVRaw) (hx : x.WF) :
    ∃ (r : Tree) (M : Nat), Tree.EvalC r15APIVGuardPipe x.encode r (M + 18) ∧
      (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
        r = .stem (r15APInstance G b) ∧ r15APPVEdgesFrom x G b) := by
  obtain ⟨hist, k, N, hp⟩ := r15APPVPipe x hx
  obtain ⟨M, hG, _⟩ := r15APIVGuard_pass _ (r15APIVInputT_complete x hx) hp
  refine ⟨_, M, hG, ?_⟩
  have hOP := r15APPVFinal_inv x hx
  obtain ⟨hv, _, _, _, _⟩ := hx
  have hg : r15APRGetT (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n) x.v =
      .stem (.fork (Tree.num x.v) (r15APRList (r15APPVFinal x x.v))) := by
    have h0 := r15APRGetT_states (fun u => r15APRState u (r15APPVFinal x u)) x.n 0 x.v hv
    rw [Nat.zero_add] at h0
    exact h0
  rcases r15APPVSelect_get (n := x.n) (m := x.m) (hist := hist) hg with hl | ⟨hs, hc⟩
  · exact Or.inl hl
  · obtain ⟨G, b, hinst, hmem⟩ := r15APPV_cover_records x.n x.m (r15APPVFinal x x.v) hc
    exact Or.inr ⟨G, b, hs.trans (congrArg Tree.stem hinst),
      fun e => hOP.2 x.v hv _ (hmem e)⟩

/-! ## Every tree: the same unique guard and wrapper results, with provenance -/

/-- **The guard on every tree, with provenance**: the unique result and count of
`r15APQCGuard_every` (bound kept); on accepted `I = x.encode` the result is `leaf`
or `stem (r15APInstance G b)` whose every edge record occurs in an initial list. -/
theorem r15APPVGuard_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardPipe I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGGuardC (Tree.size I) + 18 ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
          r = .stem (r15APInstance G b) ∧ r15APPVEdgesFrom x G b)) := by
  obtain ⟨r, c, hG, hb, hu, hrej, _⟩ := r15APQCGuard_every I
  refine ⟨r, c, hG, hb, hu, hrej, fun hI => ?_⟩
  obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
  subst hIx
  obtain ⟨r0, M, hG0, hcls⟩ := r15APPVGuard_run x hx
  have e : r0 = r := (hu hG0).1
  subst e
  exact ⟨x, hx, rfl, hcls⟩

/-- **The guarded wrapper on every tree, with provenance**: the unique result and
count of `r15APQCWrap_every` (bound kept); on accepted `I = x.encode` the result
is `leaf` or the original solver's witness with the original verifier's `tt` on
`r15APInstance G b`, whose every edge record occurs in an initial list. -/
theorem r15APPVWrap_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardSolveCheck I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGWrapC (Tree.size I) ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧
        (r = .leaf ∨ ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
          r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b)))
            Tree.tt ∧ r15APPVEdgesFrom x G b)) := by
  obtain ⟨r, c, hW, hb, hu, hrej, _⟩ := r15APQCWrap_every I
  refine ⟨r, c, hW, hb, hu, hrej, fun hI => ?_⟩
  obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
  subst hIx
  obtain ⟨r0, M, hG0, hcls⟩ := r15APPVGuard_run x hx
  refine ⟨x, hx, rfl, ?_⟩
  rcases hcls with hl | ⟨G, b, hrG, hP⟩
  · subst hl
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode .leaf ((M + 18) + 1 + 2) :=
      r15NetCompose_cost (u := M + 18) (v := 1) hG0 r15APRWc_leaf
    exact Or.inl (hu hT).1.symm
  · subst hrG
    obtain ⟨Ns, hs⟩ := r15APSolver_code G b
    obtain ⟨Nv, hv, _⟩ := r15APVerifier_solver G b
    have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
    have hW' := r15APRWc_stem hsc
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
      r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG0 hW'
    exact Or.inr ⟨G, b, (hu hT).1.symm, hP⟩

/-! ## Riders: the linear rejected branch, and a wrapper control -/

/-- Rejected trees: the guard's unique count is linear in the input size. -/
theorem r15APPVGuard_rejected_linear (I : Tree) (h : r15APIVInputT I = false) :
    ∃ c, Tree.EvalC r15APIVGuardPipe I .leaf c ∧ c ≤ 20000 * Tree.size I + 21018 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe I r' c' → r' = .leaf ∧ c' = c := by
  obtain ⟨N32, M, ⟨k, h32⟩, hM, hG, hu⟩ := r15APCGGuard_rejected I h
  have hb := r15APQC_N32 I h32
  have eR : r15APQCRecB (Tree.size I) = 20000 * Tree.size I + 20000 := rfl
  exact ⟨M + 18, hG, by omega, hu⟩

/-- Rejected trees: the wrapper's unique count is linear in the input size. -/
theorem r15APPVWrap_rejected_linear (I : Tree) (h : r15APIVInputT I = false) :
    ∃ c, Tree.EvalC r15APIVGuardSolveCheck I .leaf c ∧ c ≤ 20000 * Tree.size I + 21021 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' →
        r' = .leaf ∧ c' = c := by
  obtain ⟨N32, c, ⟨k, h32⟩, hc, hT, hu⟩ := r15APCGGuardSolveCheck_rejected I h
  have hb := r15APQC_N32 I h32
  have eR : r15APQCRecB (Tree.size I) = 20000 * Tree.size I + 20000 := rfl
  exact ⟨c, hT, by omega, hu⟩

/-- The odd self-loop input of RecognizerCost as host data. -/
def r15APPVLoopRaw : r15APIVRaw := ⟨1, 1, 0, 0, [[r15APQCLoopRec]], [[]]⟩

theorem r15APPV_loopWF : r15APPVLoopRaw.WF := by
  unfold r15APIVRaw.WF
  decide

/-- **Wrapper control** on the odd self-loop input (outside the canonical
benchmark family): the actual guarded wrapper returns the instance, the ORIGINAL
solver's witness and the ORIGINAL verifier's `tt`, at a count within the
every-tree bound, and the instance's single edge record is exactly the initial
record. -/
theorem r15APPV_ctl_loop_wrap :
    ∃ (G : r15AffineGraph 1 1) (b : r15AffineOffset 1) (c : Nat),
      Tree.EvalC r15APIVGuardSolveCheck r15APQCLoopInput
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt) c ∧
      c ≤ r15APQCRecB (Tree.size r15APQCLoopInput) + r15APCGWrapC (Tree.size r15APQCLoopInput) ∧
      ∀ e : Fin 1, (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) = r15APQCLoopRec := by
  obtain ⟨c0, hG0, _⟩ := r15APQC_ctl_loop_guard
  obtain ⟨r, M, hG, hcls⟩ := r15APPVGuard_run r15APPVLoopRaw r15APPV_loopWF
  have hr := (hG.det hG0).1
  rcases hcls with hl | ⟨G, b, hrG, hP⟩
  · exact absurd (hl.symm.trans hr) (by intro h; cases h)
  · subst hrG
    obtain ⟨Ns, hs⟩ := r15APSolver_code G b
    obtain ⟨Nv, hv, _⟩ := r15APVerifier_solver G b
    have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
    have hW' := r15APRWc_stem hsc
    have hT : Tree.EvalC r15APIVGuardSolveCheck r15APPVLoopRaw.encode
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
      r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG hW'
    obtain ⟨_, _, _, hbW, huW, _, _⟩ := r15APQCWrap_every r15APQCLoopInput
    have hcT := (huW hT).2
    refine ⟨G, b, _, hT, Nat.le_trans (Nat.le_of_eq hcT) hbW, fun e => ?_⟩
    obtain ⟨u, hu, hm⟩ := hP e
    have hu1 : u < 1 := hu
    have hu0 : u = 0 := by omega
    subst hu0
    have hm' : (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) ∈ [r15APQCLoopRec] := hm
    exact List.mem_singleton.1 hm'

end Gat
end TreeCalculus
