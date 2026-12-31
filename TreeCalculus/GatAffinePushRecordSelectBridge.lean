/-
UNCOMPILED N2 push-wave draft (InputGuard review IG1 / §8: the selected-instance
bridge). No local Lean/lake was run; no remote check. Imports ONLY the reviewed,
targeted-compiled `GatAffinePushRecordInputGuard` (and through it FailRefuse,
SolveExact, the network files and the core five); changes no prior byte and
no FO body. One new layer.

# Every accepted raw input: an actual pipeline run, a decoded instance, and the
# original solver and verifier on it

All runs are runs of the SAME programs as before: the frozen F4–F26 inside the
guard's program `r15APIVQ`, the guard tree `r15APIVGuardPipe` and the guarded
wrapper `r15APIVGuardSolveCheck` (InputGuard), the original solver
`r15APSolver` and the original verifier `r15APVerifier`.

1. Generic scheduler runs on ANY list of peer states (no held-list or
   canonical premise; any round count `K`): `r15APBRRecvLog_any` (every message
   tree, by the receiver's every-tree lemma `r15APRRecv_cases`: statuses
   0/1/2/3 all keep the shape `State v R'`), `r15APBRRound_any` (actual lookup
   and delivery of every sender's output: every sender index `< n` hits, no
   skip), `r15APBRAllRound_any`, `r15APBRSched_any` (an actual F17 run for every
   `K`, returning `fork (TList (n states)) hist`).
2. `r15APBRPipe_accepted`: for EVERY well-formed raw input `x` (InputGuard's
   `r15APIVRaw.WF`), an actual F26 run on `x.encode` exists, and its result is
   `leaf` or `stem (fork ⌜n⌝ (r15APRStripT R))` with
   `r15APRCoverT ⌜n⌝ leaf ⌜m⌝ R = true` (the executed selector's own
   specification; nothing about the result is assumed).
3. `r15APBR_cover_instance`: an actual `CoverT ⌜n⌝ leaf ⌜m⌝ R = true` decodes to
   a graph and offsets with the ORIGINAL dimensions, `fork ⌜n⌝ (StripT R) =
   r15APInstance G b` for some `G : r15AffineGraph n m`, `b`.
4. `r15APBRGuard_accepted`: on every input accepted by `r15APIVInputT`, the
   guard returns `leaf` or `stem (r15APInstance G b)` (decoded), at a unique
   count; `r15APBRGuardSolveCheck_accepted`: the guarded wrapper returns `leaf`,
   or `fork (fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) tt`
   (the original solver's witness and the original verifier's acceptance) on
   that SAME decoded instance, at a unique count. No `hconn` is assumed; the
   classification is of whatever is actually returned.

Scope. Existence of runs and unique counts only, no cost bound (EvalC counts are
tree-calculus reduction-rule steps; the FO weight relates by `+ 18` at a closed
entry). `leaf` does not report a reason (guard rejection, history refusal and
selection refusal all return `leaf`). `K` is any numeral; inputs are
host-supplied and unauthenticated; F14's skip branch is unchanged (it is simply
never taken on accepted inputs, by `r15APBRRound_any`). The scheduler lemma
uses `Classical.axiomOfChoice` to pick each round's per-peer results.
-/
import TreeCalculus.GatAffinePushRecordInputGuard

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Snapshot lists, indexed by function -/

theorem r15APBRStates_congr (S S' : Nat → Tree) : ∀ (c lo : Nat),
    (∀ w, lo ≤ w → w < lo + c → S w = S' w) → r15APRStates S lo c = r15APRStates S' lo c
  | 0, _, _ => rfl
  | c + 1, lo, h => by
    have e1 := h lo (Nat.le_refl _) (by omega)
    have e2 := r15APBRStates_congr S S' c (lo + 1) (fun w h1 h2 => h w (by omega) (by omega))
    show S lo :: r15APRStates S (lo + 1) c = S' lo :: r15APRStates S' (lo + 1) c
    rw [e1, e2]

theorem r15APBR_statesL : ∀ (Rs : List (List r15APRRec)) (i : Nat),
    r15APIVStatesL i Rs =
      r15APRStates (fun u => r15APRState u (Rs.getD (u - i) [])) i Rs.length
  | [], _ => rfl
  | R :: Rs, i => by
    have ih := r15APBR_statesL Rs (i + 1)
    have hc : r15APRStates (fun u => r15APRState u (Rs.getD (u - (i + 1)) [])) (i + 1) Rs.length =
        r15APRStates (fun u => r15APRState u ((R :: Rs).getD (u - i) [])) (i + 1) Rs.length :=
      r15APBRStates_congr _ _ Rs.length (i + 1) (fun w h1 _ => by
        show r15APRState w (Rs.getD (w - (i + 1)) []) = r15APRState w ((R :: Rs).getD (w - i) [])
        have e : w - i = (w - (i + 1)) + 1 := by omega
        rw [e, List.getD_cons_succ])
    show r15APRState i R :: r15APIVStatesL (i + 1) Rs =
      r15APRState i ((R :: Rs).getD (i - i) []) ::
        r15APRStates (fun u => r15APRState u ((R :: Rs).getD (u - i) [])) (i + 1) Rs.length
    rw [ih, hc, Nat.sub_self, List.getD_cons_zero]

theorem r15APBR_mapStates {α : Type} (g : α → Tree) (d : α) : ∀ (l : List α) (i : Nat),
    l.map g = r15APRStates (fun u => g (l.getD (u - i) d)) i l.length
  | [], _ => rfl
  | a :: l, i => by
    have ih := r15APBR_mapStates g d l (i + 1)
    have hc : r15APRStates (fun u => g (l.getD (u - (i + 1)) d)) (i + 1) l.length =
        r15APRStates (fun u => g ((a :: l).getD (u - i) d)) (i + 1) l.length :=
      r15APBRStates_congr _ _ l.length (i + 1) (fun w h1 _ => by
        show g (l.getD (w - (i + 1)) d) = g ((a :: l).getD (w - i) d)
        have e : w - i = (w - (i + 1)) + 1 := by omega
        rw [e, List.getD_cons_succ])
    show g a :: l.map g =
      g ((a :: l).getD (i - i) d) :: r15APRStates (fun u => g ((a :: l).getD (u - i) d)) (i + 1) l.length
    rw [ih, hc, Nat.sub_self, List.getD_cons_zero]

theorem r15APBR_getD_mem : ∀ (l : List (List Nat)) (v w : Nat), w ∈ l.getD v [] →
    ∃ row ∈ l, w ∈ row
  | [], _, _, h => by simp at h
  | r :: _, 0, _, h => ⟨r, List.mem_cons_self, by rw [List.getD_cons_zero] at h; exact h⟩
  | _ :: l, v + 1, w, h => by
    rw [List.getD_cons_succ] at h
    obtain ⟨row, hr, hw⟩ := r15APBR_getD_mem l v w h
    exact ⟨row, List.mem_cons_of_mem _ hr, hw⟩

/-! ## Generic scheduler runs on any peer states -/

/-- The history fold on ANY list of message trees keeps the state shape. -/
theorem r15APBRRecvLog_any (Q : List Tree.FO) (HL : r15APRLHyp Q) (v : Nat) :
    ∀ (msgs : List Tree) (Rv : List r15APRRec), ∃ (R' : List r15APRRec) (lg : Tree) (k N : Nat),
      Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) (r15APRTList msgs)] r15APRRecvLogF
        (.fork (r15APRState v R') lg) k N
  | [], Rv => by
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_nil Q (r15APRState v Rv)
    exact ⟨Rv, .leaf, k, N, h⟩
  | msg :: rest, Rv => by
    obtain ⟨k1, N1, out, h1, _, hc⟩ := r15APRRecv_cases Q HL.base v Rv msg
    obtain ⟨status, Rv'', hout⟩ : ∃ (status : Tree) (Rv'' : List r15APRRec),
        out = .fork status (r15APRState v Rv'') := by
      rcases hc with ⟨ho, _⟩ | ⟨_, _, _, _, ho⟩ | ⟨_, L, _, _, ho⟩
      · exact ⟨_, _, ho⟩
      · exact ⟨_, _, ho⟩
      · cases hm : r15APRMerge Rv L with
        | none => exact ⟨Tree.num 3, Rv, ho.trans (congrArg (r15APRRecvOut v Rv) hm)⟩
        | some R'' => exact ⟨Tree.num 1, R'', ho.trans (congrArg (r15APRRecvOut v Rv) hm)⟩
    rw [hout] at h1
    obtain ⟨R', lg, k2, N2, h2⟩ := r15APBRRecvLog_any Q HL v rest Rv''
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_cons Q HL h1 h2
    exact ⟨R', _, k, N, h⟩

/-- **One round for peer `v` on any states**: every sender index `< n` is looked
up, its actual sender output delivered, and all received. -/
theorem r15APBRRound_any (Q : List Tree.FO) (HL : r15APRLHyp Q) (L : Nat → List r15APRRec)
    (n v : Nat) (hv : v < n) (ws : List Nat) (hw : ∀ w ∈ ws, w < n) :
    ∃ (R' : List r15APRRec) (lg : Tree) (k N : Nat), Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList (ws.map Tree.num))] r15APRRoundF (.fork (r15APRState v R') lg) k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APRNth_run Q HL v (r15APRStates (fun u => r15APRState u (L u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, _⟩ := r15APRDeliver_run Q HL L n v ws hw
  obtain ⟨R', lg, k3, N3, h3⟩ :=
    r15APBRRecvLog_any Q HL v (ws.map (fun w => r15APRMsg w v (L w))) (L v)
  obtain ⟨k, N, h, _⟩ := r15APRRound_comp Q HL h1 h2 h3
  exact ⟨R', lg, k, N, h⟩

theorem r15APBRRound_choice (Q : List Tree.FO) (HL : r15APRLHyp Q) (L : Nat → List r15APRRec)
    (n : Nat) (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ v, ∃ (R' : List r15APRRec) (lg : Tree), v < n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList ((ins v).map Tree.num))] r15APRRoundF (.fork (r15APRState v R') lg) k N := by
  intro v
  by_cases hv : v < n
  · obtain ⟨R', lg, k, N, h⟩ := r15APBRRound_any Q HL L n v hv (ins v) (hins v)
    exact ⟨R', lg, fun _ => ⟨k, N, h⟩⟩
  · exact ⟨[], .leaf, fun h => absurd h hv⟩

theorem r15APBRAllRound_any (Q : List Tree.FO) (HS : r15APRSHyp Q) (states : Tree)
    (ins : Nat → List Nat) (R' : Nat → List r15APRRec) (lg : Nat → Tree) (n : Nat)
    (hr : ∀ v, v < n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork states (Tree.num v)) (r15APRTList ((ins v).map Tree.num))] r15APRRoundF
      (.fork (r15APRState v (R' v)) (lg v)) k N) :
    ∀ (cnt lo : Nat), lo + cnt ≤ n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork states (Tree.num lo)) (r15APRInboxes ins lo cnt)] r15APRAllRoundF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (R' u)) lo cnt))
        (r15APRTList (r15APRStates lg lo cnt))) k N
  | 0, lo, _ => by
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_nil Q (.fork states (Tree.num lo))
    exact ⟨k, N, h⟩
  | cnt + 1, lo, hc => by
    obtain ⟨k1, N1, h1⟩ := hr lo (by omega)
    obtain ⟨k2, N2, h2⟩ := r15APBRAllRound_any Q HS states ins R' lg n hr cnt (lo + 1) (by omega)
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_cons Q HS h1 h2
    exact ⟨k, N, h⟩

/-- **The compiled schedule runs on any `n` peer states for any `K`**, returning
`n` peer states and a history. -/
theorem r15APBRSched_any (Q : List Tree.FO) (HS : r15APRSHyp Q) (n : Nat)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), ∃ (L' : Nat → List r15APRRec) (hist : Tree) (k N : Nat),
      Tree.gcRunC (garProg ++ Q)
        [.fork (Tree.num K) (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n))
          (r15APRInboxes ins 0 n))] r15APRScheduleF
        (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L' u)) 0 n)) hist) k N
  | 0, L => by
    obtain ⟨k, N, h, _⟩ := r15APRSched_zero Q
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (r15APRInboxes ins 0 n)
    exact ⟨L, .leaf, k, N, h⟩
  | K + 1, L => by
    have hc := r15APBRRound_choice Q HS.base L n ins hins
    obtain ⟨R', hR'⟩ := Classical.axiomOfChoice hc
    obtain ⟨lg, hr⟩ := Classical.axiomOfChoice hR'
    obtain ⟨k1, N1, h1⟩ := r15APBRAllRound_any Q HS
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) ins R' lg n hr n 0 (by omega)
    obtain ⟨L'', hist, k2, N2, h2⟩ := r15APBRSched_any Q HS n ins hins K R'
    obtain ⟨k, N, h, _⟩ := r15APRSched_succ Q HS h1 h2
    exact ⟨L'', _, k, N, h⟩

/-! ## The selector's actual output, classified -/

theorem r15APBRSelectSpec_class (n m v : Nat) (sts : List Tree) (hist : Tree) :
    r15APRSelectSpec n m v sts hist = .leaf ∨
      ∃ R, r15APRSelectSpec n m v sts hist = .stem (.fork (Tree.num n) (r15APRStripT R)) ∧
        r15APRCoverT (Tree.num n) .leaf (Tree.num m) R = true := by
  cases hh : r15APRHistOkT (Tree.num n) hist with
  | false =>
    left
    simp [r15APRSelectSpec, hh]
  | true =>
    cases hg : r15APRGetT sts v with
    | leaf =>
      left
      simp [r15APRSelectSpec, hh, hg]
    | fork _ _ =>
      left
      simp [r15APRSelectSpec, hh, hg]
    | stem st =>
      cases st with
      | leaf =>
        left
        simp [r15APRSelectSpec, hh, hg]
      | stem _ =>
        left
        simp [r15APRSelectSpec, hh, hg]
      | fork vT' R =>
        by_cases hd : vT' = Tree.num v
        · cases hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m) R with
          | false =>
            left
            simp [r15APRSelectSpec, hh, hg, hd, hc]
          | true =>
            right
            exact ⟨R, by simp [r15APRSelectSpec, hh, hg, hd, hc], hc⟩
        · left
          simp [r15APRSelectSpec, hh, hg, hd]

/-- **Every well-formed raw input**: an actual F26 run (in the guard's program),
whose result is `leaf` or a cover-checked `stem (fork ⌜n⌝ (strip R))`. -/
theorem r15APBRPipe_accepted (x : r15APIVRaw) (hx : x.WF) :
    ∃ (r : Tree) (k N : Nat), Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF r k N ∧
      (r = .leaf ∨ ∃ R, r = .stem (.fork (Tree.num x.n) (r15APRStripT R)) ∧
        r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) R = true) := by
  obtain ⟨_, hR, hI, _, hins⟩ := hx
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
  have hins' : ∀ v, ∀ w ∈ x.ins.getD v [], w < x.n := fun v w hw =>
    let ⟨row, hr, hw'⟩ := r15APBR_getD_mem x.ins v w hw
    hins row hr w hw'
  obtain ⟨L', hist, k1, N1, h1⟩ := r15APBRSched_any r15APIVQ V.base x.n
    (fun v => x.ins.getD v []) hins' x.K (fun u => x.Rs.getD u [])
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist
  obtain ⟨k, N, h, _⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  refine ⟨r15APRSelectSpec x.n x.m x.v (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist,
    k, N, ?_, r15APBRSelectSpec_class x.n x.m x.v
      (r15APRStates (fun u => r15APRState u (L' u)) 0 x.n) hist⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-! ## Decoding an actual cover-checked selection into a solver instance -/

theorem r15APBR_cmp_dec : ∀ (n : Nat) (x : Tree), r15APRCmpT x (Tree.num n) = .leaf →
    ∃ j, x = Tree.num j ∧ j < n
  | 0, x, h => by
    cases x with
    | leaf => simp [r15APRCmpT, Tree.num] at h
    | stem _ => simp [r15APRCmpT, Tree.num] at h
    | fork _ _ => simp [r15APRCmpT] at h
  | n + 1, x, h => by
    cases x with
    | leaf => exact ⟨0, rfl, by omega⟩
    | stem a =>
      have h' : r15APRCmpT a (Tree.num n) = .leaf := h
      obtain ⟨j, rfl, hj⟩ := r15APBR_cmp_dec n a h'
      exact ⟨j + 1, rfl, by omega⟩
    | fork _ _ => simp [r15APRCmpT] at h

theorem r15APBR_boolOk_dec (t : Tree) (h : r15APRBoolOkT t = true) : ∃ b, t = gtBool b := by
  cases t with
  | leaf => exact ⟨false, rfl⟩
  | stem w =>
    cases w with
    | leaf => exact ⟨true, rfl⟩
    | stem _ => simp [r15APRBoolOkT] at h
    | fork _ _ => simp [r15APRBoolOkT] at h
  | fork _ _ => simp [r15APRBoolOkT] at h

theorem r15APBR_contentLt_dec (n : Nat) (c : Tree)
    (h : r15APRContentLtT (Tree.num n) c = true) :
    ∃ (s d : Nat) (b : Bool), s < n ∧ d < n ∧
      c = .fork (Tree.num s) (.fork (Tree.num d) (gtBool b)) := by
  cases c with
  | leaf => simp [r15APRContentLtT] at h
  | stem _ => simp [r15APRContentLtT] at h
  | fork sT sub =>
    cases sub with
    | leaf => simp [r15APRContentLtT] at h
    | stem _ => simp [r15APRContentLtT] at h
    | fork dT bit =>
      cases hs : r15APRCmpT sT (Tree.num n) with
      | stem _ => simp [r15APRContentLtT, hs] at h
      | fork _ _ => simp [r15APRContentLtT, hs] at h
      | leaf =>
        cases hd : r15APRCmpT dT (Tree.num n) with
        | stem _ => simp [r15APRContentLtT, hs, hd] at h
        | fork _ _ => simp [r15APRContentLtT, hs, hd] at h
        | leaf =>
          have hb : r15APRBoolOkT bit = true := by simpa [r15APRContentLtT, hs, hd] using h
          obtain ⟨s, rfl, hs'⟩ := r15APBR_cmp_dec n sT hs
          obtain ⟨d, rfl, hd'⟩ := r15APBR_cmp_dec n dT hd
          obtain ⟨b, rfl⟩ := r15APBR_boolOk_dec bit hb
          exact ⟨s, d, b, hs', hd', rfl⟩

/-- An actual cover check decodes the stripped records into edge codes. -/
theorem r15APBR_cover_dec (n : Nat) : ∀ (m k : Nat) (R : Tree),
    r15APRCoverT (Tree.num n) (Tree.num k) (Tree.num m) R = true →
    ∃ cs : List (Nat × Nat × Bool), cs.length = m ∧ (∀ c ∈ cs, c.1 < n ∧ c.2.1 < n) ∧
      r15APRStripT R = r15APList (cs.map (fun c => r15APEdgeCode c.1 c.2.1 c.2.2))
  | 0, k, R, h => by
    cases R with
    | leaf => exact ⟨[], rfl, by simp, rfl⟩
    | stem _ => simp [r15APRCoverT, Tree.num] at h
    | fork _ _ => simp [r15APRCoverT, Tree.num] at h
  | m + 1, k, R, h => by
    cases R with
    | leaf => simp [r15APRCoverT, Tree.num] at h
    | stem _ => simp [r15APRCoverT, Tree.num] at h
    | fork r rest =>
      cases r with
      | leaf => simp [r15APRCoverT, Tree.num] at h
      | stem _ => simp [r15APRCoverT, Tree.num] at h
      | fork kr c =>
        have h2 : (decide (kr = Tree.num k) && (r15APRContentLtT (Tree.num n) c &&
            r15APRCoverT (Tree.num n) (.stem (Tree.num k)) (Tree.num m) rest)) = true := h
        rw [Bool.and_eq_true, Bool.and_eq_true] at h2
        obtain ⟨_, hc, hr⟩ := h2
        obtain ⟨s, d, b, hs, hd, rfl⟩ := r15APBR_contentLt_dec n c hc
        obtain ⟨cs, hl, hcs, he⟩ := r15APBR_cover_dec n m (k + 1) rest hr
        refine ⟨(s, d, b) :: cs, by simp [hl], ?_, ?_⟩
        · intro c' hc'
          rcases List.mem_cons.1 hc' with e | e
          · subst e
            exact ⟨hs, hd⟩
          · exact hcs c' e
        · have e2 : r15APRStripT (.fork (.fork kr (.fork (Tree.num s) (.fork (Tree.num d) (gtBool b))))
              rest) = .fork (.fork (Tree.num s) (.fork (Tree.num d) (gtBool b))) (r15APRStripT rest) :=
            rfl
          exact e2.trans (congrArg (Tree.fork _) he)

/-- **The selected-instance bridge**: an actual `CoverT ⌜n⌝ leaf ⌜m⌝ R = true`
gives a solver instance with the original dimensions. -/
theorem r15APBR_cover_instance (n m : Nat) (R : Tree)
    (h : r15APRCoverT (Tree.num n) .leaf (Tree.num m) R = true) :
    ∃ (G : r15AffineGraph n m) (b : r15AffineOffset m),
      Tree.fork (Tree.num n) (r15APRStripT R) = r15APInstance G b := by
  obtain ⟨cs, hl, hcs, he⟩ := r15APBR_cover_dec n m 0 R h
  subst hl
  refine ⟨⟨fun e => ⟨cs[e.val].1, (hcs _ (List.getElem_mem e.isLt)).1⟩,
    fun e => ⟨cs[e.val].2.1, (hcs _ (List.getElem_mem e.isLt)).2⟩⟩, fun e => cs[e.val].2.2, ?_⟩
  have hl2 : cs.map (fun c => r15APEdgeCode c.1 c.2.1 c.2.2) =
      List.ofFn (fun e : Fin cs.length =>
        r15APEdgeCode (cs[e.val]).1 (cs[e.val]).2.1 (cs[e.val]).2.2) :=
    calc cs.map (fun c => r15APEdgeCode c.1 c.2.1 c.2.2)
        = (List.ofFn (fun i : Fin cs.length => cs[i.val])).map
            (fun c => r15APEdgeCode c.1 c.2.1 c.2.2) := by rw [List.ofFn_getElem]
      _ = _ := List.map_ofFn
  calc Tree.fork (Tree.num n) (r15APRStripT R)
      = Tree.fork (Tree.num n) (r15APList (cs.map (fun c => r15APEdgeCode c.1 c.2.1 c.2.2))) := by
        rw [he]
    _ = Tree.fork (Tree.num n) (r15APList (List.ofFn (fun e : Fin cs.length =>
          r15APEdgeCode (cs[e.val]).1 (cs[e.val]).2.1 (cs[e.val]).2.2))) := by rw [hl2]
    _ = _ := rfl

/-! ## Lifting the guard and the guarded wrapper to every accepted input -/

/-- **The guard on every accepted input** returns `leaf` or a decoded solver
instance, at a unique count. -/
theorem r15APBRGuard_accepted (I : Tree) (h : r15APIVInputT I = true) :
    ∃ (r : Tree) (M : Nat), Tree.EvalC r15APIVGuardPipe I r (M + 18) ∧
      (∀ {r' : Tree} {c : Nat}, Tree.EvalC r15APIVGuardPipe I r' c → r' = r ∧ c = M + 18) ∧
      (r = .leaf ∨ ∃ (n m : Nat) (G : r15AffineGraph n m) (b : r15AffineOffset m),
        r = .stem (r15APInstance G b)) := by
  obtain ⟨x, hx, rfl⟩ := r15APIVInputT_sound I h
  obtain ⟨r, k, N, hp, hcls⟩ := r15APBRPipe_accepted x hx
  obtain ⟨M, hG, hu⟩ := r15APIVGuard_pass _ h hp
  refine ⟨r, M, hG, hu, ?_⟩
  rcases hcls with hl | ⟨R, hr, hc⟩
  · exact Or.inl hl
  · obtain ⟨G, b, e⟩ := r15APBR_cover_instance x.n x.m R hc
    exact Or.inr ⟨x.n, x.m, G, b, by rw [hr, e]⟩

/-- **The guarded solve/check wrapper on every accepted input**: refusal, or the
original solver's witness and the original verifier's acceptance on the SAME
decoded instance; every run unique. -/
theorem r15APBRGuardSolveCheck_accepted (I : Tree) (h : r15APIVInputT I = true) :
    (∃ c, Tree.EvalC r15APIVGuardSolveCheck I .leaf c ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = .leaf ∧ c' = c) ∨
    (∃ (n m : Nat) (G : r15AffineGraph n m) (b : r15AffineOffset m) (c : Nat),
      Tree.EvalC r15APIVGuardSolveCheck I
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt) c ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' →
        r' = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
          c' = c) := by
  obtain ⟨r, M, hG, _, hcls⟩ := r15APBRGuard_accepted I h
  rcases hcls with hl | ⟨n, m, G, b, hr⟩
  · subst hl
    have hT : Tree.EvalC r15APIVGuardSolveCheck I .leaf ((M + 18) + 1 + 2) :=
      r15NetCompose_cost (u := M + 18) (v := 1) hG r15APRWc_leaf
    exact Or.inl ⟨_, hT, fun h' => h'.det hT⟩
  · subst hr
    obtain ⟨Ns, hs⟩ := r15APSolver_code G b
    obtain ⟨Nv, hv, _⟩ := r15APVerifier_solver G b
    have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
    have hW := r15APRWc_stem hsc
    have hT : Tree.EvalC r15APIVGuardSolveCheck I
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
      r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG hW
    exact Or.inr ⟨n, m, G, b, _, hT, fun h' => h'.det hT⟩

end Gat
end TreeCalculus
