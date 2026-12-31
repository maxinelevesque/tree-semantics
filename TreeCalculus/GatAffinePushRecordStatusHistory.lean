/-
UNCOMPILED N2 push-wave draft (Provenance review PV1; SB3/SB6: exact status
history and refusal classification on the same run). No local Lean/lake was
run; no remote check. Imports ONLY the reviewed, targeted-compiled
`GatAffinePushRecordProvenance` (and its reviewed closure); changes no prior
byte and no FO body. One new layer.

# The exact returned status history, and why an accepted input is refused

Same frozen program `garProg ++ r15APIVQ`, trees `r15APIVGuardPipe` and
`r15APIVGuardSolveCheck`, and the same input tree `I = x.encode`.

* Host history matching the EXECUTED statuses: one receive has status
  `r15APHSStat Rv L` = `1` if `r15APRMerge Rv L` succeeds and `3` on a conflict
  (the frozen `r15APRRecvOut`); `r15APHSRecvLog` lists them for one inbox in
  order, with the receiver's CURRENT in-fold list (`r15APPVStep`);
  `r15APHSPeerLog` is one peer's round log, `r15APHSRoundTree` one synchronous
  round (all peers, one snapshot), `r15APHSHist ins n K L` the `K` rounds in order.
* The actual runs RETURN exactly this history: F12 `r15APHSRecvLog_run`, F15
  `r15APHSRound_run`, F16 `r15APHSAllRound_run`, F17 `r15APHSSched_run` (same
  input numeral `K`), F26 `r15APHSPipe` (`hist = r15APHSHistX x`). Built from the
  frozen composition lemmas only; no choice.
* Checker: `r15APRHistOkT ⌜n⌝ (r15APHSHist ins n K L) = true` iff every status of
  every peer in every one of the `K` rounds is `1` (`r15APHS_histOk`); statuses
  are always `1` or `3` (`r15APHS_log13`); zero rounds give the history `leaf`,
  which passes vacuously, and an empty inbox gives an empty peer log.
* All-ones characterization (`r15APHS_fold`): a peer's statuses are all `1` iff
  folding `r15APRMerge` over the snapshot lists actually delivered to it succeeds
  and returns its new list.
* `r15APHSGuard_every`, `r15APHSWrap_every`: for EVERY tree, the SAME unique result
  and count (and bounds) as RecognizerCost/Provenance; rejected trees give `leaf`
  (recognizer refusal; no history is claimed); an accepted `I = x.encode` has
  exactly one of: (history) `HistOk = false` and `leaf`; (cover) `HistOk = true`,
  the selected peer's final list fails the cover check, and `leaf`; (success)
  `HistOk = true`, cover `true`, no receive conflicted in any round
  (`r15APHSNoConflict`), every round's new list is the exact iterated merge of the
  delivered snapshot lists (`r15APHSMergeExact`), and the instance (guard) or the
  original solver's witness with the original verifier's `tt` (wrapper) with
  Provenance's `r15APPVEdgesFrom`. Precedence: the frozen selector checks the
  history first, so on a history failure the cover value is not consulted
  (either value is possible). The frozen output `leaf` does not itself reveal
  the reason; the reason is a theorem about the same run, not an emitted value.
* Controls (actual compiled runs): an in-fold conflict (peer 0 merges a key-1
  record, then meets an unequal key-0 record: statuses `[1, 3]`, the CURRENT
  two-record list retained, history refused, guard `leaf`); and a clean
  nonempty round (statuses all `1`, guard `stem` with exact merges).

Scope. This is the exact RETURNED status history plus its host-schedule
correspondence; it is NOT an event-instrumented machine trace. No early stop
or rollback (all `K` rounds run; refusal happens afterwards); no delivery
completeness, no global agreement, no claim that all initial records arrive;
membership is not authenticity; no `K` policy, funding or authentication. The
counts are the inherited EvalC upper bounds (unary node count). The history
chain uses no choice; the every-tree theorems and the controls inherit
`Classical.axiomOfChoice` through the bound; no axiom audit.
-/
import TreeCalculus.GatAffinePushRecordProvenance

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Host status history of the executed receives -/

/-- The status of one actual receive: `1` merged, `3` merge conflict. -/
def r15APHSStat (Rv L : List r15APRRec) : Nat :=
  match r15APRMerge Rv L with
  | some _ => 1
  | none => 3

/-- The statuses of one inbox, receiving in order into the CURRENT list. -/
def r15APHSRecvLog (L : Nat → List r15APRRec) : List r15APRRec → List Nat → List Nat
  | _, [] => []
  | Rv, w :: ws => r15APHSStat Rv (L w) :: r15APHSRecvLog L (r15APPVStep Rv (L w)) ws

/-- One peer's log in one round on the common snapshot `L`. -/
def r15APHSPeerLog (L : Nat → List r15APRRec) (ins : Nat → List Nat) (v : Nat) : List Nat :=
  r15APHSRecvLog L (L v) (ins v)

def r15APHSLogTree (l : List Nat) : Tree := r15APRTList (l.map Tree.num)

/-- One synchronous round's log: peers `0 … n-1`. -/
def r15APHSRoundTree (L : Nat → List r15APRRec) (ins : Nat → List Nat) (n : Nat) : Tree :=
  r15APRTList (r15APRStates (fun u => r15APHSLogTree (r15APHSPeerLog L ins u)) 0 n)

/-- `K` synchronous rounds' logs, first round first. -/
def r15APHSHist (ins : Nat → List Nat) (n : Nat) : Nat → (Nat → List r15APRRec) → Tree
  | 0, _ => .leaf
  | K + 1, L => .fork (r15APHSRoundTree L ins n) (r15APHSHist ins n K (r15APPVRound L ins))

/-- The exact history of the input's own run. -/
abbrev r15APHSHistX (x : r15APIVRaw) : Tree :=
  r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u [])

/-- Folding the merge over delivered lists; `none` at the first conflict. -/
def r15APHSFold : List r15APRRec → List (List r15APRRec) → Option (List r15APRRec)
  | Rv, [] => some Rv
  | Rv, M :: Ms =>
    match r15APRMerge Rv M with
    | some C => r15APHSFold C Ms
    | none => none

/-- No receive of any peer `v < n` in any of the input's `K` rounds conflicted. -/
abbrev r15APHSNoConflict (x : r15APIVRaw) : Prop :=
  ∀ t, t < x.K → ∀ v, v < x.n → ∀ s ∈ r15APHSPeerLog
    (r15APPVIter (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u [])) (fun i => x.ins.getD i []) v,
    s = 1

/-- Every round's new list of every peer is the exact iterated merge of its
current list with the snapshot lists delivered to it. -/
abbrev r15APHSMergeExact (x : r15APIVRaw) : Prop :=
  ∀ t, t < x.K → ∀ v, v < x.n →
    r15APHSFold (r15APPVIter (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u []) v)
      ((x.ins.getD v []).map (r15APPVIter (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u []))) =
    some (r15APPVIter (fun i => x.ins.getD i []) (t + 1) (fun u => x.Rs.getD u []) v)

/-- **Refusal classification of the guard's result on an accepted input.** -/
abbrev r15APHSClass (x : r15APIVRaw) (r : Tree) : Prop :=
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = false ∧ r = .leaf) ∨
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = true ∧
    r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) (r15APRList (r15APPVFinal x x.v)) = false ∧
    r = .leaf) ∨
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = true ∧
    r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) (r15APRList (r15APPVFinal x x.v)) = true ∧
    r15APHSNoConflict x ∧ r15APHSMergeExact x ∧
    ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
      r = .stem (r15APInstance G b) ∧ r15APPVEdgesFrom x G b)

/-- The same classification for the guarded wrapper's result. -/
abbrev r15APHSWClass (x : r15APIVRaw) (r : Tree) : Prop :=
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = false ∧ r = .leaf) ∨
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = true ∧
    r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) (r15APRList (r15APPVFinal x x.v)) = false ∧
    r = .leaf) ∨
  (r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = true ∧
    r15APRCoverT (Tree.num x.n) .leaf (Tree.num x.m) (r15APRList (r15APPVFinal x x.v)) = true ∧
    r15APHSNoConflict x ∧ r15APHSMergeExact x ∧
    ∃ (G : r15AffineGraph x.n x.m) (b : r15AffineOffset x.m),
      r = .fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt ∧
      r15APPVEdgesFrom x G b)

/-! ## Statuses -/

theorem r15APHS_stat_none {Rv L : List r15APRRec} (h : r15APRMerge Rv L = none) :
    r15APHSStat Rv L = 3 ∧ r15APPVStep Rv L = Rv := by
  unfold r15APHSStat r15APPVStep
  rw [h]
  exact ⟨rfl, rfl⟩

theorem r15APHS_stat_some {Rv L C : List r15APRRec} (h : r15APRMerge Rv L = some C) :
    r15APHSStat Rv L = 1 ∧ r15APPVStep Rv L = C := by
  unfold r15APHSStat r15APPVStep
  rw [h]
  exact ⟨rfl, rfl⟩

theorem r15APHS_stat13 (Rv L : List r15APRRec) : r15APHSStat Rv L = 1 ∨ r15APHSStat Rv L = 3 := by
  cases hm : r15APRMerge Rv L with
  | none => exact Or.inr (r15APHS_stat_none hm).1
  | some C => exact Or.inl (r15APHS_stat_some hm).1

/-- Status `3` is exactly a merge conflict, and the receiver keeps its CURRENT list. -/
theorem r15APHS_stat3 {Rv L : List r15APRRec} (h : r15APHSStat Rv L = 3) :
    r15APRMerge Rv L = none ∧ r15APPVStep Rv L = Rv := by
  cases hm : r15APRMerge Rv L with
  | none => exact ⟨rfl, (r15APHS_stat_none hm).2⟩
  | some C => exact absurd ((r15APHS_stat_some hm).1.symm.trans h) (by decide)

/-- Every logged status is `1` or `3`. -/
theorem r15APHS_log13 (L : Nat → List r15APRRec) : ∀ (ws : List Nat) (Rv : List r15APRRec) (s : Nat),
    s ∈ r15APHSRecvLog L Rv ws → s = 1 ∨ s = 3
  | [], _, _, hs => absurd hs List.not_mem_nil
  | w :: ws, Rv, s, hs => by
    rcases List.mem_cons.1 hs with e | e
    · subst e
      exact r15APHS_stat13 Rv (L w)
    · exact r15APHS_log13 L ws _ s e

/-- The frozen receiver's output, in status form. -/
theorem r15APHS_recvOut (v : Nat) (Rv L : List r15APRRec) :
    r15APRRecvOut v Rv (r15APRMerge Rv L) =
      .fork (Tree.num (r15APHSStat Rv L)) (r15APRState v (r15APPVStep Rv L)) := by
  unfold r15APHSStat r15APPVStep
  cases r15APRMerge Rv L <;> rfl

theorem r15APHS_peerLog_nil (L : Nat → List r15APRRec) (ins : Nat → List Nat) (v : Nat)
    (h : ins v = []) : r15APHSPeerLog L ins v = [] :=
  (congrArg (r15APHSRecvLog L (L v)) h).trans rfl

theorem r15APHS_hist_zero (ins : Nat → List Nat) (n : Nat) (L : Nat → List r15APRRec) :
    r15APHSHist ins n 0 L = .leaf ∧ r15APRHistOkT (Tree.num n) (r15APHSHist ins n 0 L) = true :=
  ⟨rfl, rfl⟩

/-! ## Exact merge folds -/

theorem r15APHSFold_none {Rv M : List r15APRRec} (Ms : List (List r15APRRec))
    (h : r15APRMerge Rv M = none) : r15APHSFold Rv (M :: Ms) = none := by
  simp only [r15APHSFold, h]

theorem r15APHSFold_some {Rv M C : List r15APRRec} (Ms : List (List r15APRRec))
    (h : r15APRMerge Rv M = some C) : r15APHSFold Rv (M :: Ms) = r15APHSFold C Ms := by
  simp only [r15APHSFold, h]

/-- **All statuses `1` iff the delivered lists merge exactly into the new list.** -/
theorem r15APHS_fold (L : Nat → List r15APRRec) : ∀ (ws : List Nat) (Rv : List r15APRRec),
    (∀ s ∈ r15APHSRecvLog L Rv ws, s = 1) ↔
      r15APHSFold Rv (ws.map L) = some (r15APPVRecv L Rv ws)
  | [], _ => ⟨fun _ => rfl, fun _ s hs => absurd hs List.not_mem_nil⟩
  | w :: ws, Rv => by
    have hmem : r15APHSStat Rv (L w) ∈ r15APHSRecvLog L Rv (w :: ws) := List.mem_cons_self
    cases hm : r15APRMerge Rv (L w) with
    | none =>
      have hs := (r15APHS_stat_none hm).1
      constructor
      · intro h
        exact absurd ((h _ hmem).symm.trans hs) (by decide)
      · intro h
        have h' : r15APHSFold Rv (L w :: ws.map L) = some (r15APPVRecv L Rv (w :: ws)) := h
        rw [r15APHSFold_none _ hm] at h'
        cases h'
    | some C =>
      obtain ⟨hs, hst⟩ := r15APHS_stat_some hm
      have eL : r15APHSRecvLog L Rv (w :: ws) = 1 :: r15APHSRecvLog L C ws := by
        show r15APHSStat Rv (L w) :: r15APHSRecvLog L (r15APPVStep Rv (L w)) ws = _
        rw [hs, hst]
      have eR : r15APPVRecv L Rv (w :: ws) = r15APPVRecv L C ws := by
        show r15APPVRecv L (r15APPVStep Rv (L w)) ws = _
        rw [hst]
      have eF : r15APHSFold Rv ((w :: ws).map L) = r15APHSFold C (ws.map L) :=
        r15APHSFold_some _ hm
      rw [eL, eR, eF]
      have ih := r15APHS_fold L ws C
      constructor
      · intro h
        exact ih.1 (fun s hs' => h s (List.mem_cons_of_mem _ hs'))
      · intro h s hs'
        rcases List.mem_cons.1 hs' with e | e
        · exact e
        · exact ih.2 h s e

theorem r15APHS_iter_succ (ins : Nat → List Nat) : ∀ (t : Nat) (L : Nat → List r15APRRec),
    r15APPVIter ins (t + 1) L = r15APPVRound (r15APPVIter ins t L) ins
  | 0, _ => rfl
  | t + 1, L => r15APHS_iter_succ ins t (r15APPVRound L ins)

/-! ## The checker on the exact history -/

theorem r15APHS_statusOk : ∀ l : List Nat,
    r15APRStatusOkT (r15APHSLogTree l) = true ↔ ∀ s ∈ l, s = 1
  | [] => ⟨fun _ _ hs => absurd hs List.not_mem_nil, fun _ => rfl⟩
  | 0 :: _ => ⟨fun h => absurd h Bool.false_ne_true,
      fun h => absurd (h 0 List.mem_cons_self) (by decide)⟩
  | 1 :: l => ⟨fun h s hs => (List.mem_cons.1 hs).elim id ((r15APHS_statusOk l).1 h s),
      fun h => (r15APHS_statusOk l).2 (fun s hs => h s (List.mem_cons_of_mem _ hs))⟩
  | (s + 2) :: _ => ⟨fun h => absurd h Bool.false_ne_true,
      fun h => absurd (h (s + 2) List.mem_cons_self) (by omega)⟩

theorem r15APHS_roundOk (f : Nat → Tree) : ∀ (c lo : Nat),
    r15APRRoundOkT (Tree.num c) (r15APRTList (r15APRStates f lo c)) = true ↔
      ∀ v, lo ≤ v → v < lo + c → r15APRStatusOkT (f v) = true
  | 0, _ => ⟨fun _ v h1 h2 => absurd h2 (by have := h1; omega), fun _ => rfl⟩
  | c + 1, lo => by
    have ih := r15APHS_roundOk f c (lo + 1)
    show (r15APRStatusOkT (f lo) &&
      r15APRRoundOkT (Tree.num c) (r15APRTList (r15APRStates f (lo + 1) c))) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ v hl hu
      rcases Nat.eq_or_lt_of_le hl with e | e
      · subst e
        exact h0
      · exact h1 v (by have := e; omega) (by have := hu; omega)
    · intro h
      exact ⟨h lo (Nat.le_refl _) (by omega),
        fun v h1 h2 => h v (by have := h1; omega) (by have := h2; omega)⟩

/-- **The history checker on the exact history**: `true` iff every status of
every peer `v < n` in every round `t < K` is `1`. -/
theorem r15APHS_histOk (ins : Nat → List Nat) (n : Nat) : ∀ (K : Nat) (L : Nat → List r15APRRec),
    r15APRHistOkT (Tree.num n) (r15APHSHist ins n K L) = true ↔
      ∀ t, t < K → ∀ v, v < n → ∀ s ∈ r15APHSPeerLog (r15APPVIter ins t L) ins v, s = 1
  | 0, _ => ⟨fun _ t ht => absurd ht (Nat.not_lt_zero t), fun _ => rfl⟩
  | K + 1, L => by
    have ih := r15APHS_histOk ins n K (r15APPVRound L ins)
    have hr := r15APHS_roundOk (fun u => r15APHSLogTree (r15APHSPeerLog L ins u)) n 0
    show (r15APRRoundOkT (Tree.num n) (r15APHSRoundTree L ins n) &&
      r15APRHistOkT (Tree.num n) (r15APHSHist ins n K (r15APPVRound L ins))) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, h1⟩ t ht v hv
      cases t with
      | zero => exact (r15APHS_statusOk _).1 (hr.1 h0 v (Nat.zero_le _) (by omega))
      | succ t => exact h1 t (by have := ht; omega) v hv
    · intro h
      exact ⟨hr.2 (fun v _ hv => (r15APHS_statusOk _).2 (h 0 (by omega) v (by have := hv; omega))),
        fun t ht v hv => h (t + 1) (by have := ht; omega) v hv⟩

theorem r15APHS_histX_ok (x : r15APIVRaw) :
    r15APRHistOkT (Tree.num x.n) (r15APHSHistX x) = true ↔ r15APHSNoConflict x :=
  r15APHS_histOk _ _ _ _

/-- No conflict in any round gives the exact iterated merges of every round. -/
theorem r15APHS_mergeExact (x : r15APIVRaw) (h : r15APHSNoConflict x) : r15APHSMergeExact x := by
  intro t ht v hv
  have hf := (r15APHS_fold (r15APPVIter (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u []))
    (x.ins.getD v []) (r15APPVIter (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u []) v)).1
    (h t ht v hv)
  exact hf.trans (congrArg some
    (congrFun (r15APHS_iter_succ (fun i => x.ins.getD i []) t (fun u => x.Rs.getD u [])) v).symm)

/-! ## The actual runs return exactly this history -/

theorem r15APHSRecvLog_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m v : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) :
    ∀ (ws : List Nat), (∀ w ∈ ws, w < n) → ∀ Rv : List r15APRRec,
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRState v Rv) (r15APRTList (ws.map (fun w => r15APRMsg w v (L w))))]
      r15APRRecvLogF
      (.fork (r15APRState v (r15APPVRecv L Rv ws)) (r15APHSLogTree (r15APHSRecvLog L Rv ws))) k N
  | [], _, Rv => by
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_nil Q (r15APRState v Rv)
    exact ⟨k, N, h⟩
  | w :: ws, hw, Rv => by
    have hwn : w < n := hw w List.mem_cons_self
    obtain ⟨k1, N1, h1, _⟩ := r15APRRecv_accepted Q HL.base v Rv (Tree.num w) (L w) (hL w hwn).1
    rw [r15APHS_recvOut] at h1
    have h1' : Tree.gcRunC (garProg ++ Q) [.fork (r15APRState v Rv) (r15APRMsg w v (L w))]
        r15APRRecvF (.fork (Tree.num (r15APHSStat Rv (L w)))
          (r15APRState v (r15APPVStep Rv (L w)))) k1 N1 := h1
    obtain ⟨k2, N2, h2⟩ := r15APHSRecvLog_run Q HL n m v L hL ws
      (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (r15APPVStep Rv (L w))
    obtain ⟨k, N, h, _⟩ := r15APRRecvLog_cons Q HL h1' h2
    exact ⟨k, N, h⟩

theorem r15APHSRound_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (n m : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) (v : Nat) (hv : v < n) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num v))
        (r15APRTList ((ins v).map Tree.num))] r15APRRoundF
      (.fork (r15APRState v (r15APPVRound L ins v)) (r15APHSLogTree (r15APHSPeerLog L ins v))) k N := by
  obtain ⟨k1, N1, h1, _⟩ := r15APRNth_run Q HL v
    (r15APRStates (fun u => r15APRState u (L u)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨k2, N2, h2, _⟩ := r15APRDeliver_run Q HL L n v (ins v) (hins v)
  obtain ⟨k3, N3, h3⟩ := r15APHSRecvLog_run Q HL n m v L hL (ins v) (hins v) (L v)
  obtain ⟨k, N, h, _⟩ := r15APRRound_comp Q HL h1 h2 h3
  exact ⟨k, N, h⟩

theorem r15APHSAllRound_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m : Nat)
    (L : Nat → List r15APRRec) (hL : ∀ w, w < n → r15APCGOk n m (L w)) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (cnt lo : Nat), lo + cnt ≤ n → ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
        (r15APRInboxes ins lo cnt)] r15APRAllRoundF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVRound L ins u)) lo cnt))
        (r15APRTList (r15APRStates (fun u => r15APHSLogTree (r15APHSPeerLog L ins u)) lo cnt))) k N
  | 0, lo, _ => by
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_nil Q
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (Tree.num lo))
    exact ⟨k, N, h⟩
  | cnt + 1, lo, hc => by
    obtain ⟨k1, N1, h1⟩ := r15APHSRound_run Q HS.base n m L hL ins hins lo (by omega)
    obtain ⟨k2, N2, h2⟩ := r15APHSAllRound_run Q HS n m L hL ins hins cnt (lo + 1) (by omega)
    obtain ⟨k, N, h, _⟩ := r15APRAllRound_cons Q HS h1 h2
    exact ⟨k, N, h⟩

/-- **The actual schedule F17** on `⌜K⌝` returns the states of `K` rounds AND
exactly the host history `r15APHSHist ins n K L`. -/
theorem r15APHSSched_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n m : Nat)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n) :
    ∀ (K : Nat) (L : Nat → List r15APRRec), (∀ w, w < n → r15APCGOk n m (L w)) →
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num K) (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n))
        (r15APRInboxes ins 0 n))] r15APRScheduleF
      (.fork (r15APRTList (r15APRStates (fun u => r15APRState u (r15APPVIter ins K L u)) 0 n))
        (r15APHSHist ins n K L)) k N
  | 0, L, _ => by
    obtain ⟨k, N, h, _⟩ := r15APRSched_zero Q
      (r15APRTList (r15APRStates (fun u => r15APRState u (L u)) 0 n)) (r15APRInboxes ins 0 n)
    exact ⟨k, N, h⟩
  | K + 1, L, hL => by
    obtain ⟨k1, N1, h1⟩ := r15APHSAllRound_run Q HS n m L hL ins hins n 0 (by omega)
    obtain ⟨k2, N2, h2⟩ := r15APHSSched_run Q HS n m ins hins K (r15APPVRound L ins)
      (r15APPVRound_ok L hL ins hins)
    obtain ⟨k, N, h, _⟩ := r15APRSched_succ Q HS h1 h2
    exact ⟨k, N, h⟩

/-- **The actual pipeline F26 on `x.encode`** selects on the final held lists with
exactly the history `r15APHSHistX x`. -/
theorem r15APHSPipe (x : r15APIVRaw) (hx : x.WF) :
    ∃ k N, Tree.gcRunC (garProg ++ r15APIVQ) [x.encode] r15APRPipeF
      (r15APRSelectSpec x.n x.m x.v
        (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n) (r15APHSHistX x)) k N := by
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
  obtain ⟨k1, N1, h1⟩ := r15APHSSched_run r15APIVQ V.base x.n x.m
    (fun i => x.ins.getD i []) hins' x.K (fun u => x.Rs.getD u []) hL0
  obtain ⟨k2, N2, h2, _⟩ := r15APRSelect_run r15APIVQ V x.n x.m x.v
    (r15APRStates (fun u => r15APRState u
      (r15APPVIter (fun i => x.ins.getD i []) x.K (fun u => x.Rs.getD u []) u)) 0 x.n)
    (r15APHSHist (fun i => x.ins.getD i []) x.n x.K (fun u => x.Rs.getD u []))
  obtain ⟨k, N, h, _⟩ := r15APRPipe_comp r15APIVQ V h1 h2
  refine ⟨k, N, ?_⟩
  show Tree.gcRunC (garProg ++ r15APIVQ)
    [.fork (.fork (Tree.num x.n) (.fork (Tree.num x.m) (Tree.num x.v)))
      (.fork (Tree.num x.K) (.fork (r15APRTList (r15APIVStatesL 0 x.Rs)) (r15APIVInsTree x.ins)))]
    r15APRPipeF _ k N
  rw [eS, eI]
  exact h

/-! ## Selection: history first, then cover -/

theorem r15APHSSelect_cls {n m v : Nat} {sts : List Tree} {hist : Tree} {Lv : List r15APRRec}
    (hg : r15APRGetT sts v = .stem (.fork (Tree.num v) (r15APRList Lv))) :
    (r15APRHistOkT (Tree.num n) hist = false ∧ r15APRSelectSpec n m v sts hist = .leaf) ∨
    (r15APRHistOkT (Tree.num n) hist = true ∧
      r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Lv) = false ∧
      r15APRSelectSpec n m v sts hist = .leaf) ∨
    (r15APRHistOkT (Tree.num n) hist = true ∧
      r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Lv) = true ∧
      r15APRSelectSpec n m v sts hist = .stem (.fork (Tree.num n) (r15APRStripT (r15APRList Lv)))) := by
  cases hh : r15APRHistOkT (Tree.num n) hist with
  | false => exact Or.inl ⟨by first | rfl | exact hh, by simp [r15APRSelectSpec, hh]⟩
  | true =>
    cases hc : r15APRCoverT (Tree.num n) .leaf (Tree.num m) (r15APRList Lv) with
    | false =>
      exact Or.inr (Or.inl ⟨by first | rfl | exact hh, by first | rfl | exact hc,
        by simp [r15APRSelectSpec, hh, hg, hc]⟩)
    | true =>
      exact Or.inr (Or.inr ⟨by first | rfl | exact hh, by first | rfl | exact hc,
        by simp [r15APRSelectSpec, hh, hg, hc]⟩)

/-! ## The guard run with its classification -/

/-- **Same run, classified**: on every well-formed `x`, the guard's actual run on
`x.encode` and the exact classification of its result. -/
theorem r15APHSGuard_run (x : r15APIVRaw) (hx : x.WF) :
    ∃ (r : Tree) (M : Nat), Tree.EvalC r15APIVGuardPipe x.encode r (M + 18) ∧ r15APHSClass x r := by
  obtain ⟨k, N, hp⟩ := r15APHSPipe x hx
  obtain ⟨M, hG, _⟩ := r15APIVGuard_pass _ (r15APIVInputT_complete x hx) hp
  refine ⟨_, M, hG, ?_⟩
  have hOP := r15APPVFinal_inv x hx
  obtain ⟨hv, _, _, _, _⟩ := hx
  have hg : r15APRGetT (r15APRStates (fun u => r15APRState u (r15APPVFinal x u)) 0 x.n) x.v =
      .stem (.fork (Tree.num x.v) (r15APRList (r15APPVFinal x x.v))) := by
    have h0 := r15APRGetT_states (fun u => r15APRState u (r15APPVFinal x u)) x.n 0 x.v hv
    rw [Nat.zero_add] at h0
    exact h0
  rcases r15APHSSelect_cls (n := x.n) (m := x.m) (hist := r15APHSHistX x) hg with
    ⟨hh, hl⟩ | ⟨hh, hc, hl⟩ | ⟨hh, hc, hs⟩
  · exact Or.inl ⟨hh, hl⟩
  · exact Or.inr (Or.inl ⟨hh, hc, hl⟩)
  · obtain ⟨G, b, hinst, hmem⟩ := r15APPV_cover_records x.n x.m (r15APPVFinal x x.v) hc
    have hNC : r15APHSNoConflict x := (r15APHS_histX_ok x).1 hh
    exact Or.inr (Or.inr ⟨hh, hc, hNC, r15APHS_mergeExact x hNC, G, b,
      hs.trans (congrArg Tree.stem hinst), fun e => hOP.2 x.v hv _ (hmem e)⟩)

/-! ## Every tree: the same unique results, with history and refusal reason -/

/-- **The guard on every tree**: the unique result and count of
`r15APQCGuard_every` (bound kept); `leaf` on rejected trees; on accepted
`I = x.encode` the exact classification `r15APHSClass x r`. -/
theorem r15APHSGuard_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardPipe I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGGuardC (Tree.size I) + 18 ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ r15APHSClass x r) := by
  obtain ⟨r, c, hG, hb, hu, hrej, _⟩ := r15APQCGuard_every I
  refine ⟨r, c, hG, hb, hu, hrej, fun hI => ?_⟩
  obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
  subst hIx
  obtain ⟨r0, M, hG0, hcls⟩ := r15APHSGuard_run x hx
  have e : r0 = r := (hu hG0).1
  subst e
  exact ⟨x, hx, rfl, hcls⟩

/-- **The guarded wrapper on every tree**: the unique result and count of
`r15APQCWrap_every` (bound kept); `leaf` on rejected trees; on accepted
`I = x.encode` the same classification with the wrapper's outputs. -/
theorem r15APHSWrap_every (I : Tree) :
    ∃ (r : Tree) (c : Nat), Tree.EvalC r15APIVGuardSolveCheck I r c ∧
      c ≤ r15APQCRecB (Tree.size I) + r15APCGWrapC (Tree.size I) ∧
      (∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardSolveCheck I r' c' → r' = r ∧ c' = c) ∧
      (r15APIVInputT I = false → r = .leaf) ∧
      (r15APIVInputT I = true → ∃ x : r15APIVRaw, x.WF ∧ I = x.encode ∧ r15APHSWClass x r) := by
  obtain ⟨r, c, hW, hb, hu, hrej, _⟩ := r15APQCWrap_every I
  refine ⟨r, c, hW, hb, hu, hrej, fun hI => ?_⟩
  obtain ⟨x, hx, hIx⟩ := r15APIVInputT_sound I hI
  subst hIx
  obtain ⟨r0, M, hG0, hcls⟩ := r15APHSGuard_run x hx
  refine ⟨x, hx, rfl, ?_⟩
  have hleaf : Tree.EvalC r15APIVGuardPipe x.encode .leaf (M + 18) → r = .leaf := fun h => by
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode .leaf ((M + 18) + 1 + 2) :=
      r15NetCompose_cost (u := M + 18) (v := 1) h r15APRWc_leaf
    exact (hu hT).1.symm
  rcases hcls with ⟨hh, hl⟩ | ⟨hh, hc, hl⟩ | ⟨hh, hc, hNC, hME, G, b, hrG, hP⟩
  · subst hl
    exact Or.inl ⟨hh, hleaf hG0⟩
  · subst hl
    exact Or.inr (Or.inl ⟨hh, hc, hleaf hG0⟩)
  · subst hrG
    obtain ⟨Ns, hs⟩ := r15APSolver_code G b
    obtain ⟨Nv, hv, _⟩ := r15APVerifier_solver G b
    have hsc := r15NetCompose_cost (r15APRPair_run hs) (r15APRPair_run hv)
    have hW' := r15APRWc_stem hsc
    have hT : Tree.EvalC r15APIVGuardSolveCheck x.encode
        (.fork (.fork (r15APInstance G b) (r15APRawCode (r15AffinePushSolveRaw G b))) Tree.tt)
        ((M + 18) + (((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) + 2) :=
      r15NetCompose_cost (u := M + 18) (v := ((Ns + 18) + 3) + ((Nv + 18) + 3) + 2 + 1) hG0 hW'
    exact Or.inr (Or.inr ⟨hh, hc, hNC, hME, G, b, (hu hT).1.symm, hP⟩)

/-! ## Controls -/

/-- Peer 0's own record (key 0). -/
def r15APHSRecA : r15APRRec := ⟨0, 0, 1, false⟩
/-- Peer 1's record (key 1). -/
def r15APHSRecC : r15APRRec := ⟨1, 1, 2, false⟩
/-- Peer 2's record: same key 0 as `r15APHSRecA`, unequal bit. -/
def r15APHSRecA' : r15APRRec := ⟨0, 0, 1, true⟩

/-- In-fold conflict input: `n = 3`, `m = 2`, `v = 0`, `K = 1`; peer 0 receives
from peer 1 then peer 2. -/
def r15APHSConfRaw : r15APIVRaw :=
  ⟨3, 2, 0, 1, [[r15APHSRecA], [r15APHSRecC], [r15APHSRecA']], [[1, 2], [], []]⟩

theorem r15APHS_confWF : r15APHSConfRaw.WF := by
  unfold r15APIVRaw.WF
  decide

/-- **Conflict control**: peer 0's statuses are `[1, 3]`: the key-1 record merges,
then the unequal key-0 record conflicts and the CURRENT two-record list (not the
round-start list) is kept; the exact history is refused; the actual guard run
returns `leaf` at a unique count within the every-tree bound, with reason
"history". -/
theorem r15APHS_ctl_conflict :
    r15APHSStat [r15APHSRecA] [r15APHSRecC] = 1 ∧
    r15APHSStat [r15APHSRecA, r15APHSRecC] [r15APHSRecA'] = 3 ∧
    r15APPVStep [r15APHSRecA, r15APHSRecC] [r15APHSRecA'] = [r15APHSRecA, r15APHSRecC] ∧
    r15APHSPeerLog (fun u => r15APHSConfRaw.Rs.getD u []) (fun i => r15APHSConfRaw.ins.getD i []) 0 =
      [1, 3] ∧
    r15APPVFinal r15APHSConfRaw 0 = [r15APHSRecA, r15APHSRecC] ∧
    r15APHSHistX r15APHSConfRaw =
      .fork (r15APRTList [r15APRTList [Tree.num 1, Tree.num 3], .leaf, .leaf]) .leaf ∧
    r15APRHistOkT (Tree.num r15APHSConfRaw.n) (r15APHSHistX r15APHSConfRaw) = false ∧
    ∃ c, Tree.EvalC r15APIVGuardPipe r15APHSConfRaw.encode .leaf c ∧
      c ≤ r15APQCRecB (Tree.size r15APHSConfRaw.encode) +
        r15APCGGuardC (Tree.size r15APHSConfRaw.encode) + 18 ∧
      ∀ {r' : Tree} {c' : Nat}, Tree.EvalC r15APIVGuardPipe r15APHSConfRaw.encode r' c' →
        r' = .leaf ∧ c' = c := by
  have hH : r15APRHistOkT (Tree.num r15APHSConfRaw.n) (r15APHSHistX r15APHSConfRaw) = false := by
    decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, hH, ?_⟩
  obtain ⟨r, M, hG, hcls⟩ := r15APHSGuard_run r15APHSConfRaw r15APHS_confWF
  rcases hcls with ⟨_, hl⟩ | ⟨hh, _, _⟩ | ⟨hh, _⟩
  · subst hl
    obtain ⟨_, _, _, hbG, huG, _, _⟩ := r15APQCGuard_every r15APHSConfRaw.encode
    exact ⟨M + 18, hG, Nat.le_trans (Nat.le_of_eq (huG hG).2) hbG, fun h' => h'.det hG⟩
  · exact absurd (hh.symm.trans hH) (by decide)
  · exact absurd (hh.symm.trans hH) (by decide)

/-- The clean control's record. -/
def r15APHSRecB : r15APRRec := ⟨0, 0, 1, true⟩

/-- Clean nonempty round: `n = 2`, `m = 1`, `v = 0`, `K = 1`; both peers hold the
same record and receive each other's list. -/
def r15APHSOkRaw : r15APIVRaw := ⟨2, 1, 0, 1, [[r15APHSRecB], [r15APHSRecB]], [[1], [0]]⟩

theorem r15APHS_okWF : r15APHSOkRaw.WF := by
  unfold r15APIVRaw.WF
  decide

/-- **Clean control**: one nonempty round with statuses all `1`; the history is
accepted; the actual guard run returns a `stem` instance whose single edge record
is the initial record, with the exact merges, within the every-tree bound. -/
theorem r15APHS_ctl_clean :
    r15APHSHistX r15APHSOkRaw =
      .fork (r15APRTList [r15APRTList [Tree.num 1], r15APRTList [Tree.num 1]]) .leaf ∧
    r15APRHistOkT (Tree.num r15APHSOkRaw.n) (r15APHSHistX r15APHSOkRaw) = true ∧
    r15APHSMergeExact r15APHSOkRaw ∧
    ∃ (G : r15AffineGraph 2 1) (b : r15AffineOffset 1) (c : Nat),
      Tree.EvalC r15APIVGuardPipe r15APHSOkRaw.encode (.stem (r15APInstance G b)) c ∧
      c ≤ r15APQCRecB (Tree.size r15APHSOkRaw.encode) +
        r15APCGGuardC (Tree.size r15APHSOkRaw.encode) + 18 ∧
      ∀ e : Fin 1, (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) = r15APHSRecB := by
  have hH : r15APRHistOkT (Tree.num r15APHSOkRaw.n) (r15APHSHistX r15APHSOkRaw) = true := by
    decide
  have hC : r15APRCoverT (Tree.num r15APHSOkRaw.n) .leaf (Tree.num r15APHSOkRaw.m)
      (r15APRList (r15APPVFinal r15APHSOkRaw r15APHSOkRaw.v)) = true := by
    decide
  obtain ⟨r, M, hG, hcls⟩ := r15APHSGuard_run r15APHSOkRaw r15APHS_okWF
  rcases hcls with ⟨hh, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, _, hME, G, b, hrG, hP⟩
  · exact absurd (hh.symm.trans hH) (by decide)
  · exact absurd (hc.symm.trans hC) (by decide)
  · subst hrG
    obtain ⟨_, _, _, hbG, huG, _, _⟩ := r15APQCGuard_every r15APHSOkRaw.encode
    refine ⟨by decide, hH, hME, G, b, M + 18, hG, Nat.le_trans (Nat.le_of_eq (huG hG).2) hbG,
      fun e => ?_⟩
    obtain ⟨u, hu, hm⟩ := hP e
    have hu2 : u < 2 := hu
    cases u with
    | zero =>
      have hm' : (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) ∈ [r15APHSRecB] := hm
      exact List.mem_singleton.1 hm'
    | succ u =>
      have hu0 : u = 0 := by omega
      subst hu0
      have hm' : (⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ : r15APRRec) ∈ [r15APHSRecB] := hm
      exact List.mem_singleton.1 hm'

end Gat
end TreeCalculus
