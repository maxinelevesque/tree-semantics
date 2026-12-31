/-
UNCOMPILED N2 push-wave draft (roadmap E: executed record rounds versus the
abstract flooding schedule). No local Lean/lake was run; no remote check.

Imports `GatAffinePushRecord` (accepted imports only) and the bootstrapped,
UNCOMPILED `GatAffinePushGossip` draft (original version, importing
only accepted `GatAffine15ForestRoot`). Every claim here therefore also
depends on that uncompiled prerequisite.

# Actual records realise the abstract possession masks

Instance records. Edge `e` of `(G, b)` is the record
`⟨e, src e, dst e, b e⟩` (`r15APRInstRec`). Peer `v`'s state in round `k` is
`fork ⌜v⌝ R`, where `R` lists, in increasing key order, exactly the instance
records `e` with `r15APKnow G k v e` (`r15APRConfig`). The possession bit of
the abstract model is never used as a record: `r15APRKnowList_holds` and
`r15APRKnowList_payload` say that a key is present iff the abstract bit is
set, and that every present record IS the instance's own edge triple.

Initial knowledge (round 0): own incident edge records only (`r15APKnow 0 =
r15APInc`). This initial distribution is the host's incident-view assumption;
afterwards no peer program reads the instance.

Synchronous round with a snapshot. In round `k`, every message delivered to
`v` is the output of the EXECUTED sender tree on the round-`k` state of its
sender (`r15APRRoundMsgs`), never on a partially updated state. `v` then runs
the executed fold tree once over its inbox, in inbox order. Inbox: for each
edge `e'` in index order, the other endpoint when `src e' = v`, then when
`dst e' = v` (a loop delivers `v`'s own snapshot, which is harmless).

Proved (as source): one executed round maps `r15APRConfig k` to
`r15APRConfig (k+1)` with explicit EvalC bounds (`r15APRRound_peer`,
`r15APRRound_send`); every executed synchronous schedule of the actual trees
is forced, by EvalC determinism, to equal the abstract configuration
(`r15APRExec_eq`), and such a schedule exists for every number of rounds
(`r15APRExec_exists`). After `n-1` rounds a peer holds exactly its
component's records and connected peers hold identical record lists.

Not proved here: that message delivery (routing between peers) is itself an
executed program; asynchrony or loss; authentication of the carried sender
address; that a component-local solver run on the held records reproduces the
D driver's outcome; optimality of `n-1` rounds; physical message or memory cost.
-/
import TreeCalculus.GatAffinePushRecord
import TreeCalculus.GatAffinePushRecordSched
import TreeCalculus.GatAffinePushGossip

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Instance records and lifted masks -/

def r15APRInstRec {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (k : Nat) :
    r15APRRec :=
  if h : k < m then ⟨k, (G.src ⟨k, h⟩).val, (G.dst ⟨k, h⟩).val, b ⟨k, h⟩⟩ else ⟨k, 0, 0, false⟩

theorem r15APRInstRec_key {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) : (r15APRInstRec G b k).key = k := by
  unfold r15APRInstRec
  split <;> rfl

theorem r15APRInstRec_edge {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (e : Fin m) :
    r15APRInstRec G b e.val = ⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ := by
  simp [r15APRInstRec, e.isLt]

/-- Every instance record costs at most `m + 2n + 7` serialized nodes. -/
theorem r15APRInstRec_size {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (hk : k < m) :
    Tree.size (r15APRCode (r15APRInstRec G b k)) + 1 ≤ m + 2 * n + 8 := by
  have e : r15APRInstRec G b k =
      (⟨k, (G.src ⟨k, hk⟩).val, (G.dst ⟨k, hk⟩).val, b ⟨k, hk⟩⟩ : r15APRRec) := by
    simp [r15APRInstRec, hk]
  have h1 := (G.src ⟨k, hk⟩).isLt
  have h2 := (G.dst ⟨k, hk⟩).isLt
  rw [e, r15APRSize_code]
  try dsimp only
  split <;> omega

def r15APRLift {m : Nat} (K : Fin m → Bool) (k : Nat) : Bool :=
  if h : k < m then K ⟨k, h⟩ else false

/-! ## Configurations: actual held records -/

def r15APRKnowList {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (k : Nat)
    (v : Fin n) : List r15APRRec :=
  r15APRHeld (r15APRInstRec G b) (r15APRLift (r15APKnow G k v)) 0 m

def r15APRConfig {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (k : Nat)
    (v : Fin n) : Tree :=
  r15APRState v.val (r15APRKnowList G b k v)

theorem r15APRKnowList_sorted {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (v : Fin n) : r15APRSorted 0 (r15APRKnowList G b k v) = true :=
  r15APRHeld_sorted (r15APRInstRec G b) (r15APRInstRec_key G b) _ m 0 0 (Nat.le_refl _)

/-- **Possession is an actual record.** Key `e` is present iff the abstract bit is set. -/
theorem r15APRKnowList_holds {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (v : Fin n) (e : Fin m) :
    (∃ r ∈ r15APRKnowList G b k v, r.key = e.val) ↔ r15APKnow G k v e = true := by
  constructor
  · rintro ⟨r, hr, hk⟩
    obtain ⟨hp, _, _, _⟩ := r15APRHeld_sound (r15APRInstRec G b) (r15APRInstRec_key G b) _ m 0 r hr
    rw [hk] at hp
    simpa [r15APRLift, e.isLt] using hp
  · intro h
    refine ⟨r15APRInstRec G b e.val,
      r15APRHeld_complete (r15APRInstRec G b) _ m 0 e.val (Nat.zero_le _) (by simp [e.isLt])
        (by simpa [r15APRLift, e.isLt] using h),
      r15APRInstRec_key G b e.val⟩

/-- **Every held record is the instance's own edge triple.** -/
theorem r15APRKnowList_payload {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (v : Fin n) (r : r15APRRec) (hr : r ∈ r15APRKnowList G b k v) :
    ∃ e : Fin m, r = ⟨e.val, (G.src e).val, (G.dst e).val, b e⟩ ∧ r15APKnow G k v e = true := by
  obtain ⟨hp, hr', _, hlt⟩ :=
    r15APRHeld_sound (r15APRInstRec G b) (r15APRInstRec_key G b) _ m 0 r hr
  have hlt' : r.key < m := by omega
  refine ⟨⟨r.key, hlt'⟩, ?_, ?_⟩
  · exact hr'.trans (r15APRInstRec_edge G b ⟨r.key, hlt'⟩)
  · simpa [r15APRLift, hlt'] using hp

/-! ## Inbox and the abstract round -/

/-- Senders whose messages `v` receives, edge by edge. -/
def r15APRInboxL {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) : List (Fin m) → List (Fin n)
  | [] => []
  | e :: es => (if G.src e = v then [G.dst e] else []) ++
      ((if G.dst e = v then [G.src e] else []) ++ r15APRInboxL G v es)

def r15APRInbox {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) : List (Fin n) :=
  r15APRInboxL G v (List.finRange m)

theorem r15APRAnyIf {α : Type} (c : Prop) [Decidable c] (x : α) (K : α → Bool) :
    (if c then [x] else []).any K = (decide c && K x) := by
  by_cases h : c <;> simp [h]

theorem r15APRInboxL_any {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) (K : Fin n → Bool) :
    ∀ es : List (Fin m), (r15APRInboxL G v es).any K =
      es.any (fun e' => (decide (G.src e' = v) && K (G.dst e')) ||
        (decide (G.dst e' = v) && K (G.src e')))
  | [] => rfl
  | e :: es => by
    simp only [r15APRInboxL, List.any_append, List.any_cons, r15APRAnyIf,
      r15APRInboxL_any G v K es, Bool.or_assoc]

theorem r15APRInboxL_length {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    ∀ es : List (Fin m), (r15APRInboxL G v es).length ≤ 2 * es.length
  | [] => Nat.le_refl _
  | e :: es => by
    have ih := r15APRInboxL_length G v es
    by_cases hs : G.src e = v <;> by_cases hd : G.dst e = v <;>
      simp [r15APRInboxL, hs, hd] <;> omega

/-- At most `2m` messages per peer per round. -/
theorem r15APRInbox_length {n m : Nat} (G : r15AffineGraph n m) (v : Fin n) :
    (r15APRInbox G v).length ≤ 2 * m := by
  have h := r15APRInboxL_length G v (List.finRange m)
  rw [List.length_finRange] at h
  exact h

theorem r15APRKnow_succ {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (v : Fin n) (e : Fin m) :
    r15APKnow G (k + 1) v e =
      (r15APKnow G k v e || (r15APRInbox G v).any (fun w => r15APKnow G k w e)) := by
  exact (congrArg (r15APKnow G k v e || ·)
    (r15APRInboxL_any G v (fun w => r15APKnow G k w e) (List.finRange m))).symm

theorem r15APRAny_false {α : Type} : ∀ l : List α, l.any (fun _ => false) = false
  | [] => rfl
  | _ :: l => r15APRAny_false l

theorem r15APRLift_succ {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (v : Fin n) (j : Nat) :
    r15APRLift (r15APKnow G (k + 1) v) j =
      (r15APRLift (r15APKnow G k v) j ||
        (r15APRInbox G v).any (fun w => r15APRLift (r15APKnow G k w) j)) := by
  by_cases h : j < m
  · simp only [r15APRLift, dite_eq_left h]
    exact r15APRKnow_succ G k v ⟨j, h⟩
  · simp only [r15APRLift, dite_eq_right h]
    exact (r15APRAny_false _).symm

/-! ## Executed rounds -/

/-- Sender predicates indexed by the numeric sender address. -/
def r15APRSenderPred {n m : Nat} (G : r15AffineGraph n m) (k w : Nat) : Nat → Bool :=
  if h : w < n then r15APRLift (r15APKnow G k ⟨w, h⟩) else fun _ => false

theorem r15APRSenderPred_val {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (w : Fin n) :
    r15APRSenderPred G k w.val = r15APRLift (r15APKnow G k w) := by
  simp [r15APRSenderPred, w.isLt]

theorem r15APRSenderPred_val_apply {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (w : Fin n)
    (j : Nat) : r15APRSenderPred G k w.val j = r15APRLift (r15APKnow G k w) j := by
  rw [r15APRSenderPred_val]

theorem r15APRAny_sender {n m : Nat} (G : r15AffineGraph n m) (k j : Nat) :
    ∀ l : List (Fin n), (l.map Fin.val).any (fun w => r15APRSenderPred G k w j) =
      l.any (fun w => r15APRLift (r15APKnow G k w) j)
  | [] => rfl
  | w :: l => by
    simp only [List.map_cons, List.any_cons, r15APRSenderPred_val_apply, r15APRAny_sender G k j l]

theorem r15APRMsgs_sender {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k v : Nat) : ∀ l : List (Fin n),
    (l.map Fin.val).map (fun w => r15APRMsg w v
        (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G k w) 0 m)) =
      l.map (fun w => r15APRMsg w.val v (r15APRKnowList G b k w))
  | [] => rfl
  | w :: l => by
    simp only [List.map_cons, r15APRSenderPred_val, r15APRMsgs_sender G b k v l, r15APRKnowList]

/-- Messages delivered to `v` in round `k`: sender outputs on round-`k` states. -/
def r15APRRoundMsgs {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) (k : Nat)
    (v : Fin n) : Tree :=
  r15APRTList ((r15APRInbox G v).map (fun w => r15APRMsg w.val v.val (r15APRKnowList G b k w)))

/-- A conservative per-message allowance for peer `v`. -/
def r15APRRoundX (n m v : Nat) : Nat :=
  3000 * (v + 1) + 10000 * (1 + m * (m + 2 * n + 8)) + 8000

/-- **Executed sender** on a round-`k` state: the message it builds. -/
theorem r15APRRound_send {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (w v : Fin n) :
    ∃ N, Tree.EvalC r15APRSender (.fork (r15APRConfig G b k w) (Tree.num v.val))
      (r15APRMsg w.val v.val (r15APRKnowList G b k w)) (N + 18) ∧ N ≤ 2000 :=
  r15APRSender_evalC w.val v.val _

/-- **One executed synchronous round at `v`.** The executed fold tree, given the
snapshot messages, returns exactly the next configuration, with one EvalC run. -/
theorem r15APRRound_peer {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (v : Fin n) :
    ∃ N, Tree.EvalC r15APRPeerRound (.fork (r15APRConfig G b k v) (r15APRRoundMsgs G b k v))
      (r15APRConfig G b (k + 1) v) (N + 18) ∧
      N ≤ ((r15APRInbox G v).length + 1) * r15APRRoundX n m v.val +
        17000 * Tree.size (r15APRRoundMsgs G b k v) := by
  have hS := r15APRHeld_full_size (r15APRInstRec G b) m (m + 2 * n + 8)
    (fun k hk => r15APRInstRec_size G b k hk) m 0 (by omega)
  have hX : 3000 * (v.val + 1) + 10000 * Tree.size (r15APRList
      (r15APRHeld (r15APRInstRec G b) (fun _ => true) 0 m)) + 8000 ≤ r15APRRoundX n m v.val := by
    unfold r15APRRoundX
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 10000 hS) _) 8000
  have hp' : ∀ j, r15APRLift (r15APKnow G (k + 1) v) j =
      (r15APRLift (r15APKnow G k v) j ||
        ((r15APRInbox G v).map Fin.val).any (fun w => r15APRSenderPred G k w j)) := by
    intro j
    rw [r15APRLift_succ, r15APRAny_sender]
  obtain ⟨N, h, hN⟩ := r15APRPeerRound_evalC (r15APRInstRec G b) (r15APRInstRec_key G b)
    v.val m (r15APRSenderPred G k) (r15APRRoundX n m v.val) hX ((r15APRInbox G v).map Fin.val)
    (r15APRLift (r15APKnow G k v)) (r15APRLift (r15APKnow G (k + 1) v)) hp'
  rw [r15APRMsgs_sender G b k v.val] at h hN
  rw [List.length_map] at hN
  exact ⟨N, h, hN⟩

/-! ## Every executed synchronous schedule equals the abstract one -/

/-- Configurations reachable by `k` executed synchronous rounds: every message is
an actual sender output on the PREVIOUS round's state, and every new state is
an actual fold-tree output on the previous state and those messages. -/
inductive r15APRExec {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    Nat → (Fin n → Tree) → Prop where
  | zero : r15APRExec G b 0 (r15APRConfig G b 0)
  | step {k : Nat} {S S' : Fin n → Tree} : r15APRExec G b k S →
      (∀ v : Fin n, ∃ M : Fin n → Tree,
        (∀ w : Fin n, ∃ c, Tree.EvalC r15APRSender (.fork (S w) (Tree.num v.val)) (M w) c) ∧
        ∃ c, Tree.EvalC r15APRPeerRound
          (.fork (S v) (r15APRTList ((r15APRInbox G v).map M))) (S' v) c) →
      r15APRExec G b (k + 1) S'

/-- **Determinism**: any executed schedule of the actual trees is the abstract one. -/
theorem r15APRExec_eq {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ {k : Nat} {S : Fin n → Tree}, r15APRExec G b k S → S = r15APRConfig G b k := by
  intro k S h
  induction h with
  | zero => rfl
  | @step k S S' _ hstep ih =>
    subst ih
    funext v
    obtain ⟨M, hM, c, hc⟩ := hstep v
    have hM' : M = fun w => r15APRMsg w.val v.val (r15APRKnowList G b k w) := by
      funext w
      obtain ⟨c1, h1⟩ := hM w
      obtain ⟨N, h2, _⟩ := r15APRRound_send G b k w v
      exact (h1.det h2).1
    subst hM'
    obtain ⟨N, h3, _⟩ := r15APRRound_peer G b k v
    exact (hc.det h3).1

/-- Such an executed schedule exists for every number of rounds. -/
theorem r15APRExec_exists {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    ∀ k, r15APRExec G b k (r15APRConfig G b k)
  | 0 => .zero
  | k + 1 => .step (r15APRExec_exists G b k) (fun v =>
      ⟨fun w => r15APRMsg w.val v.val (r15APRKnowList G b k w),
        fun w => by
          obtain ⟨N, h, _⟩ := r15APRRound_send G b k w v
          exact ⟨_, h⟩,
        by
          obtain ⟨N, h, _⟩ := r15APRRound_peer G b k v
          exact ⟨_, h⟩⟩)

/-! ## After `n - 1` rounds -/

/-- A peer holds exactly the records of its own component's edges. -/
theorem r15APRConfig_component {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (e : Fin m) :
    (∃ r ∈ r15APRKnowList G b (n - 1) v, r.key = e.val) ↔ Nonempty (r15AffineWalk G v (G.src e)) :=
  (r15APRKnowList_holds G b (n - 1) v e).trans (r15APKnow_component G v e)

/-- Connected peers hold IDENTICAL record lists (their states differ only in
their own address). -/
theorem r15APRConfig_agree {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    {u v : Fin n} (p : r15AffineWalk G u v) :
    r15APRKnowList G b (n - 1) u = r15APRKnowList G b (n - 1) v := by
  show r15APRHeld (r15APRInstRec G b) (r15APRLift (r15APKnow G (n - 1) u)) 0 m =
    r15APRHeld (r15APRInstRec G b) (r15APRLift (r15APKnow G (n - 1) v)) 0 m
  apply r15APRHeld_congr
  intro j
  by_cases h : j < m
  · simp only [r15APRLift, dite_eq_left h]
    exact r15APKnow_agree G p ⟨j, h⟩
  · simp only [r15APRLift, dite_eq_right h]

/-! ## The compiled finite schedule on the SAME instance, and extraction

Instantiates the generic compiled scheduler of `GatAffinePushRecordSched`
(central executed scheduler; network delivery F14; peer-local F9/F10) with
this instance's records and the abstract flooding knowledge. Peer `w`'s
round-`k` knowledge is `r15APRSenderPred G k w`, which on actual peers is the
lifted `r15APKnow` mask (`r15APRSenderPred_val`). The inbox table is the
topology-derived `r15APRInbox` (an input to the scheduler). -/

/-- Inbox table by numeric address; empty outside the peer range. -/
def r15APRSchedIns {n m : Nat} (G : r15AffineGraph n m) (v : Nat) : List Nat :=
  if h : v < n then (r15APRInbox G ⟨v, h⟩).map Fin.val else []

theorem r15APRSchedIns_lt {n m : Nat} (G : r15AffineGraph n m) :
    ∀ v, ∀ w ∈ r15APRSchedIns G v, w < n := by
  intro v w hw
  unfold r15APRSchedIns at hw
  split at hw
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hw
    exact a.isLt
  · simp at hw

/-- The abstract one-round recursion, in the scheduler's numeric indexing. -/
theorem r15APRSenderPred_rec {n m : Nat} (G : r15AffineGraph n m) :
    ∀ k v j, r15APRSenderPred G (k + 1) v j =
      (r15APRSenderPred G k v j ||
        (r15APRSchedIns G v).any (fun w => r15APRSenderPred G k w j)) := by
  intro k v j
  by_cases hv : v < n
  · have e1 : r15APRSenderPred G (k + 1) v = r15APRLift (r15APKnow G (k + 1) ⟨v, hv⟩) := by
      simp [r15APRSenderPred, hv]
    have e2 : r15APRSenderPred G k v = r15APRLift (r15APKnow G k ⟨v, hv⟩) := by
      simp [r15APRSenderPred, hv]
    have e3 : r15APRSchedIns G v = (r15APRInbox G ⟨v, hv⟩).map Fin.val := by
      simp [r15APRSchedIns, hv]
    rw [e1, e2, e3, r15APRAny_sender G k j]
    exact r15APRLift_succ G k ⟨v, hv⟩ j
  · simp [r15APRSenderPred, r15APRSchedIns, hv]

/-- Snapshot entries are exactly the configurations `r15APRConfig`. -/
theorem r15APRSnap_entry {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (k : Nat) (w : Fin n) :
    r15APRState w.val (r15APRHeld (r15APRInstRec G b) (r15APRSenderPred G k w.val) 0 m) =
      r15APRConfig G b k w := by
  rw [r15APRSenderPred_val]
  rfl

/-- A uniform per-message allowance for the whole instance. -/
def r15APRSchedX (n m : Nat) : Nat :=
  3000 * n + 10000 * (1 + m * (m + 2 * n + 8)) + 8000

theorem r15APRSchedX_ok {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    3000 * n + 10000 * Tree.size (r15APRList
      (r15APRHeld (r15APRInstRec G b) (fun _ => true) 0 m)) + 8000 ≤ r15APRSchedX n m := by
  have hS := r15APRHeld_full_size (r15APRInstRec G b) m (m + 2 * n + 8)
    (fun k hk => r15APRInstRec_size G b k hk) m 0 (by omega)
  unfold r15APRSchedX
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 10000 hS) _) 8000

/-- **The fixed compiled finite schedule on this instance.** One EvalC run of the
compiled scheduler, from the incident-record snapshot (round 0), performs `K`
synchronous rounds of actual sender/delivery/receiver executions and returns
the round-`K` snapshot with the full per-peer, per-round status history. -/
theorem r15APRGossipSched_evalC {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (K : Nat) :
    ∃ N, Tree.EvalC r15APRScheduler
      (.fork (Tree.num K) (.fork (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G 0))
        (r15APRInboxes (r15APRSchedIns G) 0 n)))
      (.fork (r15APRSnap (r15APRInstRec G b) m n (r15APRSenderPred G (0 + K)))
        (r15APRTList (List.replicate K (r15APRLogs (r15APRSchedIns G) 0 n)))) (N + 18) ∧
      N ≤ r15APRSchedB (fun k => r15APRAllB (r15APRRoundB (r15APRInstRec G b) m n
        (r15APRSchedX n m) (r15APRSenderPred G k) (r15APRSchedIns G)) 0 n) 0 K :=
  r15APRScheduler_evalC (r15APRInstRec G b) (r15APRInstRec_key G b) n m
    (r15APRSenderPred G) (r15APRSchedIns G) (r15APRSchedIns_lt G)
    (r15APRSenderPred_rec G) (r15APRSchedX n m) (r15APRSchedX_ok G b) K

/-- Held lists of all keys, mapped, as `List.ofFn`. -/
theorem r15APRHeld_true_map (f : Nat → r15APRRec) (g : r15APRRec → Tree) :
    ∀ (c lo : Nat), (r15APRHeld f (fun _ => true) lo c).map g =
      List.ofFn (fun i : Fin c => g (f (lo + i.val)))
  | 0, _ => List.ofFn_zero.symm
  | c + 1, lo => by
    have e : r15APRHeld f (fun _ => true) lo (c + 1) =
        f lo :: r15APRHeld f (fun _ => true) (lo + 1) c := by simp [r15APRHeld]
    rw [e, List.map_cons, r15APRHeld_true_map f g c (lo + 1), List.ofFn_succ, List.cons.injEq]
    refine ⟨by simp, congrArg List.ofFn (funext fun i => ?_)⟩
    simp only [Fin.val_succ]
    exact congrArg g (congrArg f (by omega))

theorem r15APRHeld_true_length (f : Nat → r15APRRec) :
    ∀ (c lo : Nat), (r15APRHeld f (fun _ => true) lo c).length = c
  | 0, _ => rfl
  | c + 1, lo => by
    have e : r15APRHeld f (fun _ => true) lo (c + 1) =
        f lo :: r15APRHeld f (fun _ => true) (lo + 1) c := by simp [r15APRHeld]
    rw [e, List.length_cons, r15APRHeld_true_length f c (lo + 1)]

/-- The instance in solver format: `fork ⌜n⌝ edges`, edges in index order, each
`fork ⌜src⌝ (fork ⌜dst⌝ bit)`. This is the same expression as the old core's
`r15APInstance G b` after unfolding its list and edge-code definitions; a
byte-equality lemma importing that (reviewed-pending) module is a separately
gated follow-up. -/
def r15APRInstanceTree {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) : Tree :=
  .fork (Tree.num n) (r15APRTList (List.ofFn (fun e : Fin m =>
    Tree.fork (Tree.num (G.src e).val) (Tree.fork (Tree.num (G.dst e).val) (gtBool (b e))))))

theorem r15APRInstRec_contents {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m) :
    (r15APRHeld (r15APRInstRec G b) (fun _ => true) 0 m).map r15APRContent =
      List.ofFn (fun e : Fin m =>
        Tree.fork (Tree.num (G.src e).val) (Tree.fork (Tree.num (G.dst e).val) (gtBool (b e)))) := by
  rw [r15APRHeld_true_map]
  refine congrArg List.ofFn (funext fun e => ?_)
  rw [Nat.zero_add, r15APRInstRec_edge]
  rfl

/-- **Same-instance extraction.** If peer `v` is connected to every edge, then
after `n - 1` rounds the compiled extractor applied to its actual state returns
exactly this instance in solver format. -/
theorem r15APRGossip_extract {n m : Nat} (G : r15AffineGraph n m) (b : r15AffineOffset m)
    (v : Fin n) (hconn : ∀ e : Fin m, Nonempty (r15AffineWalk G v (G.src e))) :
    ∃ N, Tree.EvalC r15APRExtractor (.fork (Tree.num n) (r15APRConfig G b (n - 1) v))
      (r15APRInstanceTree G b) (N + 18) ∧ N ≤ 2000 * (m + 1) + 2000 := by
  have hp : ∀ k, k < m → r15APRLift (r15APKnow G (n - 1) v) k = true := by
    intro k hk
    simp only [r15APRLift, dite_eq_left hk]
    exact (r15APKnow_component G v ⟨k, hk⟩).2 (hconn ⟨k, hk⟩)
  obtain ⟨j, N, h, hN⟩ := r15APRExtract_full r15APRSQ r15APRSQ_hyp' (r15APRInstRec G b)
    n v.val m (r15APRLift (r15APKnow G (n - 1) v)) hp
  rw [r15APRInstRec_contents] at h
  rw [r15APRHeld_true_length] at hN
  exact ⟨N, gcEntry_sim r15APRSQ_hyp'.extract h, hN⟩

end Gat
end TreeCalculus
