/-
UNCOMPILED N2 push-wave draft (roadmap E): one fixed compiled finite schedule
of record rounds, with retained statuses, and extraction of a solver-format
instance from a peer's final records. No local Lean/lake was run; no remote
check. Imports only `GatAffinePushRecordLog` (→ `GatAffinePushRecord` →
accepted `GatArenaProg`). Second uncompiled layer above the Record target.

Functions 16–19, appended after F4–F15:
* F16 `allRound`: on `fork (fork states ⌜v₀⌝) inboxes`, runs F15 `round` for
  peers `v₀, v₀+1, …` (one inbox per peer) against the SAME snapshot
  `states`, returning `fork newStates statusLists`;
* F17 `schedule`: on `fork ⌜K⌝ (fork states inboxes)`, runs `allRound` K
  times, each round reading only the previous round's states, returning
  `fork finalStates history` (history: one status list per peer per round);
* F18 `strip`: drops record keys, giving `fork ⌜src⌝ (fork ⌜dst⌝ bit)` per
  record, which is exactly the old core's `r15APEdgeCode` shape;
* F19 `extract`: on `fork ⌜n⌝ (fork ⌜v⌝ R)`, returns `fork ⌜n⌝ (strip R)`.

Access. `allRound`/`schedule` are a CENTRAL executed scheduler: each round
they hold every peer's previous state and the fixed inbox table, and call the
delivery program F14 (network routing) and each peer's receiver F10. Peers'
own functions still read only their own state and the message. The inbox
table is an input (topology-derived), not computed from the instance. This is
an executed compiled schedule, not a distributed or asynchronous execution.

Proved here (as source), generically for any held-list knowledge family
`P k v` satisfying the one-round recursion: exact outputs of all four
functions; one counted run of `schedule` for K rounds with an explicit
recursive weight bound; all retained statuses are `1` on such inputs; the
extracted tree of a peer that holds all keys below `c`. EvalC runs are
`N + 18` with `N` BOUNDED (not an exact count).

Not proved here: the instantiation with the abstract Gossip masks (in the
RecordGossip layer, a separate next step); byte equality of the extracted
tree with the old core's `r15APInstance` (that core is targeted-compiled but
awaiting fresh review; the bridge is a separately gated follow-up); and
feeding the extracted tree to the old solver/realizer in one compiled run
(the two programs use different function-index layouts).
-/
import TreeCalculus.GatAffinePushRecordLog

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Functions 16–19 -/

/-- F16: on `fork (fork states vT) inboxes`, one round for consecutive peers. -/
def r15APRAllRoundF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.fork .leaf .leaf) .leaf
      (.case (.var 3) .leaf .leaf
        (.case (.call 15 (.fork (.var 5) (.var 3))) .leaf .leaf
          (.case (.call 16 (.fork (.fork (.var 3) (.stem (.var 2))) (.var 4))) .leaf .leaf
            (.fork (.fork (.var 3) (.var 1)) (.fork (.var 2) (.var 0)))))))

/-- F17: on `fork kT (fork states inboxes)`, `kT` synchronous rounds. -/
def r15APRScheduleF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 3)
        (.fork (.var 1) .leaf)
        (.case (.call 16 (.fork (.fork (.var 2) .leaf) (.var 1))) .leaf .leaf
          (.case (.call 17 (.fork (.var 2) (.fork (.var 1) (.var 3)))) .leaf .leaf
            (.fork (.var 1) (.fork (.var 2) (.var 0)))))
        .leaf))

/-- F18: drop the key of every record. -/
def r15APRStripF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.fork (.var 0) (.call 18 (.var 2))))

/-- F19: on `fork nT (fork vT R)`, the instance-format tree `fork nT (strip R)`. -/
def r15APRExtractF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (.var 3) (.call 18 (.var 0))))

def r15APRSQ : List Tree.FO :=
  r15APRLQ ++ [r15APRAllRoundF, r15APRScheduleF, r15APRStripF, r15APRExtractF]

def r15APRSProg : List Tree.FO := garProg ++ r15APRSQ

def r15APRScheduler : Tree := Tree.fxEntry r15APRSProg 17
def r15APRExtractor : Tree := Tree.fxEntry r15APRSProg 19

structure r15APRSHyp (Q : List Tree.FO) : Prop where
  base : r15APRLHyp Q
  allRound : (garProg ++ Q)[16]? = some r15APRAllRoundF
  sched : (garProg ++ Q)[17]? = some r15APRScheduleF
  strip : (garProg ++ Q)[18]? = some r15APRStripF
  extract : (garProg ++ Q)[19]? = some r15APRExtractF

theorem r15APRSQ_hyp' : r15APRSHyp r15APRSQ :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ## Stripping keys and extracting the instance-format tree -/

theorem r15APRStrip_run (Q : List Tree.FO) (HS : r15APRSHyp Q) :
    ∀ L : List r15APRRec, ∃ k N, Tree.gcRunC (garProg ++ Q) [r15APRList L] r15APRStripF
      (r15APRTList (L.map r15APRContent)) k N ∧ N ≤ 2000 * (L.length + 1)
  | [] => r15APRLe (garCVL rfl .leaf) (by omega)
  | a :: L => by
    obtain ⟨k, N, h, hN⟩ := r15APRStrip_run Q HS L
    exact r15APRLe (garCVF rfl (garCVF rfl
      (.fork (.var rfl) (.call (.var rfl) HS.strip h))))
      (by show _ ≤ 2000 * (L.length + 1 + 1); omega)

theorem r15APRExtract_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (n v : Nat)
    (L : List r15APRRec) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (Tree.num n) (r15APRState v L)] r15APRExtractF
      (.fork (Tree.num n) (r15APRTList (L.map r15APRContent))) k N ∧
      N ≤ 2000 * (L.length + 1) + 2000 := by
  obtain ⟨k, N, h, hN⟩ := r15APRStrip_run Q HS L
  exact r15APRLe (garCVF rfl (garCVF rfl
    (.fork (.var rfl) (.call (.var rfl) HS.strip h)))) (by omega)

/-- Range-restricted congruence of held lists. -/
theorem r15APRHeld_congr_lt (f : Nat → r15APRRec) (p p' : Nat → Bool) :
    ∀ (c lo : Nat), (∀ k, lo ≤ k → k < lo + c → p k = p' k) →
      r15APRHeld f p lo c = r15APRHeld f p' lo c
  | 0, _, _ => rfl
  | c + 1, lo, h => by
    have ih := r15APRHeld_congr_lt f p p' c (lo + 1)
      (fun k h1 h2 => h k (by omega) (by omega))
    have e := h lo (Nat.le_refl _) (by omega)
    simp only [r15APRHeld, e, ih]

/-- **A peer holding every key below `c` yields the full instance-format tree.** -/
theorem r15APRExtract_full (Q : List Tree.FO) (HS : r15APRSHyp Q) (f : Nat → r15APRRec)
    (n v c : Nat) (p : Nat → Bool) (hp : ∀ k, k < c → p k = true) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num n) (r15APRState v (r15APRHeld f p 0 c))] r15APRExtractF
      (.fork (Tree.num n)
        (r15APRTList ((r15APRHeld f (fun _ => true) 0 c).map r15APRContent))) k N ∧
      N ≤ 2000 * ((r15APRHeld f (fun _ => true) 0 c).length + 1) + 2000 := by
  have e : r15APRHeld f p 0 c = r15APRHeld f (fun _ => true) 0 c :=
    r15APRHeld_congr_lt f p (fun _ => true) c 0 (fun k _ h2 => hp k (by omega))
  rw [e]
  exact r15APRExtract_run Q HS n v _

/-! ## Snapshot and inbox tables -/

/-- Snapshot of peer states `0 … n-1` for knowledge `P`. -/
def r15APRSnap (f : Nat → r15APRRec) (c n : Nat) (P : Nat → Nat → Bool) : Tree :=
  r15APRTList (r15APRStates (fun w => r15APRState w (r15APRHeld f (P w) 0 c)) 0 n)

/-- Inbox table for peers `v₀ … v₀+cnt-1`. -/
def r15APRInboxes (ins : Nat → List Nat) (v0 cnt : Nat) : Tree :=
  r15APRTList (r15APRStates (fun v => r15APRTList ((ins v).map Tree.num)) v0 cnt)

/-- Status table after one round on held lists: every receive is a merge. -/
def r15APRLogs (ins : Nat → List Nat) (v0 cnt : Nat) : Tree :=
  r15APRTList (r15APRStates (fun v => r15APRTList ((ins v).map (fun _ => Tree.num 1))) v0 cnt)

/-- The per-peer round bound of `r15APRRound_run`. -/
def r15APRRoundB (f : Nat → r15APRRec) (c n X : Nat) (P : Nat → Nat → Bool)
    (ins : Nat → List Nat) (v : Nat) : Nat :=
  2000 * (v + 1) + ((ins v).length * (2000 * n + 8000) + 1000) + ((ins v).length + 1) * X +
    17000 * Tree.size (r15APRTList ((ins v).map (fun w => r15APRMsg w v (r15APRHeld f (P w) 0 c)))) +
    2000

def r15APRAllB (B : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 1000
  | v0, cnt + 1 => B v0 + r15APRAllB B (v0 + 1) cnt + 4000

def r15APRSchedB (A : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 2000
  | k0, K + 1 => A k0 + r15APRSchedB A (k0 + 1) K + 4000

/-! ## One round for all peers -/

theorem r15APRAllRound_nil (Q : List Tree.FO) (sv : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork sv .leaf] r15APRAllRoundF
      (.fork .leaf .leaf) k N ∧ N ≤ 1000 :=
  r15APRLe (garCVF rfl (garCVL rfl (.fork .leaf .leaf))) (by omega)

theorem r15APRAllRound_cons (Q : List Tree.FO) (HS : r15APRSHyp Q)
    {states vT senders rest st' lg sts lgs : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) senders] r15APRRoundF
      (.fork st' lg) k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states (.stem vT)) rest] r15APRAllRoundF
      (.fork sts lgs) k2 N2) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) (.fork senders rest)]
      r15APRAllRoundF (.fork (.fork st' sts) (.fork lg lgs)) k N ∧ N ≤ N1 + N2 + 4000 :=
  r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCF h1 HS.base.round (.fork (.var rfl) (.var rfl))
      (garCCF h2 HS.allRound (.fork (.fork (.var rfl) (.stem (.var rfl))) (.var rfl))
        (.fork (.fork (.var rfl) (.var rfl)) (.fork (.var rfl) (.var rfl))))))))
    (by omega)

theorem r15APRArith_le3 {N N1 N2 A B : Nat} (hN : N ≤ N1 + N2 + 4000) (h1 : N1 ≤ A)
    (h2 : N2 ≤ B) : N ≤ A + B + 4000 :=
  Nat.le_trans hN (Nat.add_le_add_right (Nat.add_le_add h1 h2) 4000)

/-- **One executed synchronous round for peers `v₀ … v₀+cnt-1`**, all reading
the same snapshot `r15APRSnap … P`. -/
theorem r15APRAllRound_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (f : Nat → r15APRRec)
    (hf : ∀ k, (f k).key = k) (n c : Nat) (P P' : Nat → Nat → Bool) (ins : Nat → List Nat)
    (hins : ∀ v, ∀ w ∈ ins v, w < n)
    (hP' : ∀ v j, P' v j = (P v j || (ins v).any (fun w => P w j))) (X : Nat)
    (hX : 3000 * n + 10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X) :
    ∀ (cnt v0 : Nat), v0 + cnt ≤ n →
      ∃ k N, Tree.gcRunC (garProg ++ Q)
        [.fork (.fork (r15APRSnap f c n P) (Tree.num v0)) (r15APRInboxes ins v0 cnt)]
        r15APRAllRoundF
        (.fork (r15APRTList (r15APRStates (fun v => r15APRState v (r15APRHeld f (P' v) 0 c)) v0 cnt))
          (r15APRLogs ins v0 cnt)) k N ∧
        N ≤ r15APRAllB (r15APRRoundB f c n X P ins) v0 cnt
  | 0, v0, _ => r15APRAllRound_nil Q _
  | cnt + 1, v0, hv => by
    have hv0 : v0 < n := by omega
    have h3 : 3000 * (v0 + 1) ≤ 3000 * n := Nat.mul_le_mul_left 3000 (Nat.succ_le_of_lt hv0)
    have hXv : 3000 * (v0 + 1) +
        10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h3 _) _) hX
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRound_run Q HS.base f hf n c v0 hv0 P X hXv (ins v0)
      (hins v0) (P' v0) (hP' v0)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRAllRound_run Q HS f hf n c P P' ins hins hP' X hX cnt
      (v0 + 1) (by omega)
    obtain ⟨k, N, h, hN⟩ := r15APRAllRound_cons Q HS h1 h2
    exact ⟨k, N, h, r15APRArith_le3 hN hN1 hN2⟩

/-! ## The fixed finite schedule -/

theorem r15APRSched_zero (Q : List Tree.FO) (states inboxes : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork .leaf (.fork states inboxes)] r15APRScheduleF
      (.fork states .leaf) k N ∧ N ≤ 2000 :=
  r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.fork (.var rfl) .leaf)))) (by omega)

theorem r15APRSched_succ (Q : List Tree.FO) (HS : r15APRSHyp Q)
    {states inboxes sts lgs fin hist kT : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states .leaf) inboxes] r15APRAllRoundF
      (.fork sts lgs) k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork kT (.fork sts inboxes)] r15APRScheduleF
      (.fork fin hist) k2 N2) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.stem kT) (.fork states inboxes)] r15APRScheduleF
      (.fork fin (.fork lgs hist)) k N ∧ N ≤ N1 + N2 + 4000 :=
  r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl
    (garCCF h1 HS.allRound (.fork (.fork (.var rfl) .leaf) (.var rfl))
      (garCCF h2 HS.sched (.fork (.var rfl) (.fork (.var rfl) (.var rfl)))
        (.fork (.var rfl) (.fork (.var rfl) (.var rfl))))))))
    (by omega)

/-- **The fixed compiled finite schedule.** For any knowledge family `Pk`
satisfying the one-round recursion over the fixed inbox table, one counted run
of F17 from round `k₀`'s snapshot performs `K` synchronous rounds (each
reading only the previous round's states) and returns round `k₀ + K`'s
snapshot together with the retained history: every receive's status, per
peer, per round (all `1` here). -/
theorem r15APRSched_run (Q : List Tree.FO) (HS : r15APRSHyp Q) (f : Nat → r15APRRec)
    (hf : ∀ k, (f k).key = k) (n c : Nat) (Pk : Nat → Nat → Nat → Bool)
    (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n)
    (hrec : ∀ k v j, Pk (k + 1) v j = (Pk k v j || (ins v).any (fun w => Pk k w j))) (X : Nat)
    (hX : 3000 * n + 10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X) :
    ∀ (K k0 : Nat), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (Tree.num K) (.fork (r15APRSnap f c n (Pk k0)) (r15APRInboxes ins 0 n))]
      r15APRScheduleF
      (.fork (r15APRSnap f c n (Pk (k0 + K)))
        (r15APRTList (List.replicate K (r15APRLogs ins 0 n)))) k N ∧
      N ≤ r15APRSchedB (fun k => r15APRAllB (r15APRRoundB f c n X (Pk k) ins) 0 n) k0 K
  | 0, k0 => r15APRSched_zero Q _ _
  | K + 1, k0 => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRAllRound_run Q HS f hf n c (Pk k0) (Pk (k0 + 1)) ins hins
      (fun v j => hrec k0 v j) X hX n 0 (by omega)
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRSched_run Q HS f hf n c Pk ins hins hrec X hX K (k0 + 1)
    have e : k0 + 1 + K = k0 + (K + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 K]
    rw [e] at h2
    obtain ⟨k, N, h, hN⟩ := r15APRSched_succ Q HS h1 h2
    exact ⟨k, N, h, r15APRArith_le3 hN hN1 hN2⟩

/-- The compiled scheduler tree: one EvalC run `N + 18`, `N` bounded. -/
theorem r15APRScheduler_evalC (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k) (n c : Nat)
    (Pk : Nat → Nat → Nat → Bool) (ins : Nat → List Nat) (hins : ∀ v, ∀ w ∈ ins v, w < n)
    (hrec : ∀ k v j, Pk (k + 1) v j = (Pk k v j || (ins v).any (fun w => Pk k w j))) (X : Nat)
    (hX : 3000 * n + 10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X)
    (K : Nat) :
    ∃ N, Tree.EvalC r15APRScheduler
      (.fork (Tree.num K) (.fork (r15APRSnap f c n (Pk 0)) (r15APRInboxes ins 0 n)))
      (.fork (r15APRSnap f c n (Pk (0 + K)))
        (r15APRTList (List.replicate K (r15APRLogs ins 0 n)))) (N + 18) ∧
      N ≤ r15APRSchedB (fun k => r15APRAllB (r15APRRoundB f c n X (Pk k) ins) 0 n) 0 K := by
  obtain ⟨k, N, h, hN⟩ := r15APRSched_run r15APRSQ r15APRSQ_hyp' f hf n c Pk ins hins hrec X hX K 0
  exact ⟨N, gcEntry_sim r15APRSQ_hyp'.sched h, hN⟩

end Gat
end TreeCalculus
