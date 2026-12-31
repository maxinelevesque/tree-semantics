/-
UNCOMPILED N2 push-wave draft (roadmap E continuation): per-receive status
history and an executed delivery program. No local Lean/lake was run; no
remote check. Outside the granted `GatAffinePushRecord` target; imports only
`GatAffinePushRecord` (itself on accepted imports only).

Four first-order functions are appended after F4–F11 (indices 12–15):
* F12 `recvLog`: on `fork st msgs`, the executed receiver F10 on each message
  in order, returning `fork finalState statuses`; the status of EVERY receive
  (0 unaddressed, 1 merged, 2 rejected, 3 conflict) is retained in order;
* F13 `nth`: list lookup by unary index (`stem x` or `leaf`);
* F14 `deliver`: on `fork (fork states ⌜v⌝) senders`, for each sender index
  `w` looks up `states[w]` and runs the executed sender F9 on it with
  destination `v`, returning the list of produced messages;
* F15 `round`: on `fork (fork states ⌜v⌝) senders`, looks up `states[v]`,
  delivers, and runs F12.

`states` is the snapshot list of ALL peer states of the previous round. The
delivery program is therefore the NETWORK's executed routing step, with
access to every snapshot state; it is not a peer. Peers' own functions (F9,
F10) still read only their own state and the message. The sender list is the
topology-derived inbox and is an input, not computed here.

Proved here (as source): exact status lists under composition
(`r15APRRecvLog_nil/_cons`), statuses all `1` on held-list rounds
(`r15APRRecvLog_held`), executed delivery (`r15APRDeliver_run`), and one
executed `round` run per peer (`r15APRRound_run`), each with a weight bound
from the same derivations; EvalC runs `N + 18` with `N` bounded (the bound is
not an exact count).

Not proved here: an executed computation of the inbox from the instance,
pricing of moving `states` between machines, asynchrony, authentication.
-/
import TreeCalculus.GatAffinePushRecord

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Functions 12–15 -/

/-- F12: on `fork st msgs`, `fork finalState statuses`. -/
def r15APRRecvLogF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) (.fork (.var 1) .leaf) .leaf
      (.case (.call 10 (.fork (.var 3) (.var 1))) .leaf .leaf
        (.case (.call 12 (.fork (.var 0) (.var 2))) .leaf .leaf
          (.fork (.var 1) (.fork (.var 3) (.var 0))))))

/-- F13: on `fork L i`, the `i`-th element as `stem x`, otherwise `leaf`. -/
def r15APRNthF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0)
      (.case (.var 1) .leaf .leaf (.stem (.var 1)))
      (.case (.var 2) .leaf .leaf (.call 13 (.fork (.var 0) (.var 2))))
      .leaf)

/-- F14: on `fork (fork states vT) senders`, the delivered messages. -/
def r15APRDeliverF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.case (.var 3) .leaf .leaf
        (.case (.call 13 (.fork (.var 1) (.var 3)))
          .leaf
          (.fork (.call 9 (.fork (.var 0) (.var 1))) (.call 14 (.fork (.var 6) (.var 3))))
          .leaf)))

/-- F15: on `fork (fork states vT) senders`, deliver to `v` and receive with history. -/
def r15APRRoundF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.call 13 (.fork (.var 1) (.var 0)))
        .leaf
        (.call 12 (.fork (.var 0) (.call 14 (.fork (.var 4) (.var 3)))))
        .leaf))

def r15APRLQ : List Tree.FO :=
  r15APRQ ++ [r15APRRecvLogF, r15APRNthF, r15APRDeliverF, r15APRRoundF]

def r15APRLProg : List Tree.FO := garProg ++ r15APRLQ

def r15APRNetRound : Tree := Tree.fxEntry r15APRLProg 15

structure r15APRLHyp (Q : List Tree.FO) : Prop where
  base : r15APRHyp Q
  recvLog : (garProg ++ Q)[12]? = some r15APRRecvLogF
  nth : (garProg ++ Q)[13]? = some r15APRNthF
  deliver : (garProg ++ Q)[14]? = some r15APRDeliverF
  round : (garProg ++ Q)[15]? = some r15APRRoundF

theorem r15APRLQ_hyp' : r15APRLHyp r15APRLQ :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ## Status history -/

theorem r15APRRecvLog_nil (Q : List Tree.FO) (st : Tree) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork st .leaf] r15APRRecvLogF (.fork st .leaf) k N ∧
      N ≤ 1000 :=
  r15APRLe (garCVF rfl (garCVL rfl (.fork (.var rfl) .leaf))) (by omega)

/-- One receive followed by the rest: its status is prepended to the history. -/
theorem r15APRRecvLog_cons (Q : List Tree.FO) (HL : r15APRLHyp Q)
    {st msg rest status st' stF logR : Tree} {k1 N1 k2 N2 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork st msg] r15APRRecvF (.fork status st') k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork st' rest] r15APRRecvLogF (.fork stF logR) k2 N2) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork st (.fork msg rest)] r15APRRecvLogF
      (.fork stF (.fork status logR)) k N ∧ N ≤ N1 + N2 + 4000 :=
  r15APRLe (garCVF rfl (garCVF rfl
    (garCCF h1 HL.base.recv (.fork (.var rfl) (.var rfl))
      (garCCF h2 HL.recvLog (.fork (.var rfl) (.var rfl))
        (.fork (.var rfl) (.fork (.var rfl) (.var rfl)))))))
    (by omega)

theorem r15APRArith_le1 {N X : Nat} (h : N ≤ 1000) : N ≤ (0 + 1) * X + 17000 * 1 := by
  rw [Nat.zero_add, Nat.one_mul, Nat.mul_one]
  exact Nat.le_trans h (Nat.le_trans (by decide : 1000 ≤ 17000) (Nat.le_add_left 17000 X))

theorem r15APRArith_foldStep4 {N1 a sq sp S X msz : Nat}
    (h1 : N1 ≤ a + 17000 * sq + 10000 * sp + 5000) (hS : sp ≤ S)
    (hX : a + 10000 * S + 8000 ≤ X) (hq : sq + 1 ≤ msz) :
    N1 + 4000 ≤ X + 17000 * msz := by
  omega

theorem r15APRArith_foldEnd4 {N N1 N2 P X msz r : Nat} (hN : N ≤ N1 + N2 + 4000)
    (hA : N1 + 4000 ≤ X + 17000 * msz) (h2 : N2 ≤ P + 17000 * r) :
    N ≤ P + X + 17000 * (msz + r + 1) := by
  have e : 17000 * (msz + r + 1) = 17000 * msz + 17000 * r + 17000 := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
  rw [e]
  calc N ≤ N1 + N2 + 4000 := hN
    _ = (N1 + 4000) + N2 := Nat.add_right_comm N1 N2 4000
    _ ≤ (X + 17000 * msz) + (P + 17000 * r) := Nat.add_le_add hA h2
    _ = (X + P) + (17000 * msz + 17000 * r) := Nat.add_add_add_comm _ _ _ _
    _ = P + X + (17000 * msz + 17000 * r) := by rw [Nat.add_comm X P]
    _ ≤ P + X + (17000 * msz + 17000 * r + 17000) :=
      Nat.add_le_add_left (Nat.le_add_right _ _) _

theorem r15APRArith_fold4 {N N1 N2 L X a sq sp S msz r : Nat}
    (hN : N ≤ N1 + N2 + 4000)
    (h1 : N1 ≤ a + 17000 * sq + 10000 * sp + 5000) (hS : sp ≤ S)
    (hX : a + 10000 * S + 8000 ≤ X)
    (h2 : N2 ≤ (L + 1) * X + 17000 * r)
    (hq : sq + 1 ≤ msz) :
    N ≤ (L + 1 + 1) * X + 17000 * (msz + r + 1) := by
  have hm : (L + 1 + 1) * X = (L + 1) * X + X := Nat.succ_mul (L + 1) X
  rw [hm]
  exact r15APRArith_foldEnd4 hN (r15APRArith_foldStep4 h1 hS hX hq) h2

/-- On held-list rounds every receive is a merge: the retained history is all `1`. -/
theorem r15APRRecvLog_held (Q : List Tree.FO) (HL : r15APRLHyp Q) (f : Nat → r15APRRec)
    (hf : ∀ k, (f k).key = k) (v c : Nat) (q : Nat → Nat → Bool) (X : Nat)
    (hX : 3000 * (v + 1) +
      10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X) :
    ∀ (ws : List Nat) (p p' : Nat → Bool),
      (∀ k, p' k = (p k || ws.any (fun w => q w k))) →
      ∃ k N, Tree.gcRunC (garProg ++ Q)
        [.fork (r15APRState v (r15APRHeld f p 0 c))
          (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c))))]
        r15APRRecvLogF
        (.fork (r15APRState v (r15APRHeld f p' 0 c))
          (r15APRTList (ws.map (fun _ => Tree.num 1)))) k N ∧
        N ≤ (ws.length + 1) * X +
          17000 * Tree.size (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c))))
  | [], p, p', hp' => by
    have e : r15APRHeld f p' 0 c = r15APRHeld f p 0 c :=
      r15APRHeld_congr f (fun k => by rw [hp' k]; simp) 0 c
    rw [e]
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_nil Q (r15APRState v (r15APRHeld f p 0 c))
    exact ⟨k, N, h, r15APRArith_le1 hN⟩
  | w :: ws, p, p', hp' => by
    obtain ⟨k1, N1, h1, hN1⟩ := r15APRRecv_accepted Q HL.base v (r15APRHeld f p 0 c) (Tree.num w)
      (r15APRHeld f (q w) 0 c) (r15APRHeld_sorted f hf (q w) c 0 0 (Nat.le_refl _))
    rw [r15APRMerge_held f hf p (q w) c 0] at h1
    obtain ⟨k2, N2, h2, hN2⟩ := r15APRRecvLog_held Q HL f hf v c q X hX ws
      (fun k => p k || q w k) p' (fun k => by rw [hp' k]; simp [List.any_cons, Bool.or_assoc])
    obtain ⟨k, N, h, hN⟩ := r15APRRecvLog_cons Q HL h1 h2
    exact ⟨k, N, h, r15APRArith_fold4 hN hN1 (r15APRHeld_size_le f p c 0) hX hN2
      (r15APRSize_msg_gt w v (r15APRHeld f (q w) 0 c))⟩

/-! ## Executed delivery -/

/-- Lookup mirror on tree lists. -/
def r15APRGetT : List Tree → Nat → Tree
  | [], _ => .leaf
  | t :: _, 0 => .stem t
  | _ :: ts, k + 1 => r15APRGetT ts k

theorem r15APRNth_run (Q : List Tree.FO) (HL : r15APRLHyp Q) :
    ∀ (k : Nat) (ts : List Tree), ∃ j N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRTList ts) (Tree.num k)] r15APRNthF (r15APRGetT ts k) j N ∧
      N ≤ 2000 * (k + 1)
  | 0, [] => r15APRLe (garCVF rfl (garCVL rfl (garCVL rfl .leaf))) (by omega)
  | 0, _ :: _ => r15APRLe (garCVF rfl (garCVL rfl (garCVF rfl (.stem (.var rfl))))) (by omega)
  | _ + 1, [] => r15APRLe (garCVF rfl (garCVS rfl (garCVL rfl .leaf))) (by omega)
  | k + 1, _ :: ts => by
    obtain ⟨j, N, hr, hN⟩ := r15APRNth_run Q HL k ts
    exact r15APRLe (garCVF rfl (garCVS rfl (garCVF rfl
      (.call (.fork (.var rfl) (.var rfl)) HL.nth hr)))) (by omega)

/-- The snapshot list `S lo, …, S (lo + c - 1)`. -/
def r15APRStates (S : Nat → Tree) : Nat → Nat → List Tree
  | _, 0 => []
  | lo, c + 1 => S lo :: r15APRStates S (lo + 1) c

theorem r15APRGetT_states (S : Nat → Tree) :
    ∀ (c lo k : Nat), k < c → r15APRGetT (r15APRStates S lo c) k = .stem (S (lo + k))
  | 0, _, _, h => absurd h (by omega)
  | _ + 1, lo, 0, _ => rfl
  | c + 1, lo, k + 1, h => by
    show r15APRGetT (r15APRStates S (lo + 1) c) k = _
    rw [r15APRGetT_states S c (lo + 1) k (by omega)]
    congr 2 <;> omega

/-- One delivered message followed by the rest. -/
theorem r15APRDeliver_cons (Q : List Tree.FO) (HL : r15APRLHyp Q)
    {states vT wT rest stw msg msgs : Tree} {k1 N1 k2 N2 k3 N3 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork states wT] r15APRNthF (.stem stw) k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork stw vT] r15APRSendF msg k2 N2)
    (h3 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) rest] r15APRDeliverF msgs k3 N3) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) (.fork wT rest)] r15APRDeliverF
      (.fork msg msgs) k N ∧ N ≤ N1 + N2 + N3 + 4000 :=
  r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl
    (garCCS h1 HL.nth (.fork (.var rfl) (.var rfl))
      (.fork (.call (.fork (.var rfl) (.var rfl)) HL.base.send h2)
        (.call (.fork (.var rfl) (.var rfl)) HL.deliver h3))))))
    (by omega)

theorem r15APRArith_deliverStep {N1 N2 n w : Nat} (h1 : N1 ≤ 2000 * (w + 1)) (hw : w < n)
    (h2 : N2 ≤ 2000) : N1 + N2 + 4000 ≤ 2000 * n + 8000 := by
  omega

theorem r15APRArith_deliverEnd {N N1 N2 N3 P K : Nat} (hN : N ≤ N1 + N2 + N3 + 4000)
    (hA : N1 + N2 + 4000 ≤ K) (h3 : N3 ≤ P + 1000) : N ≤ P + K + 1000 := by
  omega

theorem r15APRArith_deliver {N N1 N2 N3 L n w : Nat} (hN : N ≤ N1 + N2 + N3 + 4000)
    (h1 : N1 ≤ 2000 * (w + 1)) (hw : w < n) (h2 : N2 ≤ 2000)
    (h3 : N3 ≤ L * (2000 * n + 8000) + 1000) : N ≤ (L + 1) * (2000 * n + 8000) + 1000 := by
  have hm : (L + 1) * (2000 * n + 8000) = L * (2000 * n + 8000) + (2000 * n + 8000) :=
    Nat.succ_mul _ _
  rw [hm]
  exact r15APRArith_deliverEnd hN (r15APRArith_deliverStep h1 hw h2) h3

/-- **Executed delivery to `v`.** For each sender index `w < n` the program looks
up `w`'s snapshot state and runs the executed sender on it. -/
theorem r15APRDeliver_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (Rs : Nat → List r15APRRec)
    (n v : Nat) :
    ∀ ws : List Nat, (∀ w ∈ ws, w < n) →
      ∃ j N, Tree.gcRunC (garProg ++ Q)
        [.fork (.fork (r15APRTList (r15APRStates (fun w => r15APRState w (Rs w)) 0 n))
            (Tree.num v)) (r15APRTList (ws.map Tree.num))]
        r15APRDeliverF (r15APRTList (ws.map (fun w => r15APRMsg w v (Rs w)))) j N ∧
        N ≤ ws.length * (2000 * n + 8000) + 1000
  | [], _ => r15APRLe (garCVF rfl (garCVL rfl .leaf))
      (by simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]; omega)
  | w :: ws, hw => by
    have hwn : w < n := hw w (List.mem_cons_self ..)
    obtain ⟨j1, N1, h1, hN1⟩ := r15APRNth_run Q HL w
      (r15APRStates (fun w => r15APRState w (Rs w)) 0 n)
    rw [r15APRGetT_states _ n 0 w hwn, Nat.zero_add] at h1
    obtain ⟨j2, N2, h2, hN2⟩ := r15APRSend_state Q w v (Rs w)
    obtain ⟨j3, N3, h3, hN3⟩ := r15APRDeliver_run Q HL Rs n v ws
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    obtain ⟨j, N, h, hN⟩ := r15APRDeliver_cons Q HL h1 h2 h3
    exact ⟨j, N, h, r15APRArith_deliver hN hN1 hwn hN2 hN3⟩

/-! ## One executed network round for one peer -/

theorem r15APRRound_comp (Q : List Tree.FO) (HL : r15APRLHyp Q)
    {states vT senders stv msgs out : Tree} {k1 N1 k2 N2 k3 N3 : Nat}
    (h1 : Tree.gcRunC (garProg ++ Q) [.fork states vT] r15APRNthF (.stem stv) k1 N1)
    (h2 : Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) senders] r15APRDeliverF msgs k2 N2)
    (h3 : Tree.gcRunC (garProg ++ Q) [.fork stv msgs] r15APRRecvLogF out k3 N3) :
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork states vT) senders] r15APRRoundF out k N ∧
      N ≤ N1 + N2 + N3 + 2000 :=
  r15APRLe (garCVF rfl (garCVF rfl
    (garCCS h1 HL.nth (.fork (.var rfl) (.var rfl))
      (.call (.fork (.var rfl) (.call (.fork (.var rfl) (.var rfl)) HL.deliver h2))
        HL.recvLog h3))))
    (by omega)

theorem r15APRArith_round {N N1 N2 N3 A B C1 C2 : Nat} (hN : N ≤ N1 + N2 + N3 + 2000)
    (h1 : N1 ≤ A) (h2 : N2 ≤ B) (h3 : N3 ≤ C1 + C2) : N ≤ A + B + C1 + C2 + 2000 := by
  omega

/-- **Executed round at `v` with retained history.** From the snapshot of all
held-list states, the program looks up `v`'s own state, delivers the actual
sender outputs of its inbox `ws`, and receives them in order. -/
theorem r15APRRound_run (Q : List Tree.FO) (HL : r15APRLHyp Q) (f : Nat → r15APRRec)
    (hf : ∀ k, (f k).key = k) (n c v : Nat) (hv : v < n) (q : Nat → Nat → Bool) (X : Nat)
    (hX : 3000 * (v + 1) +
      10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X)
    (ws : List Nat) (hw : ∀ w ∈ ws, w < n) (p' : Nat → Bool)
    (hp' : ∀ k, p' k = (q v k || ws.any (fun w => q w k))) :
    ∃ j N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (r15APRTList (r15APRStates
          (fun w => r15APRState w (r15APRHeld f (q w) 0 c)) 0 n)) (Tree.num v))
        (r15APRTList (ws.map Tree.num))]
      r15APRRoundF
      (.fork (r15APRState v (r15APRHeld f p' 0 c)) (r15APRTList (ws.map (fun _ => Tree.num 1))))
      j N ∧
      N ≤ 2000 * (v + 1) + (ws.length * (2000 * n + 8000) + 1000) + (ws.length + 1) * X +
        17000 * Tree.size (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c)))) +
        2000 := by
  obtain ⟨j1, N1, h1, hN1⟩ := r15APRNth_run Q HL v
    (r15APRStates (fun w => r15APRState w (r15APRHeld f (q w) 0 c)) 0 n)
  rw [r15APRGetT_states _ n 0 v hv, Nat.zero_add] at h1
  obtain ⟨j2, N2, h2, hN2⟩ := r15APRDeliver_run Q HL (fun w => r15APRHeld f (q w) 0 c) n v ws hw
  obtain ⟨j3, N3, h3, hN3⟩ := r15APRRecvLog_held Q HL f hf v c q X hX ws (q v) p' hp'
  obtain ⟨j, N, h, hN⟩ := r15APRRound_comp Q HL h1 h2 h3
  exact ⟨j, N, h, r15APRArith_round hN hN1 hN2 hN3⟩

/-- The compiled round tree: one EvalC run `N + 18`, `N` bounded as above. -/
theorem r15APRNetRound_evalC (f : Nat → r15APRRec) (hf : ∀ k, (f k).key = k)
    (n c v : Nat) (hv : v < n) (q : Nat → Nat → Bool) (X : Nat)
    (hX : 3000 * (v + 1) +
      10000 * Tree.size (r15APRList (r15APRHeld f (fun _ => true) 0 c)) + 8000 ≤ X)
    (ws : List Nat) (hw : ∀ w ∈ ws, w < n) (p' : Nat → Bool)
    (hp' : ∀ k, p' k = (q v k || ws.any (fun w => q w k))) :
    ∃ N, Tree.EvalC r15APRNetRound
      (.fork (.fork (r15APRTList (r15APRStates
          (fun w => r15APRState w (r15APRHeld f (q w) 0 c)) 0 n)) (Tree.num v))
        (r15APRTList (ws.map Tree.num)))
      (.fork (r15APRState v (r15APRHeld f p' 0 c)) (r15APRTList (ws.map (fun _ => Tree.num 1))))
      (N + 18) ∧
      N ≤ 2000 * (v + 1) + (ws.length * (2000 * n + 8000) + 1000) + (ws.length + 1) * X +
        17000 * Tree.size (r15APRTList (ws.map (fun w => r15APRMsg w v (r15APRHeld f (q w) 0 c)))) +
        2000 := by
  obtain ⟨j, N, h, hN⟩ :=
    r15APRRound_run r15APRLQ r15APRLQ_hyp' f hf n c v hv q X hX ws hw p' hp'
  exact ⟨N, gcEntry_sim r15APRLQ_hyp'.round h, hN⟩

end Gat
end TreeCalculus
