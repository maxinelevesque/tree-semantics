/-
One encoded one-hop message. A peer's local state is `fork ⌜v⌝ mask`, where
`mask` is a serialized list of `m` Booleans (records it holds, by edge index).
A message is `fork (fork ⌜u⌝ ⌜dest⌝) mask_u`. F39 `recv` runs with ONLY the
receiver's state and the message (no instance, no other peer): if `dest = v`
(compiled equality) it merges by F38 `or` (pointwise disjunction, executed),
otherwise it keeps its state. Serialized size of a message:
`(u+1) + (dest+1) + size(mask) + 2`, with `size(mask) ≤ 3m+1`.

Correspondence to `GatAffinePushGossip`: one addressed receive from `u`
realizes exactly `fun e => K v e || K u e`. NOT proved here: that a fixed
schedule of such receives over all incident edges equals `r15APKnow (k+1) v`,
the executed sender side, and per-message rule-count bounds.
-/
import TreeCalculus.GatAffinePushUpdate
import TreeCalculus.GatAffinePushGossip

namespace TreeCalculus
namespace Gat

def r15APOrF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.fork (.case (.var 3) (.var 1) (.stem .leaf) .leaf) (.call 38 (.fork (.var 2) (.var 0))))))

def r15APRecvF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.var 1) .leaf .leaf
          (.case (.call 0 (.fork (.var 0) (.var 5))) (.var 4)
            (.call 38 (.fork (.var 5) (.var 3))) .leaf))))

def r15APMsgQ : List Tree.FO := r15APUpdQ ++ [r15APOrF, r15APRecvF]
def r15APMsgProg : List Tree.FO := garProg ++ r15APMsgQ
def r15APReceiver : Tree := Tree.fxEntry r15APMsgProg 39

def r15APMask (l : List Bool) : Tree := r15APList (l.map gtBool)

theorem r15APOr_run (Q : List Tree.FO) (h38 : (garProg ++ Q)[38]? = some r15APOrF) :
    ∀ l1 l2 : List Bool, l1.length = l2.length →
    ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (r15APMask l1) (r15APMask l2)] r15APOrF
      (r15APMask (List.zipWith (· || ·) l1 l2)) k N
  | [], [], _ => r15APEx (garCVF rfl (garCVL rfl .leaf))
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by simp)
  | a :: l1, c :: l2, h => by
    obtain ⟨k, N, hr⟩ := r15APOr_run Q h38 l1 l2 (by simpa using h)
    cases a with
    | false =>
      exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (garCVL rfl (.var rfl)) (.call (.fork (.var rfl) (.var rfl)) h38 hr)))))
    | true =>
      exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
        (.fork (garCVS rfl (.stem .leaf)) (.call (.fork (.var rfl) (.var rfl)) h38 hr)))))

/-- Receiver-local execution of one addressed message. -/
theorem r15APRecv_run (Q : List Tree.FO) (h38 : (garProg ++ Q)[38]? = some r15APOrF)
    (_h39 : (garProg ++ Q)[39]? = some r15APRecvF) (v u dest : Nat) (mine msg : List Bool)
    (hl : mine.length = msg.length) :
    ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (.fork (Tree.num v) (r15APMask mine))
        (.fork (.fork (Tree.num u) (Tree.num dest)) (r15APMask msg))] r15APRecvF
      (if dest = v then r15APMask (List.zipWith (· || ·) mine msg) else r15APMask mine) k N := by
  obtain ⟨k1, N1, h1, _, _⟩ := r15APEq_run Q (Tree.num dest) (Tree.num v)
  by_cases hd : dest = v
  · subst hd
    rw [decide_eq_true rfl] at h1
    obtain ⟨k2, N2, h2⟩ := r15APOr_run Q h38 mine msg hl
    rw [ite_eq_left rfl]
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h1 rfl (.fork (.var rfl) (.var rfl)) (.call (.fork (.var rfl) (.var rfl)) h38 h2))))))
  · have hne : Tree.num dest ≠ Tree.num v := fun h => hd (r15APNum_inj _ _ h)
    rw [decide_eq_false hne] at h1
    rw [ite_eq_right hd]
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCL h1 rfl (.fork (.var rfl) (.var rfl)) (.var rfl))))))

/-- Exact one-message correspondence with the abstract knowledge masks. -/
theorem r15APRecv_gossip {n m : Nat} (G : r15AffineGraph n m) (k : Nat) (v u : Fin n) :
    List.zipWith (· || ·) (List.ofFn (r15APKnow G k v)) (List.ofFn (r15APKnow G k u)) =
      List.ofFn (fun e => r15APKnow G k v e || r15APKnow G k u e) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < m <;> simp [hi]

end Gat
end TreeCalculus
