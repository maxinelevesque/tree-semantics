/-
A checked entry point for one-hop messages. Keep F39 unchanged as the
equal-width primitive. F40 traverses the two spines. F41 rejects mismatched
widths before F39 can discard a suffix. Both outcomes carry a reusable state.
The tag means width accepted, not delivery or sender authentication.
-/
import TreeCalculus.GatAffinePushMsg

set_option autoImplicit false
namespace TreeCalculus.Gat

def r15APWidthF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1)
      (.case (.var 0) (.stem .leaf) .leaf .leaf) .leaf
      (.case (.var 2) .leaf .leaf (.call 40 (.fork (.var 2) (.var 0)))))

def r15APGuardMsgF : Tree.FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 1) .leaf .leaf
      (.case (.var 2) .leaf .leaf
        (.case (.call 40 (.fork (.var 2) (.var 0)))
          (.fork .leaf (.var 5))
          (.fork (.stem .leaf) (.fork (.var 4) (.call 39 (.var 7))))
          .leaf)))

def r15APGuardMsgQ := r15APMsgQ ++ [r15APWidthF, r15APGuardMsgF]
def r15APGuardMsgProg := garProg ++ r15APGuardMsgQ
def r15APGuardedReceiver := Tree.fxEntry r15APGuardMsgProg 41
def r15APLocal (v : Nat) (mine : List Bool) := Tree.fork (Tree.num v) (r15APMask mine)
def r15APMail (u dest : Nat) (msg : List Bool) :=
  Tree.fork (.fork (Tree.num u) (Tree.num dest)) (r15APMask msg)

theorem r15APWidth_run : ∀ (xs ys : List Bool),
    ∃ k n, Tree.gcRunC r15APGuardMsgProg [.fork (r15APMask xs) (r15APMask ys)]
      r15APWidthF (if xs.length = ys.length then .stem .leaf else .leaf) k n
  | [], [] => r15APEx (garCVF rfl (garCVL rfl (garCVL rfl (.stem .leaf))))
  | [], _ :: _ => r15APEx (garCVF rfl (garCVL rfl (garCVF rfl .leaf)))
  | _ :: _, [] => r15APEx (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
  | _ :: xs, _ :: ys => by
    obtain ⟨_, _, h⟩ := r15APWidth_run xs ys
    simp only [List.length_cons, Nat.succ.injEq]
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
      (.call (.fork (.var rfl) (.var rfl)) rfl h))))

def r15APAfterMail (v dest : Nat) (xs ys : List Bool) :=
  if xs.length = ys.length ∧ dest = v then List.zipWith (· || ·) xs ys else xs

theorem r15APGuarded_run (v u dest : Nat) (xs ys : List Bool) :
    let I := Tree.fork (r15APLocal v xs) (r15APMail u dest ys)
    let O := Tree.fork (if xs.length = ys.length then .stem .leaf else .leaf)
      (r15APLocal v (r15APAfterMail v dest xs ys))
    ∃ n, Tree.EvalC r15APGuardedReceiver I O n := by
  intro I O
  obtain ⟨_, _, hw⟩ := r15APWidth_run xs ys
  suffices ∃ k n, Tree.gcRunC r15APGuardMsgProg [I] r15APGuardMsgF O k n by
    obtain ⟨_, _, hr⟩ := this
    exact ⟨_, gcEntry_sim (show r15APGuardMsgProg[41]? = some r15APGuardMsgF from rfl) hr⟩
  dsimp only [O, r15APAfterMail]
  by_cases he : xs.length = ys.length
  · rw [ite_eq_left he] at hw
    simp only [he, ite_true, true_and]
    obtain ⟨_, _, hr⟩ := r15APRecv_run r15APGuardMsgQ rfl rfl v u dest xs ys he
    have eq : (if dest = v then r15APMask (List.zipWith (· || ·) xs ys) else r15APMask xs) =
        r15APMask (if dest = v then List.zipWith (· || ·) xs ys else xs) := by split <;> rfl
    rw [eq] at hr
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS hw rfl (.fork (.var rfl) (.var rfl))
        (.fork (.stem .leaf) (.fork (.var rfl) (.call (.var rfl) rfl hr)))))))
  · rw [ite_eq_right he] at hw
    simp only [he, ite_false, false_and]
    exact r15APEx (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCL hw rfl (.fork (.var rfl) (.var rfl)) (.fork .leaf (.var rfl))))))

theorem r15APGuarded_preserves (v dest : Nat) (xs ys : List Bool) :
    (r15APAfterMail v dest xs ys).length = xs.length ∧
    ∀ i : Nat, xs[i]? = some true → (r15APAfterMail v dest xs ys)[i]? = some true := by
  unfold r15APAfterMail
  split
  · rename_i h
    refine ⟨by simp [h.1], ?_⟩
    have hlen := h.1
    clear h
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        intro i hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          simp [List.zipWith, hi]
        | succ i =>
          exact ih ys hlen i hi
  · exact ⟨rfl, fun _ h => h⟩

/-- The same addressed empty message that formerly erased a nonempty mask. -/
theorem r15APGuarded_empty (v u : Nat) (x : Bool) (xs : List Bool) :
    let S := r15APLocal v (x :: xs)
    let I := Tree.fork S (r15APMail u v [])
    (∃ n, Tree.EvalC r15APReceiver I .leaf n) ∧
    (∃ n, Tree.EvalC r15APGuardedReceiver I (.fork .leaf S) n) := by
  intro S I
  obtain ⟨_, _, h, _, _⟩ := r15APEq_run r15APMsgQ (Tree.num v) (Tree.num v)
  rw [decide_eq_true rfl] at h
  obtain ⟨_, _, ho⟩ : ∃ k n, Tree.gcRunC r15APMsgProg
      [.fork (r15APMask (x :: xs)) (r15APMask [])] r15APOrF .leaf k n :=
    r15APEx (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))
  obtain ⟨_, _, hr⟩ : ∃ k n, Tree.gcRunC r15APMsgProg [I] r15APRecvF .leaf k n :=
    r15APEx (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
      (garCCS h rfl (.fork (.var rfl) (.var rfl)) (.call (.fork (.var rfl) (.var rfl)) rfl ho))))))
  refine ⟨⟨_, gcEntry_sim (show r15APMsgProg[39]? = some r15APRecvF from rfl) hr⟩, ?_⟩
  simpa only [r15APAfterMail, List.length_cons, List.length_nil, Nat.succ_ne_zero,
    false_and, ite_false] using r15APGuarded_run v u v (x :: xs) []

end TreeCalculus.Gat
