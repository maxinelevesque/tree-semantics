/-
# Memo dispatches against exact eager copying costs

**`copy_memo`** evaluates S leaf leaf on every tree z with one charged memo
dispatch: its two identical leaf applications build at count zero and the
second is a memo hit. **`memo_le_eager`** proves that charged memo dispatches
cannot exceed eager net interactions on any common terminating tree
application, from any correct initial table. Thus a strict eager-net win
against this abstract memo counter is impossible.

**`memo_tower_eager`** adds the exact eager interaction count
34*2^k-14 to the existing memoTower application with memo count k+3.
**`discard_memo`** gives the strict, table-threaded memo count two for the
discard family used in the need/eager comparison.

Not proved here. Memo dispatches do not price lookups, value construction,
input storage, or output delivery. The eager dominance theorem says nothing
about general need evaluation, which may discard work. No general need count
for memoTower and no net implementation of application-key memoization are
claimed; the actual need repeated-application example is a separate theorem.
-/
import TreeCalculus.IxShareFamilies

namespace TreeCalculus.Ix.Share

/-- Both branch keys coincide; the second application is read from the memo. -/
theorem copy_memo (z : Tree) : Tree.EvalMS .app [] copyFunction z (copyValue z) 1
    [(copyFunction, z, copyValue z), (.stem z, .stem z, copyValue z),
      (.leaf, z, .stem z)] := by
  exact .s (fun _ h => by cases h)
    (.leaf (fun _ h => by cases h)) (fun _ h => by cases h)
    (.hit (fun _ => rfl) List.mem_cons_self)
    (.stem (fun _ h => by simp [Tree.Memo.Has] at h))

/-- Comparing the two defined counters, never adding them across models. -/
theorem copy_memo_eager (z : Tree) :
    TC.Cost.EvalNet copyFunction z (copyValue z) (z.size + 5) ∧
    (∃ M, Tree.EvalMS .app [] copyFunction z (copyValue z) 1 M) ∧ 1 < z.size + 5 :=
  ⟨copy_eager z, ⟨_, copy_memo z⟩, by omega⟩

/-- No eager program can beat the abstract cache-miss-dispatch counter. -/
theorem memo_le_eager {f x v w : Tree} {n k : Nat} {M N : Tree.Memo}
    (hm : Tree.MemoOK M) (he : TC.Cost.EvalNet f x v n)
    (hc : Tree.EvalMS .app M f x w k N) : k ≤ n := by
  obtain ⟨r, d, t, c, e, h, hn⟩ := he.charges
  obtain ⟨a, hd, ha⟩ := h.disp
  have hk := (hc.le_disp hm hd).2
  omega

/-- The strict memo runs the argument and then the outer K application. -/
theorem discard_memo (n : Nat) : ∃ M, MemoTerm (discardTerm n) [] .leaf 2 M := by
  have hk : Tree.EvalMS .app
      [(copyFunction, tall n, copyValue (tall n)),
        (.stem (tall n), .stem (tall n), copyValue (tall n)),
        (.leaf, tall n, .stem (tall n))]
      (.fork .leaf .leaf) (copyValue (tall n)) .leaf 1
      [(.fork .leaf .leaf, copyValue (tall n), .leaf),
        (copyFunction, tall n, copyValue (tall n)),
        (.stem (tall n), .stem (tall n), copyValue (tall n)),
        (.leaf, tall n, .stem (tall n))] :=
    .k (fun _ h => by simp [Tree.Memo.Has, copyFunction] at h)
  exact ⟨_, .app (.value _ _) (.app (.value _ _) (.value _ _) (copy_memo (tall n))) hk⟩

/-- The fixed idempotent's strict run includes erasing both unselected arms. -/
theorem memoIdem_eager : TC.Cost.EvalNet Tree.memoIdem Tree.memoIdem Tree.memoIdem 11 :=
  .tfork (.k _ _) (.stem _ _)

/-- Exact eager cost on the existing exponential memo example. -/
theorem memoTower_eager (k : Nat) :
    TC.Cost.EvalNet (Tree.memoTower (k + 1)) .leaf Tree.memoIdem (34 * 2 ^ k - 14) := by
  induction k with
  | zero => exact .s (.k _ _) (.k _ _) memoIdem_eager
  | succ k ih =>
    have h := TC.Cost.EvalNet.s ih ih memoIdem_eager
    apply h.cast
    have hp := Nat.one_le_two_pow (n := k)
    simp only [TC.treeSize, Nat.pow_succ]
    omega

/-- Same source and value: exponential eager interactions and linear memo dispatches. -/
theorem memo_tower_eager (k : Nat) :
    TC.Cost.EvalNet (Tree.memoTower (k + 1)) .leaf Tree.memoIdem (34 * 2 ^ k - 14) ∧
    (∃ M, Tree.EvalMS .app [] (Tree.memoTower (k + 1)) .leaf Tree.memoIdem (k + 3) M) :=
  ⟨memoTower_eager k, (Tree.memo_tower k).1⟩

end TreeCalculus.Ix.Share
