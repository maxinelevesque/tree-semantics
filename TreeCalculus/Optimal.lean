/-
# Every schedule, the memo, and duplicators: three loose ends

* **Every schedule.** `Tree.Schedule` bounds greedy scheduling and proves its
  lower bounds for greedy schedules only. Here a schedule is any sequence of
  rounds, each running at most `p` steps whose predecessors have run. Every
  schedule takes at least `span` rounds and at least `work / p` rounds, so a
  greedy schedule is never more than twice as long as the best one.
* **The memo.** disp's evaluator can cache the results of applications and
  count only cache misses. With a fixed cache (`EvalM`) every rule other than
  a hit requires a miss, so cached results must be used and the count is the
  number of dispatches that missed. With a correct cache the run is
  deterministic, computes what disp computes, costs at most disp's count
  (exactly disp's count with the empty cache), and never costs more with a
  larger correct cache. The memoizing evaluator (`EvalMS`) also adds to its
  table the result of every application it dispatches. Like disp, it does not
  evaluate an S branch `x z` whose function `x` is written `△ △ v` (likewise
  `y z`): it reads off `v`, without consulting or changing the table. It keeps
  the table correct, is deterministic, costs no more than the fixed cache it
  starts from, and answers a repeated application for free. It dispatches each
  charged application at most once: its count is at most the number of distinct
  applications charged by disp's run that the table has no entry for, and from
  the empty table exactly the number of distinct charged applications; this
  can be exponentially smaller than disp's count. Not modelled: how disp keys,
  bounds or evicts its memo. The fixed-cache relation `EvalM` still runs a
  K-literal branch through the cache (it records nothing, and `kc` charges the
  branch nothing, so no result or count is affected).
* **Duplicators.** In an interaction net, copying a value of size `s` takes
  about `s` interactions, and a duplicator one of whose outputs is erased can
  be simplified to a wire. Charging each essential copy the size of the value
  copied and routing copies nothing, the cost of an evaluation is determined;
  a compiled closure pays at least its body's cost and at most that plus the
  size of its argument per application node that uses the variable on both
  sides, and a closure compiled from a binder of grade at most 1 pays exactly
  its body's cost.

* `SP.Exec`, `SP.Sched`              rounds and schedules
* `SP.Sched.lower`                   **every schedule takes at least `span` and `work / p` rounds**
* `SP.greedy_sched`, `SP.greedy_two_competitive`   greedy is a schedule, and within a factor
                                     of two of every schedule
* `EvalM`, `Miss`, `CacheOK`          memoized runs with a fixed cache; hits are mandatory
* `EvalM.evalD`, `EvalM.det`          with a correct cache it computes what disp computes,
                                     deterministically
* `EvalM.noCache_iff`                **with the empty cache the count is exactly disp's count**
* `EvalM.antitone`, `EvalM.le_disp`  **a larger correct cache never costs more; the count is
                                     at most disp's**
* `EvalDisp.memo`                    whenever disp finishes, the memoized run exists
* `Pos`, `EvalMS`, `EvalMS.evalD`, `EvalMS.det`   the memoizing evaluator, which reads off
                                     K-literal S branches; the table stays correct, and the
                                     run is deterministic
* `EvalMS.le_static`, `EvalMS.le_disp`, `EvalDisp.memoS`   **it never costs more than the
                                     fixed cache it starts from, nor than disp**, and it exists
* `EvalMS.twice`, `memo_strict`      **a repeated application is free**; an S step whose
                                     branches coincide counts 2 with the memo and 3 without
* `EvalDispT`, `EvalDispT.evalDisp`, `EvalDisp.trace`   disp's run with the list of the
                                     applications it charges; its length is disp's count
* `EvalMS.dispatches`, `Dispatches`  the applications a memoizing run dispatches: no
                                     repetitions, all charged by disp's run, none in the table
* `EvalMS.le_fresh`                  **the count is at most the number of distinct charged
                                     applications the table lacks**
* `EvalMS.eq_fresh`, `EvalMS.nil_distinct`   **from a closed table it is exactly that number;
                                     from the empty table, the number of distinct charged
                                     applications**
* `memo_closed_needed`               without closedness the count can be smaller
* `memo_tower`                       **disp counts `3 · 2^(k+1) − 3`, the memo `k + 3`**
* `memo_skip`, `EvalMSRec`           not recording a read-off branch matters: the previous
                                     model, which recorded it, counts 2 where `EvalMS` counts 3,
                                     disp's count and the number of distinct charged applications
* `EvalW`, `EvalW.det`, `Eval.evalW`   the duplication cost, determined, and defined
                                     whenever strict evaluation terminates
* `Expr.lamA_dupcost`, `Expr.lamA_dupcost_strict`   the duplication cost of compiled
                                     closures, bounded on both sides; the upper bound can
                                     be strict
* `Usage.graded_dupcost`            **grade at most 1 adds nothing: exactly the body's cost**

Not proved for duplicators: an exact formula for a compiled closure's
duplication cost in terms of its source; and that the cost model is the cost
of disp's reducer (see `Tree.INet` for what is proved about nets).
-/
import TreeCalculus.Complexity

namespace TreeCalculus

/-! ## Every schedule -/

namespace SP

/-- One round that runs `c` steps whose predecessors have all run. -/
inductive Exec : SP → SP → Nat → Prop where
  | nil : Exec .nil .nil 0
  | run : Exec .step .nil 1
  | wait : Exec .step .step 0
  | seqDone {a b b' c} : work a = 0 → Exec b b' c → Exec (.seq a b) (.seq a b') c
  | seqRun {a a' b c} : work a ≠ 0 → Exec a a' c → Exec (.seq a b) (.seq a' b) c
  | par {a a' b b' c d} : Exec a a' c → Exec b b' d → Exec (.par a b) (.par a' b') (c + d)

theorem Exec.work {g g' : SP} {c : Nat} (h : Exec g g' c) : g'.work + c = g.work := by
  induction h with
  | nil => rfl
  | run => rfl
  | wait => rfl
  | seqDone _ _ ih => simp only [SP.work]; omega
  | seqRun _ _ ih => simp only [SP.work]; omega
  | par _ _ ih1 ih2 => simp only [SP.work]; omega

/-- **A round shortens the critical path by at most one.** -/
theorem Exec.span {g g' : SP} {c : Nat} (h : Exec g g' c) : g.span ≤ g'.span + 1 := by
  induction h with
  | nil => simp [SP.span]
  | run => simp [SP.span]
  | wait => simp [SP.span]
  | @seqDone a b b' c ha _ ih =>
    have := (span_eq_zero a).mpr ha
    simp only [SP.span]; omega
  | seqRun _ _ ih => simp only [SP.span]; omega
  | par _ _ ih1 ih2 => simp only [SP.span]; omega

/-- A schedule with `p` cores that finishes `g` in `T` rounds. -/
inductive Sched (p : Nat) : SP → Nat → Prop where
  | done {g} : g.work = 0 → Sched p g 0
  | round {g g' c T} : Exec g g' c → c ≤ p → Sched p g' T → Sched p g (T + 1)

/-- **Every schedule takes at least `span` and at least `work / p` rounds.** -/
theorem Sched.lower {p : Nat} {g : SP} {T : Nat} (h : Sched p g T) : g.span ≤ T ∧ g.work ≤ p * T := by
  induction h with
  | done hw => exact ⟨Nat.le_of_eq ((span_eq_zero _).mpr hw), by omega⟩
  | round he hc _ ih =>
    have := he.span
    have := he.work
    rw [Nat.mul_succ]
    omega

theorem round_exec : ∀ (p : Nat) (g : SP), ∃ c, Exec g (round p g) c ∧ c ≤ p
  | _, .nil => ⟨0, .nil, Nat.zero_le _⟩
  | p, .step => by
    by_cases hp : p = 0
    · subst hp; exact ⟨0, by simpa [round] using Exec.wait, Nat.le_refl 0⟩
    · exact ⟨1, by simpa [round, hp] using Exec.run, by omega⟩
  | p, .seq a b => by
    by_cases ha : work a = 0
    · obtain ⟨c, hc, hle⟩ := round_exec p b
      exact ⟨c, by simpa [round, ha] using Exec.seqDone ha hc, hle⟩
    · obtain ⟨c, hc, hle⟩ := round_exec p a
      exact ⟨c, by simpa [round, ha] using Exec.seqRun ha hc, hle⟩
  | p, .par a b => by
    obtain ⟨c, hc, hle⟩ := round_exec p a
    obtain ⟨d, hd, hle'⟩ := round_exec (p - min p (ready a)) b
    refine ⟨c + d, Exec.par hc hd, ?_⟩
    have := work_round p a
    have := hc.work
    omega

/-- **Greedy scheduling is a schedule.** -/
theorem greedy_sched (p : Nat) (g : SP) : Sched (p + 1) g (greedy p g) := by
  rw [greedy]
  split
  · rename_i h; exact .done h
  · rename_i h
    obtain ⟨c, hc, hle⟩ := round_exec (p + 1) g
    exact .round hc hle (greedy_sched p (round (p + 1) g))
termination_by work g
decreasing_by all_goals exact work_round_lt p g (by assumption)

/-- **Greedy is within a factor of two of every schedule.** -/
theorem greedy_two_competitive {p : Nat} {g : SP} {T : Nat} (h : Sched (p + 1) g T) :
    greedy p g ≤ 2 * T := by
  obtain ⟨hs, hw⟩ := h.lower
  have hb := brent p g
  have : (p + 1) * greedy p g ≤ (p + 1) * (2 * T) := by
    have := Nat.mul_le_mul_left (p + 1) hs
    have e : (p + 1) * (2 * T) = (p + 1) * T + (p + 1) * T := by rw [Nat.two_mul, Nat.mul_add]
    omega
  exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos p)

end SP

namespace Tree
open Expr

/-! ## The memo

disp's evaluator consults its cache before it dispatches an application, and
counts a step only when it dispatches. `EvalM C` models this with a fixed
cache `C`: every rule other than `hit` carries the premise `Miss C a b`, so an
application that has an entry in the cache must be answered from it, and the
count is the number of dispatches on cache misses (with the constant-function
shortcuts of `kc`; a K-literal branch is run through the cache like any
other application, at no charge, which with a fixed cache affects nothing).
`EvalMS` is the memoizing evaluator itself: it threads a table through the
run and adds the result of every application it dispatches. -/

/-- The cache `C` has no entry for applying `a` to `b`. -/
def Miss (C : Tree → Tree → Tree → Prop) (a b : Tree) : Prop := ∀ r, ¬ C a b r

/-- A run of disp's evaluator with a fixed cache `C`. An application with an
entry in the cache is answered from it at cost 0 (`hit`); every other rule
applies only on a cache miss, so cached results are always used and the count
is the number of dispatches that missed. -/
inductive EvalM (C : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → Nat → Prop where
  | hit {a b r} : C a b r → EvalM C a b r 0
  | leaf {z} : Miss C leaf z → EvalM C leaf z (stem z) 0
  | stem {u z} : Miss C (stem u) z → EvalM C (stem u) z (fork u z) 0
  | k {y z} : Miss C (fork leaf y) z → EvalM C (fork leaf y) z y 1
  | sk {x y z w n} : Miss C (fork (stem x) y) z →
      EvalM C x z (fork leaf w) n → EvalM C (fork (stem x) y) z w (kc x n + 1)
  | s {x y z xz yz r n1 n2 n3} : Miss C (fork (stem x) y) z →
      EvalM C x z xz n1 → (∀ w, xz ≠ fork leaf w) →
      EvalM C y z yz n2 → EvalM C xz yz r n3 →
      EvalM C (fork (stem x) y) z r (kc x n1 + kc y n2 + n3 + 1)
  | tleaf {w x y} : Miss C (fork (fork w x) y) leaf → EvalM C (fork (fork w x) y) leaf w 1
  | tstem {w x y u r n} : Miss C (fork (fork w x) y) (stem u) →
      EvalM C x u r n → EvalM C (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} : Miss C (fork (fork w x) y) (fork u v) →
      EvalM C y u yu n1 → EvalM C yu v r n2 →
      EvalM C (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)

/-- A cache is correct when its entries are disp's results. -/
def CacheOK (C : Tree → Tree → Tree → Prop) : Prop := ∀ a b r, C a b r → EvalD a b r

/-- A correct cache is a partial function. -/
theorem CacheOK.det {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r r' : Tree}
    (h : C a b r) (h' : C a b r') : r = r' :=
  EvalD.det (hC _ _ _ h) (hC _ _ _ h')

/-- The empty cache. -/
def noCache : Tree → Tree → Tree → Prop := fun _ _ _ => False

theorem noCache_ok : CacheOK noCache := fun _ _ _ h => h.elim

/-- **With a correct cache, a memoized run computes what disp computes.** -/
theorem EvalM.evalD {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree} {n : Nat}
    (h : EvalM C a b r n) : EvalD a b r := by
  induction h with
  | hit hc => exact hC _ _ _ hc
  | leaf _ => exact .leaf _
  | stem _ => exact .stem _ _
  | k _ => exact .k _ _
  | sk _ _ ih => exact .sk ih
  | s _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf _ => exact .tleaf _ _ _
  | tstem _ _ ih => exact .tstem ih
  | tfork _ _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- An application with an entry in the cache costs nothing: the hit is forced. -/
theorem EvalM.hit_zero {C : Tree → Tree → Tree → Prop} {a b r r' : Tree} {n : Nat}
    (hc : C a b r) (h : EvalM C a b r' n) : n = 0 := by
  cases h with
  | hit _ => rfl
  | leaf hm => exact absurd hc (hm _)
  | stem hm => exact absurd hc (hm _)
  | k hm => exact absurd hc (hm _)
  | sk hm _ => exact absurd hc (hm _)
  | s hm _ _ _ _ => exact absurd hc (hm _)
  | tleaf hm => exact absurd hc (hm _)
  | tstem hm _ => exact absurd hc (hm _)
  | tfork hm _ _ => exact absurd hc (hm _)

/-- **The count is antitone in the cache.** If `C ⊆ C'` and `C'` is correct, a
run with `C'` has the result of a run with `C` and costs no more. -/
theorem EvalM.antitone {C C' : Tree → Tree → Tree → Prop} (hC' : CacheOK C')
    (hsub : ∀ a b r, C a b r → C' a b r) {a b r r' : Tree} {n n' : Nat}
    (h : EvalM C a b r n) (h' : EvalM C' a b r' n') : r = r' ∧ n' ≤ n := by
  have hC : CacheOK C := fun a b r hc => hC' a b r (hsub a b r hc)
  refine ⟨EvalD.det (h.evalD hC) (h'.evalD hC'), ?_⟩
  induction h generalizing r' n' with
  | hit hc => exact Nat.le_of_eq (EvalM.hit_zero (hsub _ _ _ hc) h')
  | leaf _ => cases h' <;> omega
  | stem _ => cases h' <;> omega
  | k _ => cases h' <;> omega
  | @sk x y z w n _ h1 ih =>
    cases h' with
    | hit _ => exact Nat.zero_le _
    | sk _ h1' => have := kc_mono x (ih h1'); omega
    | s _ h1' hne' _ _ => exact absurd (EvalD.det (h1.evalD hC) (h1'.evalD hC')).symm (hne' _)
  | @s x y z xz yz r n1 n2 n3 _ h1 hne h2 h3 ih1 ih2 ih3 =>
    cases h' with
    | hit _ => exact Nat.zero_le _
    | sk _ h1' => exact absurd (EvalD.det (h1.evalD hC) (h1'.evalD hC')) (hne _)
    | s _ h1' _ h2' h3' =>
      have e1 := EvalD.det (h1.evalD hC) (h1'.evalD hC')
      have e2 := EvalD.det (h2.evalD hC) (h2'.evalD hC')
      subst e1 e2
      have := kc_mono x (ih1 h1')
      have := kc_mono y (ih2 h2')
      have := ih3 h3'
      omega
  | tleaf _ => cases h' <;> omega
  | tstem _ _ ih =>
    cases h' with
    | hit _ => exact Nat.zero_le _
    | tstem _ h1' => have := ih h1'; omega
  | tfork _ h1 _ ih1 ih2 =>
    cases h' with
    | hit _ => exact Nat.zero_le _
    | tfork _ h1' h2' =>
      have e1 := EvalD.det (h1.evalD hC) (h1'.evalD hC')
      subst e1
      have := ih1 h1'
      have := ih2 h2'
      omega

/-- **Determinism.** With a correct cache the result and the count are
functions of the cache and the two trees. -/
theorem EvalM.det {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r r' : Tree}
    {n n' : Nat} (h : EvalM C a b r n) (h' : EvalM C a b r' n') : r = r' ∧ n = n' := by
  obtain ⟨e, l⟩ := h.antitone hC (fun _ _ _ x => x) h'
  obtain ⟨_, l'⟩ := h'.antitone hC (fun _ _ _ x => x) h
  exact ⟨e, by omega⟩

/-- **With the empty cache the count is disp's count**: a disp run is a
memoized run with the empty cache, at the same cost. -/
theorem EvalDisp.evalM {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    EvalM noCache a b r n := by
  have m : ∀ a b, Miss noCache a b := fun _ _ _ h => h
  induction h with
  | leaf z => exact .leaf (m _ _)
  | stem u z => exact .stem (m _ _)
  | k y z => exact .k (m _ _)
  | sk _ ih => exact .sk (m _ _) ih
  | s _ hne _ _ ih1 ih2 ih3 => exact .s (m _ _) ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf (m _ _)
  | tstem _ ih => exact .tstem (m _ _) ih
  | tfork _ _ ih1 ih2 => exact .tfork (m _ _) ih1 ih2

theorem EvalM.evalDisp {a b r : Tree} {n : Nat} (h : EvalM noCache a b r n) :
    EvalDisp a b r n := by
  induction h with
  | hit hc => exact hc.elim
  | leaf _ => exact .leaf _
  | stem _ => exact .stem _ _
  | k _ => exact .k _ _
  | sk _ _ ih => exact .sk ih
  | s _ _ hne _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf _ => exact .tleaf _ _ _
  | tstem _ _ ih => exact .tstem ih
  | tfork _ _ _ ih1 ih2 => exact .tfork ih1 ih2

theorem EvalM.noCache_iff {a b r : Tree} {n : Nat} :
    EvalM noCache a b r n ↔ EvalDisp a b r n :=
  ⟨EvalM.evalDisp, EvalDisp.evalM⟩

/-- **With a correct cache a memoized run never costs more than disp's run**:
it has disp's result, and its count is at most disp's count. -/
theorem EvalM.le_disp {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r r' : Tree}
    {n m : Nat} (h : EvalM C a b r n) (h' : EvalDisp a b r' m) : r = r' ∧ n ≤ m := by
  obtain ⟨e, l⟩ := h'.evalM.antitone hC (fun _ _ _ x => x.elim) h
  exact ⟨e.symm, l⟩

/-- One step of building a memoized run: a hit if the cache has an entry,
otherwise the ordinary rule. -/
theorem EvalM.of_miss {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree}
    (hD : EvalD a b r) (k : Miss C a b → ∃ n, EvalM C a b r n) : ∃ n, EvalM C a b r n := by
  by_cases hc : ∃ r', C a b r'
  · obtain ⟨r', hc⟩ := hc
    rw [EvalD.det hD (hC _ _ _ hc)]
    exact ⟨0, .hit hc⟩
  · exact k (fun r' h => hc ⟨r', h⟩)

/-- **Existence.** With a correct cache, whenever disp's evaluator finishes
the memoized run exists. -/
theorem EvalDisp.memo {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree} {m : Nat}
    (h : EvalDisp a b r m) : ∃ n, EvalM C a b r n := by
  induction h with
  | leaf z => exact EvalM.of_miss hC (.leaf z) fun hm => ⟨_, .leaf hm⟩
  | stem u z => exact EvalM.of_miss hC (.stem u z) fun hm => ⟨_, .stem hm⟩
  | k y z => exact EvalM.of_miss hC (.k y z) fun hm => ⟨_, .k hm⟩
  | sk h1 ih =>
    obtain ⟨_, ih⟩ := ih
    exact EvalM.of_miss hC (EvalDisp.sk h1).evalD fun hm => ⟨_, .sk hm ih⟩
  | s h1 hne h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    obtain ⟨_, ih3⟩ := ih3
    exact EvalM.of_miss hC (EvalDisp.s h1 hne h2 h3).evalD fun hm => ⟨_, .s hm ih1 hne ih2 ih3⟩
  | tleaf w x y => exact EvalM.of_miss hC (.tleaf w x y) fun hm => ⟨_, .tleaf hm⟩
  | tstem h1 ih =>
    obtain ⟨_, ih⟩ := ih
    exact EvalM.of_miss hC (EvalDisp.tstem h1).evalD fun hm => ⟨_, .tstem hm ih⟩
  | tfork h1 h2 ih1 ih2 =>
    obtain ⟨_, ih1⟩ := ih1
    obtain ⟨_, ih2⟩ := ih2
    exact EvalM.of_miss hC (EvalDisp.tfork h1 h2).evalD fun hm => ⟨_, .tfork hm ih1 ih2⟩

/-- Hits are forced: with the correct cache `EvalD`, which holds every
terminating application, applying `△ △ △` to `△` costs 0 and not 1, while
disp's count is 1. -/
theorem memo_forced_hit : EvalM EvalD (fork leaf leaf) leaf leaf 0 ∧
    ¬ EvalM EvalD (fork leaf leaf) leaf leaf 1 ∧ EvalDisp (fork leaf leaf) leaf leaf 1 :=
  ⟨.hit (.k _ _), fun h => absurd (EvalM.det (fun _ _ _ x => x) h (.hit (.k _ _))).2 (by decide),
    .k _ _⟩

/-! ### The memoizing evaluator

disp's S rule does not evaluate a branch whose function is written `△ △ v`: it
reads off `v` (`Tree.kc`). Such an application is not looked up in the memo,
not dispatched and not recorded. `EvalMS` follows this with a position: an
application runs either in its own right (`Pos.app`) or as a branch `x z` or
`y z` of an S step (`Pos.branch`), and at a branch a function written `△ △ v`
is read off by the rule `lit`. -/

/-- A memo table: a list of entries `(a, b, r)`, read as a cache. -/
abbrev Memo := List (Tree × Tree × Tree)

/-- The cache a memo table represents. -/
def Memo.Has (M : Memo) : Tree → Tree → Tree → Prop := fun a b r => (a, b, r) ∈ M

/-- A memo table is correct when its entries are disp's results. -/
def MemoOK (M : Memo) : Prop := CacheOK M.Has

theorem MemoOK.nil : MemoOK [] := fun _ _ _ h => by simp [Memo.Has] at h

theorem MemoOK.cons {M : Memo} (hM : MemoOK M) {a b r : Tree} (hD : EvalD a b r) :
    MemoOK ((a, b, r) :: M) := by
  intro a' b' r' h
  rcases List.mem_cons.1 h with e | e
  · cases e; exact hD
  · exact hM _ _ _ e

/-- Where an application is run: in its own right (`app`), or as a branch `x z`
or `y z` of an S step `△ (△ x) y z` (`branch`). -/
inductive Pos where
  | app
  | branch
  deriving DecidableEq

/-- disp's evaluator with its memo: `EvalMS p M a b r n M'` runs `a b` at
position `p` with memo table `M`, returns `r` at count `n`, and leaves the table
`M'`. At a branch, a function written `△ △ v` is read off: the result is `v`,
the count 0, and the table is neither consulted nor changed (`lit`). Otherwise
a cached application is answered from the table at cost 0 and leaves it
unchanged; every other application is dispatched on a miss, its
subcomputations run left to right with the table threaded through them (the
two branches of an S step at `branch`, every other subcomputation at `app`),
and its result is then added to the table. -/
inductive EvalMS : Pos → Memo → Tree → Tree → Tree → Nat → Memo → Prop where
  | lit {M v z} : EvalMS .branch M (fork leaf v) z v 0 M
  | hit {p M a b r} : (p = .branch → isKLit a = false) → (a, b, r) ∈ M → EvalMS p M a b r 0 M
  | leaf {p M z} : Miss M.Has leaf z → EvalMS p M leaf z (stem z) 0 ((leaf, z, stem z) :: M)
  | stem {p M u z} : Miss M.Has (stem u) z →
      EvalMS p M (stem u) z (fork u z) 0 ((stem u, z, fork u z) :: M)
  | k {M y z} : Miss M.Has (fork leaf y) z →
      EvalMS .app M (fork leaf y) z y 1 ((fork leaf y, z, y) :: M)
  | sk {p M M1 x y z w n} : Miss M.Has (fork (stem x) y) z →
      EvalMS .branch M x z (fork leaf w) n M1 →
      EvalMS p M (fork (stem x) y) z w (n + 1) ((fork (stem x) y, z, w) :: M1)
  | s {p M M1 M2 M3 x y z xz yz r n1 n2 n3} : Miss M.Has (fork (stem x) y) z →
      EvalMS .branch M x z xz n1 M1 → (∀ w, xz ≠ fork leaf w) →
      EvalMS .branch M1 y z yz n2 M2 → EvalMS .app M2 xz yz r n3 M3 →
      EvalMS p M (fork (stem x) y) z r (n1 + n2 + n3 + 1) ((fork (stem x) y, z, r) :: M3)
  | tleaf {p M w x y} : Miss M.Has (fork (fork w x) y) leaf →
      EvalMS p M (fork (fork w x) y) leaf w 1 ((fork (fork w x) y, leaf, w) :: M)
  | tstem {p M M1 w x y u r n} : Miss M.Has (fork (fork w x) y) (stem u) →
      EvalMS .app M x u r n M1 →
      EvalMS p M (fork (fork w x) y) (stem u) r (n + 1) ((fork (fork w x) y, stem u, r) :: M1)
  | tfork {p M M1 M2 w x y u v yu r n1 n2} : Miss M.Has (fork (fork w x) y) (fork u v) →
      EvalMS .app M y u yu n1 M1 → EvalMS .app M1 yu v r n2 M2 →
      EvalMS p M (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)
        ((fork (fork w x) y, fork u v, r) :: M2)

/-- What an application of `x` costing `n` adds to the count at position `p`:
at a branch, `kc x n`, as in disp's S rule. -/
def Pos.kc : Pos → Tree → Nat → Nat
  | .app, _, n => n
  | .branch, x, n => Tree.kc x n

theorem Pos.kc_of (p : Pos) {a : Tree} (n : Nat) (h : isKLit a = false) : p.kc a n = n := by
  cases p <;> simp [Pos.kc, Tree.kc, h]

/-- The table only grows. -/
theorem EvalMS.sub {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat}
    (h : EvalMS p M a b r n M') : ∀ e, e ∈ M → e ∈ M' := by
  induction h with
  | lit | hit _ _ => exact fun _ x => x
  | leaf _ | stem _ | k _ | tleaf _ => exact fun _ x => List.mem_cons_of_mem _ x
  | sk _ _ ih | tstem _ _ ih => exact fun e x => List.mem_cons_of_mem _ (ih e x)
  | s _ _ _ _ _ ih1 ih2 ih3 => exact fun e x => List.mem_cons_of_mem _ (ih3 e (ih2 e (ih1 e x)))
  | tfork _ _ _ ih1 ih2 => exact fun e x => List.mem_cons_of_mem _ (ih2 e (ih1 e x))

/-- After a run that does not read off its function, the table holds its result. -/
theorem EvalMS.mem {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat}
    (h : EvalMS p M a b r n M') (hp : p = .branch → isKLit a = false) : (a, b, r) ∈ M' := by
  cases h with
  | lit => have := hp rfl; simp [isKLit] at this
  | hit _ hm => exact hm
  | _ => exact List.mem_cons_self

/-- A run at one position is a run at the other, unless one of them reads off
the function. -/
theorem EvalMS.repos {p q : Pos} {M M' : Memo} {a b r : Tree} {n : Nat}
    (h : EvalMS p M a b r n M') (hp : p = .branch → isKLit a = false)
    (hq : q = .branch → isKLit a = false) : EvalMS q M a b r n M' := by
  cases h with
  | lit => have := hp rfl; simp [isKLit] at this
  | hit _ hm => exact .hit hq hm
  | leaf hm => exact .leaf hm
  | stem hm => exact .stem hm
  | k hm =>
    cases q with
    | app => exact .k hm
    | branch => have := hq rfl; simp [isKLit] at this
  | sk hm h1 => exact .sk hm h1
  | s hm h1 hne h2 h3 => exact .s hm h1 hne h2 h3
  | tleaf hm => exact .tleaf hm
  | tstem hm h1 => exact .tstem hm h1
  | tfork hm h1 h2 => exact .tfork hm h1 h2

/-- **The table stays correct**, and a run computes what disp computes. -/
theorem EvalMS.evalD {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (h : EvalMS p M a b r n M') : EvalD a b r ∧ MemoOK M' := by
  induction h with
  | lit => exact ⟨.k _ _, hM⟩
  | hit _ hm => exact ⟨hM _ _ _ hm, hM⟩
  | leaf _ => exact ⟨.leaf _, hM.cons (.leaf _)⟩
  | stem _ => exact ⟨.stem _ _, hM.cons (.stem _ _)⟩
  | k _ => exact ⟨.k _ _, hM.cons (.k _ _)⟩
  | sk _ _ ih =>
    obtain ⟨d, h1⟩ := ih hM
    exact ⟨.sk d, h1.cons (.sk d)⟩
  | s _ _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨d1, h1⟩ := ih1 hM
    obtain ⟨d2, h2⟩ := ih2 h1
    obtain ⟨d3, h3⟩ := ih3 h2
    exact ⟨.s d1 hne d2 d3, h3.cons (.s d1 hne d2 d3)⟩
  | tleaf _ => exact ⟨.tleaf _ _ _, hM.cons (.tleaf _ _ _)⟩
  | tstem _ _ ih =>
    obtain ⟨d, h1⟩ := ih hM
    exact ⟨.tstem d, h1.cons (.tstem d)⟩
  | tfork _ _ _ ih1 ih2 =>
    obtain ⟨d1, h1⟩ := ih1 hM
    obtain ⟨d2, h2⟩ := ih2 h1
    exact ⟨.tfork d1 d2, h2.cons (.tfork d1 d2)⟩

/-- **Determinism.** From a correct table, the result, the count and the final
table are functions of the position, the table and the two trees. -/
theorem EvalMS.det {p : Pos} {M M1 M2 : Memo} {a b r r' : Tree} {n n' : Nat} (hM : MemoOK M)
    (h : EvalMS p M a b r n M1) (h' : EvalMS p M a b r' n' M2) : r = r' ∧ n = n' ∧ M1 = M2 := by
  induction h generalizing r' n' M2 with
  | lit =>
    cases h' with
    | lit => exact ⟨rfl, rfl, rfl⟩
    | hit hp _ => have := hp rfl; simp [isKLit] at this
  | hit hp hm =>
    cases h' with
    | lit => have := hp rfl; simp [isKLit] at this
    | hit _ hm' => exact ⟨hM.det hm hm', rfl, rfl⟩
    | leaf hm' => exact absurd hm (hm' _)
    | stem hm' => exact absurd hm (hm' _)
    | k hm' => exact absurd hm (hm' _)
    | sk hm' _ => exact absurd hm (hm' _)
    | s hm' _ _ _ _ => exact absurd hm (hm' _)
    | tleaf hm' => exact absurd hm (hm' _)
    | tstem hm' _ => exact absurd hm (hm' _)
    | tfork hm' _ _ => exact absurd hm (hm' _)
  | leaf hm =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | leaf _ => exact ⟨rfl, rfl, rfl⟩
  | stem hm =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | stem _ => exact ⟨rfl, rfl, rfl⟩
  | k hm =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | k _ => exact ⟨rfl, rfl, rfl⟩
  | sk hm _ ih =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | sk _ h1' =>
      obtain ⟨e, f, g⟩ := ih hM h1'
      cases e; subst f g
      exact ⟨rfl, rfl, rfl⟩
    | s _ h1' hne' _ _ => exact absurd (ih hM h1').1.symm (hne' _)
  | s hm h1 hne h2 _ ih1 ih2 ih3 =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | sk _ h1' => exact absurd (ih1 hM h1').1 (hne _)
    | s _ h1' _ h2' h3' =>
      obtain ⟨e1, f1, g1⟩ := ih1 hM h1'
      subst e1 f1 g1
      have hM1 := (h1.evalD hM).2
      obtain ⟨e2, f2, g2⟩ := ih2 hM1 h2'
      subst e2 f2 g2
      obtain ⟨e3, f3, g3⟩ := ih3 (h2.evalD hM1).2 h3'
      subst e3 f3 g3
      exact ⟨rfl, rfl, rfl⟩
  | tleaf hm =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | tleaf _ => exact ⟨rfl, rfl, rfl⟩
  | tstem hm _ ih =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | tstem _ h1' =>
      obtain ⟨e, f, g⟩ := ih hM h1'
      subst e f g
      exact ⟨rfl, rfl, rfl⟩
  | tfork hm h1 _ ih1 ih2 =>
    cases h' with
    | hit _ hm' => exact absurd hm' (hm _)
    | tfork _ h1' h2' =>
      obtain ⟨e1, f1, g1⟩ := ih1 hM h1'
      subst e1 f1 g1
      obtain ⟨e2, f2, g2⟩ := ih2 (h1.evalD hM).2 h2'
      subst e2 f2 g2
      exact ⟨rfl, rfl, rfl⟩

/-- `EvalMS.le_static` at either position: at a branch the fixed-cache count
is taken through `kc`, as in disp's S rule. -/
theorem EvalMS.le_static_pos {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (h : EvalMS p M a b r n M') {C : Tree → Tree → Tree → Prop}
    (hsub : ∀ a b r, C a b r → (a, b, r) ∈ M) {r' : Tree} {k : Nat} (h' : EvalM C a b r' k) :
    r = r' ∧ n ≤ p.kc a k := by
  have hC : CacheOK C := fun a b r hc => hM a b r (hsub a b r hc)
  refine ⟨EvalD.det (h.evalD hM).1 (h'.evalD hC), ?_⟩
  induction h generalizing C r' k with
  | lit | hit _ _ => exact Nat.zero_le _
  | leaf hm => cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | leaf _ => exact Nat.zero_le _
  | stem hm => cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | stem _ => exact Nat.zero_le _
  | k hm => cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | k _ => exact Nat.le_refl _
  | @sk p M M1 x y z w n hm h1 ih =>
    rw [Pos.kc_of p k rfl]
    cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | sk _ h1' => have := ih hM hsub h1' hC; simp only [Pos.kc] at this; omega
    | s _ h1' hne' _ _ =>
      exact absurd (EvalD.det (h1.evalD hM).1 (h1'.evalD hC)).symm (hne' _)
  | @s p M M1 M2 M3 x y z xz yz r n1 n2 n3 hm h1 hne h2 h3 ih1 ih2 ih3 =>
    rw [Pos.kc_of p k rfl]
    cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | sk _ h1' => exact absurd (EvalD.det (h1.evalD hM).1 (h1'.evalD hC)) (hne _)
    | s _ h1' _ h2' h3' =>
      have hM1 := (h1.evalD hM).2
      have hM2 := (h2.evalD hM1).2
      have e1 := EvalD.det (h1.evalD hM).1 (h1'.evalD hC)
      have e2 := EvalD.det (h2.evalD hM1).1 (h2'.evalD hC)
      subst e1 e2
      have s1 := h1.sub
      have s2 := h2.sub
      have := ih1 hM hsub h1' hC
      have := ih2 hM1 (fun a b r hc => s1 _ (hsub a b r hc)) h2' hC
      have := ih3 hM2 (fun a b r hc => s2 _ (s1 _ (hsub a b r hc))) h3' hC
      simp only [Pos.kc] at *
      omega
  | tleaf hm =>
    rw [Pos.kc_of _ k rfl]
    cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | tleaf _ => exact Nat.le_refl _
  | tstem hm _ ih =>
    rw [Pos.kc_of _ k rfl]
    cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | tstem _ h1' => have := ih hM hsub h1' hC; simp only [Pos.kc] at this; omega
  | tfork hm h1 _ ih1 ih2 =>
    rw [Pos.kc_of _ k rfl]
    cases h' with
    | hit hc => exact absurd (hsub _ _ _ hc) (hm _)
    | tfork _ h1' h2' =>
      have hM1 := (h1.evalD hM).2
      have e1 := EvalD.det (h1.evalD hM).1 (h1'.evalD hC)
      subst e1
      have s1 := h1.sub
      have := ih1 hM hsub h1' hC
      have := ih2 hM1 (fun a b r hc => s1 _ (hsub a b r hc)) h2' hC
      simp only [Pos.kc] at *
      omega

/-- **The memoizing evaluator never costs more than the fixed cache it starts
from.** If `C ⊆ M`, `M` is correct, and the table run from `M` and the
fixed-cache run with `C` evaluate the same application, they agree on the
result and the table run costs no more. -/
theorem EvalMS.le_static {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (h : EvalMS .app M a b r n M') {C : Tree → Tree → Tree → Prop}
    (hsub : ∀ a b r, C a b r → (a, b, r) ∈ M) {r' : Tree} {k : Nat} (h' : EvalM C a b r' k) :
    r = r' ∧ n ≤ k :=
  h.le_static_pos hM hsub h'

/-- **The memoizing evaluator never costs more than disp's run**: it has
disp's result, and its count is at most disp's count. -/
theorem EvalMS.le_disp {M M' : Memo} {a b r r' : Tree} {n m : Nat} (hM : MemoOK M)
    (h : EvalMS .app M a b r n M') (h' : EvalDisp a b r' m) : r = r' ∧ n ≤ m :=
  h.le_static hM (fun _ _ _ x => x.elim) h'.evalM

/-- **A repeated application is free.** Running an application a second time,
from the table the first run left, costs nothing, returns the same result and
leaves the table unchanged. -/
theorem EvalMS.twice {M M1 M2 : Memo} {a b r r' : Tree} {n n' : Nat} (hM : MemoOK M)
    (h : EvalMS .app M a b r n M1) (h' : EvalMS .app M1 a b r' n' M2) :
    r' = r ∧ n' = 0 ∧ M2 = M1 :=
  EvalMS.det (h.evalD hM).2 h' (.hit (fun e => nomatch e) (h.mem fun e => nomatch e))

/-- One step of building a memoizing run. -/
theorem EvalMS.of_miss {p : Pos} {M : Memo} (hM : MemoOK M) {a b r : Tree}
    (hp : p = .branch → isKLit a = false) (hD : EvalD a b r)
    (k : Miss M.Has a b → ∃ n M', EvalMS p M a b r n M') : ∃ n M', EvalMS p M a b r n M' := by
  by_cases hc : ∃ r', (a, b, r') ∈ M
  · obtain ⟨r', hc⟩ := hc
    rw [EvalD.det hD (hM _ _ _ hc)]
    exact ⟨0, M, .hit hp hc⟩
  · exact k (fun r' h => hc ⟨r', h⟩)

/-- `EvalDisp.memoS` at either position. -/
theorem EvalDisp.memoS_pos {p : Pos} {M : Memo} (hM : MemoOK M) {a b r : Tree} {m : Nat}
    (h : EvalDisp a b r m) : ∃ n M', EvalMS p M a b r n M' := by
  induction h generalizing p M with
  | leaf z => exact EvalMS.of_miss hM (fun _ => rfl) (.leaf z) fun hm => ⟨_, _, .leaf hm⟩
  | stem u z => exact EvalMS.of_miss hM (fun _ => rfl) (.stem u z) fun hm => ⟨_, _, .stem hm⟩
  | k y z =>
    cases p with
    | app => exact EvalMS.of_miss hM (fun e => nomatch e) (.k y z) fun hm => ⟨_, _, .k hm⟩
    | branch => exact ⟨_, _, .lit⟩
  | sk h1 ih =>
    obtain ⟨_, _, r1⟩ := ih (p := .branch) hM
    exact EvalMS.of_miss hM (fun _ => rfl) (EvalDisp.sk h1).evalD fun hm => ⟨_, _, .sk hm r1⟩
  | s h1 hne h2 h3 ih1 ih2 ih3 =>
    obtain ⟨_, _, r1⟩ := ih1 (p := .branch) hM
    have hM1 := (r1.evalD hM).2
    obtain ⟨_, _, r2⟩ := ih2 (p := .branch) hM1
    obtain ⟨_, _, r3⟩ := ih3 (p := .app) (r2.evalD hM1).2
    exact EvalMS.of_miss hM (fun _ => rfl) (EvalDisp.s h1 hne h2 h3).evalD fun hm =>
      ⟨_, _, .s hm r1 hne r2 r3⟩
  | tleaf w x y =>
    exact EvalMS.of_miss hM (fun _ => rfl) (.tleaf w x y) fun hm => ⟨_, _, .tleaf hm⟩
  | tstem h1 ih =>
    obtain ⟨_, _, r1⟩ := ih (p := .app) hM
    exact EvalMS.of_miss hM (fun _ => rfl) (EvalDisp.tstem h1).evalD fun hm => ⟨_, _, .tstem hm r1⟩
  | tfork h1 h2 ih1 ih2 =>
    obtain ⟨_, _, r1⟩ := ih1 (p := .app) hM
    obtain ⟨_, _, r2⟩ := ih2 (p := .app) (r1.evalD hM).2
    exact EvalMS.of_miss hM (fun _ => rfl) (EvalDisp.tfork h1 h2).evalD fun hm =>
      ⟨_, _, .tfork hm r1 r2⟩

/-- **Existence.** From a correct table, whenever disp's evaluator finishes
the memoizing run exists. -/
theorem EvalDisp.memoS {M : Memo} (hM : MemoOK M) {a b r : Tree} {m : Nat}
    (h : EvalDisp a b r m) : ∃ n M', EvalMS .app M a b r n M' :=
  h.memoS_pos hM

/-- The triage `△ (△ △ △) △`, which sends `△` to `△` in one step. -/
def memoEx : Tree := fork (fork leaf leaf) leaf

/-- **The memo strictly helps within one run.** The S step `△ (△ memoEx) memoEx`
applied to `△` runs its two branches on the same application. From the
empty table the memoizing evaluator answers the second branch from the table
and counts 2; with the empty fixed cache (disp's count) it counts 3. Both
counts are the only ones possible. -/
theorem memo_strict :
    EvalMS .app [] (fork (stem memoEx) memoEx) leaf (stem leaf) 2
      [(fork (stem memoEx) memoEx, leaf, stem leaf), (leaf, leaf, stem leaf),
        (memoEx, leaf, leaf)] ∧
    EvalM noCache (fork (stem memoEx) memoEx) leaf (stem leaf) 3 ∧
    (∀ r n M', EvalMS .app [] (fork (stem memoEx) memoEx) leaf r n M' → n = 2) ∧
    (∀ r n, EvalM noCache (fork (stem memoEx) memoEx) leaf r n → n = 3) := by
  have h1 : EvalMS .branch [] memoEx leaf leaf 1 [(memoEx, leaf, leaf)] :=
    .tleaf (fun _ h => by simp [Memo.Has] at h)
  have h2 : EvalMS .branch [(memoEx, leaf, leaf)] memoEx leaf leaf 0 [(memoEx, leaf, leaf)] :=
    .hit (fun _ => rfl) List.mem_cons_self
  have h3 : EvalMS .app [(memoEx, leaf, leaf)] leaf leaf (stem leaf) 0
      [(leaf, leaf, stem leaf), (memoEx, leaf, leaf)] :=
    .leaf (fun _ h => by simp [Memo.Has, memoEx] at h)
  have hd : EvalMS .app [] (fork (stem memoEx) memoEx) leaf (stem leaf) 2
      [(fork (stem memoEx) memoEx, leaf, stem leaf), (leaf, leaf, stem leaf),
        (memoEx, leaf, leaf)] :=
    .s (fun _ h => by simp [Memo.Has] at h) h1 (fun _ h => by cases h) h2 h3
  have m : ∀ a b, Miss noCache a b := fun _ _ _ h => h
  have hs : EvalM noCache (fork (stem memoEx) memoEx) leaf (stem leaf) 3 :=
    .s (m _ _) (.tleaf (m _ _)) (fun _ h => by cases h) (.tleaf (m _ _)) (.leaf (m _ _))
  refine ⟨hd, hs, fun r n M' h => ?_, fun r n h => ?_⟩
  · exact ((EvalMS.det MemoOK.nil hd h).2.1).symm
  · exact ((EvalM.det noCache_ok hs h).2).symm

/-! ### Each application at most once

disp's run of `a b` charges one step for each application it dispatches whose
function is a fork, except an S branch written `△ △ v`, which it reads off;
applications with a leaf or stem function are free. `EvalDispT` lists the
charged applications of disp's run (memo off) in the order it dispatches
them, with repetitions; its length is disp's count. The memoizing evaluator
dispatches each of them at most once: its count is at most the number of
distinct charged applications that the table has no entry for, and exactly
that number from a closed table, in particular from the empty one. -/

/-- The applications that an S branch `x` charges, given those charged by its
run: none when `x` is written `△ △ v`. The list analogue of `kc`. -/
def kl (x : Tree) (L : List (Tree × Tree)) : List (Tree × Tree) := if isKLit x then [] else L

theorem kl_length (x : Tree) (L : List (Tree × Tree)) : (kl x L).length = kc x L.length := by
  unfold kl kc; split <;> rfl

theorem mem_kl {x : Tree} {L : List (Tree × Tree)} {q : Tree × Tree} (h : q ∈ kl x L) :
    q ∈ L ∧ kl x L = L := by
  unfold kl at *
  by_cases hx : isKLit x = true
  · simp [hx] at h
  · simp only [hx] at h ⊢; exact ⟨h, rfl⟩

/-- disp's run, memo off, with the list of the applications it charges, in
postorder (each application after the subcomputations it makes) and with
repetitions: every dispatched application
whose function is a fork, except an S branch written `△ △ v` (`kl`).
Applications with a leaf or stem function are free and not listed. The
length of the list is disp's count (`EvalDispT.evalDisp`, `EvalDisp.trace`). -/
inductive EvalDispT : Tree → Tree → Tree → List (Tree × Tree) → Prop where
  | leaf (z) : EvalDispT leaf z (stem z) []
  | stem (u z) : EvalDispT (stem u) z (fork u z) []
  | k (y z) : EvalDispT (fork leaf y) z y [(fork leaf y, z)]
  | sk {x y z w L} : EvalDispT x z (fork leaf w) L →
      EvalDispT (fork (stem x) y) z w (kl x L ++ [(fork (stem x) y, z)])
  | s {x y z xz yz r L1 L2 L3} : EvalDispT x z xz L1 → (∀ w, xz ≠ fork leaf w) →
      EvalDispT y z yz L2 → EvalDispT xz yz r L3 →
      EvalDispT (fork (stem x) y) z r (kl x L1 ++ kl y L2 ++ L3 ++ [(fork (stem x) y, z)])
  | tleaf (w x y) : EvalDispT (fork (fork w x) y) leaf w [(fork (fork w x) y, leaf)]
  | tstem {w x y u r L} : EvalDispT x u r L →
      EvalDispT (fork (fork w x) y) (stem u) r (L ++ [(fork (fork w x) y, stem u)])
  | tfork {w x y u v yu r L1 L2} :
      EvalDispT y u yu L1 → EvalDispT yu v r L2 →
      EvalDispT (fork (fork w x) y) (fork u v) r (L1 ++ L2 ++ [(fork (fork w x) y, fork u v)])

/-- **The list's length is disp's count.** -/
theorem EvalDispT.evalDisp {a b r : Tree} {L : List (Tree × Tree)} (h : EvalDispT a b r L) :
    EvalDisp a b r L.length := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @sk x y z w L _ ih =>
    have := EvalDisp.sk (y := y) ih
    simpa [kl_length] using this
  | s _ hne _ _ ih1 ih2 ih3 =>
    have := EvalDisp.s ih1 hne ih2 ih3
    simpa [kl_length, Nat.add_assoc] using this
  | tleaf w x y => exact .tleaf w x y
  | @tstem w x y u r L _ ih =>
    have := EvalDisp.tstem (w := w) (y := y) ih
    simpa using this
  | @tfork w x y u v yu r L1 L2 _ _ ih1 ih2 =>
    have := EvalDisp.tfork (w := w) (x := x) ih1 ih2
    simpa [Nat.add_assoc] using this

/-- Every disp run has its list of charged applications. -/
theorem EvalDisp.trace {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ L, EvalDispT a b r L ∧ L.length = n := by
  induction h with
  | leaf z => exact ⟨_, .leaf z, rfl⟩
  | stem u z => exact ⟨_, .stem u z, rfl⟩
  | k y z => exact ⟨_, .k y z, rfl⟩
  | sk _ ih =>
    obtain ⟨L, h, e⟩ := ih
    exact ⟨_, .sk h, by simp [kl_length, e]⟩
  | s _ hne _ _ ih1 ih2 ih3 =>
    obtain ⟨L1, h1, e1⟩ := ih1
    obtain ⟨L2, h2, e2⟩ := ih2
    obtain ⟨L3, h3, e3⟩ := ih3
    exact ⟨_, .s h1 hne h2 h3, by
      simp only [List.length_append, List.length_singleton, kl_length, e1, e2, e3]⟩
  | tleaf w x y => exact ⟨_, .tleaf w x y, rfl⟩
  | tstem _ ih =>
    obtain ⟨L, h, e⟩ := ih
    exact ⟨_, .tstem h, by simp [e]⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨L1, h1, e1⟩ := ih1
    obtain ⟨L2, h2, e2⟩ := ih2
    exact ⟨_, .tfork h1 h2, by
      simp only [List.length_append, List.length_singleton, e1, e2]⟩

theorem EvalDispT.evalD {a b r : Tree} {L : List (Tree × Tree)} (h : EvalDispT a b r L) :
    EvalD a b r :=
  h.evalDisp.evalD

/-- **The list is determined.** -/
theorem EvalDispT.det {a b r r' : Tree} {L L' : List (Tree × Tree)} (h : EvalDispT a b r L)
    (h' : EvalDispT a b r' L') : r = r' ∧ L = L' := by
  induction h generalizing r' L' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, f⟩ := ih h1
      cases e; subst f
      exact ⟨rfl, rfl⟩
    | s h1 hne _ _ => exact absurd (ih h1).1.symm (hne _)
  | s _ hne _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | s h1 _ h2 h3 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e1 e2 f1 f2
      obtain ⟨e3, f3⟩ := ih3 h3
      subst e3 f3
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => obtain ⟨e, f⟩ := ih h1; subst e f; exact ⟨rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1⟩ := ih1 h1
      subst e1 f1
      obtain ⟨e2, f2⟩ := ih2 h2
      subst e2 f2
      exact ⟨rfl, rfl⟩

/-- Every charged application has a fork as its function. -/
theorem EvalDispT.fork_head {a b r : Tree} {L : List (Tree × Tree)} (h : EvalDispT a b r L) :
    ∀ q ∈ L, ∃ u v, q.1 = fork u v := by
  induction h with
  | leaf _ | stem _ _ => intro q hq; cases hq
  | k y z | tleaf _ _ _ => intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, _, rfl⟩
  | sk _ ih =>
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ih q (mem_kl hq).1
    · simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, _, rfl⟩
  | s _ _ _ _ ih1 ih2 ih3 =>
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact ih1 q (mem_kl hq).1
    · exact ih2 q (mem_kl hq).1
    · exact ih3 q hq
    · subst hq; exact ⟨_, _, rfl⟩
  | tstem _ ih =>
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ih q hq
    · simp only [List.mem_singleton] at hq; subst hq; exact ⟨_, _, rfl⟩
  | tfork _ _ ih1 ih2 =>
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with (hq | hq) | hq
    · exact ih1 q hq
    · exact ih2 q hq
    · subst hq; exact ⟨_, _, rfl⟩

/-- Every application in `T` has a list of charged applications no longer than `T`. -/
def SubTraces (T : List (Tree × Tree)) : Prop :=
  ∀ q ∈ T, ∃ r L, EvalDispT q.1 q.2 r L ∧ L.length ≤ T.length

theorem SubTraces.append {T T' : List (Tree × Tree)} (h : SubTraces T) (h' : SubTraces T') :
    SubTraces (T ++ T') := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨r, L, h1, h2⟩ := h q hq; exact ⟨r, L, h1, by simp; omega⟩
  · obtain ⟨r, L, h1, h2⟩ := h' q hq; exact ⟨r, L, h1, by simp; omega⟩

/-- A charged application's own run charges no more than the run it occurs in. -/
theorem EvalDispT.subTraces {a b r : Tree} {L : List (Tree × Tree)} (h : EvalDispT a b r L) :
    SubTraces L := by
  have last : ∀ {T : List (Tree × Tree)} {a b r : Tree}, EvalDispT a b r (T ++ [(a, b)]) →
      SubTraces T → SubTraces (T ++ [(a, b)]) := by
    intro T a b r h hT q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨r', L, h1, h2⟩ := hT q hq; exact ⟨r', L, h1, by simp; omega⟩
    · simp only [List.mem_singleton] at hq; subst hq; exact ⟨r, _, h, Nat.le_refl _⟩
  have klT : ∀ {x : Tree} {L : List (Tree × Tree)}, SubTraces L → SubTraces (kl x L) := by
    intro x L hL q hq
    obtain ⟨hq, e⟩ := mem_kl hq
    rw [e]; exact hL q hq
  induction h with
  | leaf _ | stem _ _ => intro q hq; cases hq
  | k y z => exact last (T := []) (.k y z) (fun q hq => by cases hq)
  | tleaf w x y => exact last (T := []) (.tleaf w x y) (fun q hq => by cases hq)
  | sk h1 ih => exact last (.sk h1) (klT ih)
  | s h1 hne h2 h3 ih1 ih2 ih3 =>
    exact last (.s h1 hne h2 h3)
      (((klT ih1).append (klT ih2)).append ih3)
  | tstem h1 ih => exact last (.tstem h1) ih
  | tfork h1 h2 ih1 ih2 => exact last (.tfork h1 h2) (ih1.append ih2)

/-- **An application does not occur among the applications its own run
charges before it.** -/
theorem EvalDispT.self_not_mem {a b r : Tree} {T : List (Tree × Tree)}
    (h : EvalDispT a b r (T ++ [(a, b)])) (hT : SubTraces T) : (a, b) ∉ T := by
  intro hm
  obtain ⟨r', L', h', hl⟩ := hT _ hm
  have e := (EvalDispT.det h h').2
  subst e
  simp at hl
  omega

/-- The distinct entries of a list, each kept at its last occurrence. -/
def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ l then distinct l else a :: distinct l

theorem mem_distinct {α : Type} [DecidableEq α] {l : List α} {a : α} :
    a ∈ distinct l ↔ a ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons b l ih =>
    unfold distinct
    split
    · rw [ih]
      constructor
      · exact List.mem_cons_of_mem _
      · intro h
        rcases List.mem_cons.1 h with e | e
        · subst e; assumption
        · exact e
    · simp [ih]

theorem nodup_distinct {α : Type} [DecidableEq α] (l : List α) : (distinct l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b l ih =>
    unfold distinct
    split
    · exact ih
    · exact List.nodup_cons.2 ⟨fun h => ‹b ∉ l› (mem_distinct.1 h), ih⟩

theorem distinct_length_le {α : Type} [DecidableEq α] (l : List α) :
    (distinct l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    unfold distinct
    split
    · simp; omega
    · simp; omega

/-- The applications a memo table has entries for. -/
def Memo.keys (M : Memo) : List (Tree × Tree) := M.map fun e => (e.1, e.2.1)

theorem Memo.mem_keys {M : Memo} {q : Tree × Tree} : q ∈ M.keys ↔ ∃ r, (q.1, q.2, r) ∈ M := by
  simp only [Memo.keys, List.mem_map]
  constructor
  · rintro ⟨⟨a, b, r⟩, h, rfl⟩; exact ⟨r, h⟩
  · rintro ⟨r, h⟩; exact ⟨_, h, rfl⟩

theorem Memo.miss_iff {M : Memo} {a b : Tree} : Miss M.Has a b ↔ (a, b) ∉ M.keys := by
  rw [Memo.mem_keys]
  exact ⟨fun h ⟨r, hr⟩ => h r hr, fun h r hr => h ⟨r, hr⟩⟩

theorem Memo.keys_mono {M M' : Memo} (h : ∀ e, e ∈ M → e ∈ M') : ∀ q ∈ M.keys, q ∈ M'.keys :=
  fun _ hq => Memo.mem_keys.2 (let ⟨r, hr⟩ := Memo.mem_keys.1 hq; ⟨r, h _ hr⟩)

/-- A table is closed when, with every application it has an entry for, it has
an entry for every application that application's run charges. The empty table
is closed, and so is every table the memoizing evaluator builds from a closed
correct one (`EvalMS.closed`). -/
def Memo.Closed (M : Memo) : Prop :=
  ∀ a b r, (a, b, r) ∈ M → ∀ r' L, EvalDispT a b r' L → ∀ q ∈ L, q ∈ M.keys

theorem Memo.closed_nil : Memo.Closed [] := fun _ _ _ h => by cases h

/-- The bookkeeping of a stretch of a memoizing run from table `M` to table
`M'`: `D` lists the charged applications it dispatched, `T` those disp's run of
the same stretch charges. `D` has no repetitions, lies in `T`, is new to `M` and
recorded in `M'`; every application `M'` adds is in `D` or free; and from a
closed table the stretch leaves a closed table and dispatches every
application of `T` that `M` does not have. -/
structure Dispatches (M M' : Memo) (T D : List (Tree × Tree)) : Prop where
  nodup : D.Nodup
  mem : ∀ q ∈ D, q ∈ T
  fresh : ∀ q ∈ D, q ∉ M.keys
  kept : ∀ q ∈ D, q ∈ M'.keys
  mono : ∀ q ∈ M.keys, q ∈ M'.keys
  only : ∀ q ∈ M'.keys, q ∈ M.keys ∨ q ∈ D ∨ ∀ u v, q.1 ≠ fork u v
  closed : M.Closed → M'.Closed ∧ ∀ q ∈ T, q ∈ M.keys ∨ q ∈ D

theorem Dispatches.none {M : Memo} {T : List (Tree × Tree)}
    (hT : M.Closed → ∀ q ∈ T, q ∈ M.keys) : Dispatches M M T [] where
  nodup := List.nodup_nil
  mem := fun _ h => by cases h
  fresh := fun _ h => by cases h
  kept := fun _ h => by cases h
  mono := fun _ h => h
  only := fun _ h => .inl h
  closed := fun hc => ⟨hc, fun q hq => .inl (hT hc q hq)⟩

theorem Dispatches.append {M M1 M2 : Memo} {T1 T2 D1 D2 : List (Tree × Tree)}
    (h1 : Dispatches M M1 T1 D1) (h2 : Dispatches M1 M2 T2 D2)
    (hf : ∀ q ∈ T2, ∃ u v, q.1 = fork u v) : Dispatches M M2 (T1 ++ T2) (D1 ++ D2) where
  nodup := List.nodup_append.2 ⟨h1.nodup, h2.nodup,
    fun q hq q' hq' e => h2.fresh q' hq' (e ▸ h1.kept q hq)⟩
  mem := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h1.mem q hq)
    · exact List.mem_append_right _ (h2.mem q hq)
  fresh := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h1.fresh q hq
    · exact fun hk => h2.fresh q hq (h1.mono q hk)
  kept := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h2.mono q (h1.kept q hq)
    · exact h2.kept q hq
  mono := fun q hq => h2.mono q (h1.mono q hq)
  only := by
    intro q hq
    rcases h2.only q hq with hq | hq | hq
    · rcases h1.only q hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (.inl (List.mem_append_left _ hq))
      · exact .inr (.inr hq)
    · exact .inr (.inl (List.mem_append_right _ hq))
    · exact .inr (.inr hq)
  closed := by
    intro hc
    obtain ⟨hc1, hT1⟩ := h1.closed hc
    obtain ⟨hc2, hT2⟩ := h2.closed hc1
    refine ⟨hc2, fun q hq => ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · rcases hT1 q hq with h | h
      · exact .inl h
      · exact .inr (List.mem_append_left _ h)
    · rcases hT2 q hq with h | h
      · rcases h1.only q h with h | h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ h)
        · obtain ⟨u, v, e⟩ := hf q hq; exact absurd e (h u v)
      · exact .inr (List.mem_append_right _ h)

/-- Recording a charged application after its subcomputations. -/
theorem Dispatches.record {M M' : Memo} {T D : List (Tree × Tree)} {a b r : Tree}
    (h : Dispatches M M' T D) (hmiss : (a, b) ∉ M.keys) (hself : (a, b) ∉ T)
    (htr : ∀ r' L, EvalDispT a b r' L → L = T ++ [(a, b)]) :
    Dispatches M ((a, b, r) :: M') (T ++ [(a, b)]) (D ++ [(a, b)]) where
  nodup := List.nodup_append.2 ⟨h.nodup, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩,
    fun q hq q' hq' e => by
      simp only [List.mem_singleton] at hq'
      subst hq' e
      exact hself (h.mem _ hq)⟩
  mem := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ (h.mem q hq)
    · exact List.mem_append_right _ hq
  fresh := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact h.fresh q hq
    · simp only [List.mem_singleton] at hq; subst hq; exact hmiss
  kept := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_cons_of_mem _ (h.kept q hq)
    · simp only [List.mem_singleton] at hq; subst hq; exact List.mem_cons_self
  mono := fun q hq => List.mem_cons_of_mem _ (h.mono q hq)
  only := by
    intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · exact .inr (.inl (List.mem_append_right _ (List.mem_singleton.2 e)))
    · rcases h.only q hq with h | h | h
      · exact .inl h
      · exact .inr (.inl (List.mem_append_left _ h))
      · exact .inr (.inr h)
  closed := by
    intro hc
    obtain ⟨hc', hT⟩ := h.closed hc
    have hk : ∀ q ∈ T ++ [(a, b)], q ∈ Memo.keys ((a, b, r) :: M') := by
      intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · rcases hT q hq with h' | h'
        · exact List.mem_cons_of_mem _ (h.mono q h')
        · exact List.mem_cons_of_mem _ (h.kept q h')
      · simp only [List.mem_singleton] at hq; subst hq; exact List.mem_cons_self
    refine ⟨fun a' b' r' he r'' L ht q hq => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 he with e | he
      · cases e
        rw [htr r'' L ht] at hq
        exact hk q hq
      · exact List.mem_cons_of_mem _ (hc' a' b' r' he r'' L ht q hq)
    · rcases List.mem_append.1 hq with hq | hq
      · rcases hT q hq with h' | h'
        · exact .inl h'
        · exact .inr (List.mem_append_left _ h')
      · exact .inr (List.mem_append_right _ hq)

/-- Recording a free application (leaf or stem function). -/
theorem Dispatches.recordFree {M : Memo} {a b r : Tree} (hf : ∀ u v, a ≠ fork u v)
    (htr : ∀ r' L, EvalDispT a b r' L → L = []) : Dispatches M ((a, b, r) :: M) [] [] where
  nodup := List.nodup_nil
  mem := fun _ h => by cases h
  fresh := fun _ h => by cases h
  kept := fun _ h => by cases h
  mono := fun q hq => List.mem_cons_of_mem _ hq
  only := by
    intro q hq
    rcases List.mem_cons.1 hq with e | hq
    · subst e; exact .inr (.inr hf)
    · exact .inl hq
  closed := by
    intro hc
    refine ⟨fun a' b' r' he r'' L ht q hq => ?_, fun _ h => by cases h⟩
    rcases List.mem_cons.1 he with e | he
    · cases e; rw [htr r'' L ht] at hq; cases hq
    · exact List.mem_cons_of_mem _ (hc a' b' r' he r'' L ht q hq)

/-- The charged applications of disp's run of `a` at position `p`: none if `p`
reads off the function `a`. -/
def Pos.trim : Pos → Tree → List (Tree × Tree) → List (Tree × Tree)
  | .app, _, L => L
  | .branch, x, L => kl x L

theorem Pos.trim_of (p : Pos) {a : Tree} (L : List (Tree × Tree)) (h : isKLit a = false) :
    p.trim a L = L := by
  cases p <;> simp [Pos.trim, kl, h]

theorem Pos.mem_trim {p : Pos} {a : Tree} {L : List (Tree × Tree)} {q : Tree × Tree}
    (h : q ∈ p.trim a L) : q ∈ L := by
  cases p
  · exact h
  · exact (mem_kl h).1

theorem Dispatches.trim {p : Pos} {M M' : Memo} {a : Tree} {L D : List (Tree × Tree)}
    (h : Dispatches M M' L D) (ha : isKLit a = false) : Dispatches M M' (p.trim a L) D := by
  rwa [Pos.trim_of p L ha]

/-- **The bookkeeping of a memoizing run.** From a correct table, a memoizing
run of `a b` at count `n` dispatches a list `D` of `n` charged applications
without repetitions, all among those disp's run charges (`Dispatches`). -/
theorem EvalMS.dispatches {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (h : EvalMS p M a b r n M') {r' : Tree} {L : List (Tree × Tree)} (ht : EvalDispT a b r' L) :
    ∃ D, D.length = n ∧ Dispatches M M' (p.trim a L) D := by
  induction h generalizing r' L with
  | lit => exact ⟨[], rfl, Dispatches.none fun _ q hq => by simp [Pos.trim, kl, isKLit] at hq⟩
  | hit _ hm => exact ⟨[], rfl, Dispatches.none fun hc q hq => hc _ _ _ hm _ _ ht q (Pos.mem_trim hq)⟩
  | leaf _ =>
    cases ht
    exact ⟨[], rfl, (Dispatches.recordFree (fun _ _ e => by cases e)
      (fun _ _ h => by cases h; rfl)).trim (by rfl)⟩
  | stem _ =>
    cases ht
    exact ⟨[], rfl, (Dispatches.recordFree (fun _ _ e => by cases e)
      (fun _ _ h => by cases h; rfl)).trim (by rfl)⟩
  | k hm =>
    cases ht
    exact ⟨_, rfl, Dispatches.record (T := []) (Dispatches.none fun _ _ h => by cases h)
      (Memo.miss_iff.1 hm) (fun h => by cases h) (fun _ _ h => by cases h; rfl)⟩
  | tleaf hm =>
    cases ht
    exact ⟨_, rfl, (Dispatches.record (T := []) (Dispatches.none fun _ _ h => by cases h)
      (Memo.miss_iff.1 hm) (fun h => by cases h) (fun _ _ h => by cases h; rfl)).trim (by rfl)⟩
  | @sk p M M1 x y z w n hm h1 ih =>
    cases ht with
    | sk ht1 =>
      obtain ⟨D1, e1, d1⟩ := ih hM ht1
      refine ⟨D1 ++ [(fork (Tree.stem x) y, z)], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      refine Dispatches.trim (Dispatches.record d1 (Memo.miss_iff.1 hm) ?_ ?_) (by rfl)
      · exact (EvalDispT.sk (y := y) ht1).self_not_mem
          (fun q hq => by obtain ⟨hq, e⟩ := mem_kl hq; rw [e]; exact ht1.subTraces q hq)
      · intro r' L h; exact ((EvalDispT.sk ht1).det h).2.symm
    | s ht1 hne _ _ => exact absurd (EvalD.det (h1.evalD hM).1 ht1.evalD).symm (hne _)
  | @s p M M1 M2 M3 x y z xz yz r n1 n2 n3 hm h1 hne h2 h3 ih1 ih2 ih3 =>
    cases ht with
    | sk ht1 => exact absurd (EvalD.det (h1.evalD hM).1 ht1.evalD) (hne _)
    | s ht1 _ ht2 ht3 =>
      have hM1 := (h1.evalD hM).2
      have hM2 := (h2.evalD hM1).2
      have e1 := EvalD.det (h1.evalD hM).1 ht1.evalD
      have e2 := EvalD.det (h2.evalD hM1).1 ht2.evalD
      subst e1 e2
      obtain ⟨D1, f1, d1⟩ := ih1 hM ht1
      obtain ⟨D2, f2, d2⟩ := ih2 hM1 ht2
      obtain ⟨D3, f3, d3⟩ := ih3 hM2 ht3
      have kT : ∀ {x z r : Tree} {L : List (Tree × Tree)}, EvalDispT x z r L →
          SubTraces (kl x L) := fun h q hq => by
        obtain ⟨hq, e⟩ := mem_kl hq; rw [e]; exact h.subTraces q hq
      refine ⟨D1 ++ D2 ++ D3 ++ [(fork (Tree.stem x) y, z)], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      refine Dispatches.trim (Dispatches.record ((d1.append d2 ?_).append d3 ?_)
        (Memo.miss_iff.1 hm) ?_ ?_) (by rfl)
      · exact fun q hq => ht2.fork_head q (Pos.mem_trim hq)
      · exact fun q hq => ht3.fork_head q hq
      · exact (EvalDispT.s ht1 hne ht2 ht3).self_not_mem (((kT ht1).append (kT ht2)).append
          ht3.subTraces)
      · intro r' L h; exact ((EvalDispT.s ht1 hne ht2 ht3).det h).2.symm
  | @tstem p M M1 w x y u r n hm h1 ih =>
    cases ht with
    | tstem ht1 =>
      obtain ⟨D1, e1, d1⟩ := ih hM ht1
      refine ⟨D1 ++ [(fork (fork w x) y, Tree.stem u)], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      refine Dispatches.trim (Dispatches.record d1 (Memo.miss_iff.1 hm) ?_ ?_) (by rfl)
      · exact (EvalDispT.tstem (w := w) (y := y) ht1).self_not_mem ht1.subTraces
      · intro r' L h; exact ((EvalDispT.tstem ht1).det h).2.symm
  | @tfork p M M1 M2 w x y u v yu r n1 n2 hm h1 h2 ih1 ih2 =>
    cases ht with
    | tfork ht1 ht2 =>
      have hM1 := (h1.evalD hM).2
      have e1 := EvalD.det (h1.evalD hM).1 ht1.evalD
      subst e1
      obtain ⟨D1, f1, d1⟩ := ih1 hM ht1
      obtain ⟨D2, f2, d2⟩ := ih2 hM1 ht2
      refine ⟨D1 ++ D2 ++ [(fork (fork w x) y, fork u v)], by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
      refine Dispatches.trim (Dispatches.record (d1.append d2 ?_) (Memo.miss_iff.1 hm) ?_ ?_)
        (by rfl)
      · exact fun q hq => ht2.fork_head q hq
      · exact (EvalDispT.tfork (w := w) (x := x) ht1 ht2).self_not_mem
          (ht1.subTraces.append ht2.subTraces)
      · intro r' L h; exact ((EvalDispT.tfork ht1 ht2).det h).2.symm

/-- **Closed tables stay closed**: a memoizing run from a closed correct table
leaves a closed table. -/
theorem EvalMS.closed {p : Pos} {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (hc : M.Closed) (h : EvalMS p M a b r n M') : M'.Closed := by
  obtain ⟨m, hd⟩ := (h.evalD hM).1.disp
  obtain ⟨L, ht, _⟩ := hd.trace
  obtain ⟨D, _, d⟩ := h.dispatches hM ht
  exact (d.closed hc).1

/-- The number of distinct applications in `L` that the table `M` has no entry for. -/
def Memo.fresh (M : Memo) (L : List (Tree × Tree)) : Nat :=
  (distinct (L.filter fun q => q ∉ M.keys)).length

/-- **Each charged application is dispatched at most once.** From a correct
table `M`, the count of a memoizing run is at most the number of distinct
applications charged by disp's run that `M` has no entry for. -/
theorem EvalMS.le_fresh {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (h : EvalMS .app M a b r n M') {r' : Tree} {L : List (Tree × Tree)}
    (ht : EvalDispT a b r' L) : n ≤ M.fresh L := by
  obtain ⟨D, rfl, d⟩ := h.dispatches hM ht
  exact List.Nodup.length_le_of_subset d.nodup fun q hq =>
    mem_distinct.2 (List.mem_filter.2 ⟨d.mem q hq, by simpa using d.fresh q hq⟩)

/-- **From a closed table the bound is exact**: the count is the number of
distinct charged applications that the table has no entry for. -/
theorem EvalMS.eq_fresh {M M' : Memo} {a b r : Tree} {n : Nat} (hM : MemoOK M)
    (hc : M.Closed) (h : EvalMS .app M a b r n M') {r' : Tree} {L : List (Tree × Tree)}
    (ht : EvalDispT a b r' L) : n = M.fresh L := by
  refine Nat.le_antisymm (h.le_fresh hM ht) ?_
  obtain ⟨D, rfl, d⟩ := h.dispatches hM ht
  refine List.Nodup.length_le_of_subset (nodup_distinct _) fun q hq => ?_
  obtain ⟨hqL, hqk⟩ := List.mem_filter.1 (mem_distinct.1 hq)
  rcases (d.closed hc).2 q hqL with h' | h'
  · simp only [decide_eq_true_eq] at hqk; exact absurd h' hqk
  · exact h'

/-- **From the empty table, the memoizing evaluator's count is the number of
distinct applications disp's run charges.** -/
theorem EvalMS.nil_distinct {M' : Memo} {a b r : Tree} {n : Nat}
    (h : EvalMS .app [] a b r n M') {r' : Tree} {L : List (Tree × Tree)}
    (ht : EvalDispT a b r' L) : n = (distinct L).length := by
  rw [h.eq_fresh MemoOK.nil Memo.closed_nil ht]
  simp only [Memo.fresh, Memo.keys, List.map_nil, List.not_mem_nil, not_false_eq_true,
    decide_true]
  rw [List.filter_eq_self.2 fun _ _ => rfl]

/-- A closed table is needed for equality. The table holding only the result of
`△ (△ memoEx) memoEx` on `△` is correct, and answers that application at count
0, but disp's run charges one application the table lacks. -/
theorem memo_closed_needed :
    MemoOK [(fork (stem memoEx) memoEx, leaf, stem leaf)] ∧
    EvalMS .app [(fork (stem memoEx) memoEx, leaf, stem leaf)] (fork (stem memoEx) memoEx) leaf
      (stem leaf) 0 [(fork (stem memoEx) memoEx, leaf, stem leaf)] ∧
    EvalDispT (fork (stem memoEx) memoEx) leaf (stem leaf)
      [(memoEx, leaf), (memoEx, leaf), (fork (stem memoEx) memoEx, leaf)] ∧
    Memo.fresh [(fork (stem memoEx) memoEx, leaf, stem leaf)]
      [(memoEx, leaf), (memoEx, leaf), (fork (stem memoEx) memoEx, leaf)] = 1 ∧
    ¬ Memo.Closed [(fork (stem memoEx) memoEx, leaf, stem leaf)] := by
  have hD : EvalD (fork (stem memoEx) memoEx) leaf (stem leaf) :=
    .s (.tleaf _ _ _) (fun _ h => by cases h) (.tleaf _ _ _) (.leaf _)
  have hM := MemoOK.nil.cons hD
  have hr : EvalMS .app [(fork (stem memoEx) memoEx, leaf, stem leaf)] (fork (stem memoEx) memoEx)
      leaf (stem leaf) 0 [(fork (stem memoEx) memoEx, leaf, stem leaf)] :=
    .hit (fun e => nomatch e) List.mem_cons_self
  have ht : EvalDispT (fork (stem memoEx) memoEx) leaf (stem leaf)
      [(memoEx, leaf), (memoEx, leaf), (fork (stem memoEx) memoEx, leaf)] :=
    .s (.tleaf _ _ _) (fun _ h => by cases h) (.tleaf _ _ _) (.leaf _)
  have hf : Memo.fresh [(fork (stem memoEx) memoEx, leaf, stem leaf)]
      [(memoEx, leaf), (memoEx, leaf), (fork (stem memoEx) memoEx, leaf)] = 1 := by decide
  refine ⟨hM, hr, ht, hf, fun hc => ?_⟩
  have := hr.eq_fresh hM hc ht
  rw [hf] at this
  exact absurd this (by decide)

/-- A triage that sends itself to itself, `memoIdem memoIdem = memoIdem`, in
two charged steps. -/
def memoIdem : Tree := fork (fork leaf leaf) (fork leaf (stem (fork leaf leaf)))

/-- `memoTower (k + 1)` is an S step whose two branches are both `memoTower k`:
applied to `z`, disp applies `memoTower k` to `z` twice. -/
def memoTower : Nat → Tree
  | 0 => fork leaf memoIdem
  | k + 1 => fork (stem (memoTower k)) (memoTower k)

theorem memoIdem_disp : EvalDisp memoIdem memoIdem memoIdem 2 :=
  .tfork (.k _ _) (.stem _ _)

theorem memoTower_disp (k : Nat) :
    EvalDisp (memoTower (k + 1)) leaf memoIdem (3 * 2 ^ (k + 1) - 3) := by
  have hne : ∀ w, memoIdem ≠ fork leaf w := fun _ h => by cases h
  induction k with
  | zero => exact .s (.k _ _) hne (.k _ _) memoIdem_disp
  | succ k ih =>
    have h := EvalDisp.s ih hne ih memoIdem_disp
    have hk : isKLit (memoTower (k + 1)) = false := rfl
    have e : kc (memoTower (k + 1)) (3 * 2 ^ (k + 1) - 3) +
        kc (memoTower (k + 1)) (3 * 2 ^ (k + 1) - 3) + 2 + 1 = 3 * 2 ^ (k + 1 + 1) - 3 := by
      simp only [kc, hk, Bool.false_eq_true, ite_false]
      have := Nat.one_le_two_pow (n := k + 1)
      rw [Nat.pow_succ 2 (k + 1)]
      omega
    exact e ▸ h

theorem memoTower_memo (k : Nat) :
    ∃ M', EvalMS .app [] (memoTower (k + 1)) leaf memoIdem (k + 3) M' ∧
      (memoIdem, memoIdem, memoIdem) ∈ M' := by
  have hne : ∀ w, memoIdem ≠ fork leaf w := fun _ h => by cases h
  have m0 : ∀ a b, Miss (Memo.Has []) a b := fun _ _ _ h => by cases h
  induction k with
  | zero =>
    have hI : EvalMS .app [] memoIdem memoIdem memoIdem 2
        [(memoIdem, memoIdem, memoIdem), (stem (fork leaf leaf), fork leaf (stem (fork leaf leaf)),
          memoIdem), (fork leaf (stem (fork leaf leaf)), fork leaf leaf, stem (fork leaf leaf))] :=
      .tfork (m0 _ _) (.k (m0 _ _)) (.stem (fun _ h => by simp [Memo.Has] at h))
    exact ⟨_, .s (m0 _ _) .lit hne .lit hI, List.mem_cons_of_mem _ (hI.mem fun e => nomatch e)⟩
  | succ k ih =>
    obtain ⟨M, h, hm⟩ := ih
    have hk : isKLit (memoTower (k + 1)) = false := rfl
    have hb := h.repos (q := .branch) (fun e => nomatch e) (fun _ => hk)
    exact ⟨_, .s (m0 _ _) hb hne (.hit (fun _ => hk) (h.mem fun e => nomatch e))
      (.hit (fun e => nomatch e) hm), List.mem_cons_of_mem _ hm⟩

/-- **Memoization can collapse exponential work.** Applied to `△`,
`memoTower (k + 1)` counts `k + 3` from the empty memo table (and nothing
else), while disp's count without the memo is `3 · 2^(k+1) − 3`: the run charges that many
applications, of which `k + 3` are distinct. -/
theorem memo_tower (k : Nat) :
    (∃ M', EvalMS .app [] (memoTower (k + 1)) leaf memoIdem (k + 3) M') ∧
    (∀ r n M', EvalMS .app [] (memoTower (k + 1)) leaf r n M' → n = k + 3) ∧
    EvalDisp (memoTower (k + 1)) leaf memoIdem (3 * 2 ^ (k + 1) - 3) ∧
    ∃ L, EvalDispT (memoTower (k + 1)) leaf memoIdem L ∧ L.length = 3 * 2 ^ (k + 1) - 3 ∧
      (distinct L).length = k + 3 := by
  obtain ⟨M', h, _⟩ := memoTower_memo k
  obtain ⟨L, ht, e⟩ := (memoTower_disp k).trace
  exact ⟨⟨M', h⟩, fun r n M'' h' => ((EvalMS.det MemoOK.nil h h').2.1).symm, memoTower_disp k,
    L, ht, e, (h.nil_distinct ht).symm⟩

/-- The previous model of the memo, kept for comparison only: it ran an S branch
written `△ △ v` like any other application, charging it nothing (`kc`) but
looking it up and recording it in the table. -/
inductive EvalMSRec : Memo → Tree → Tree → Tree → Nat → Memo → Prop where
  | hit {M a b r} : (a, b, r) ∈ M → EvalMSRec M a b r 0 M
  | leaf {M z} : Miss M.Has leaf z → EvalMSRec M leaf z (stem z) 0 ((leaf, z, stem z) :: M)
  | stem {M u z} : Miss M.Has (stem u) z →
      EvalMSRec M (stem u) z (fork u z) 0 ((stem u, z, fork u z) :: M)
  | k {M y z} : Miss M.Has (fork leaf y) z →
      EvalMSRec M (fork leaf y) z y 1 ((fork leaf y, z, y) :: M)
  | sk {M M1 x y z w n} : Miss M.Has (fork (stem x) y) z →
      EvalMSRec M x z (fork leaf w) n M1 →
      EvalMSRec M (fork (stem x) y) z w (kc x n + 1) ((fork (stem x) y, z, w) :: M1)
  | s {M M1 M2 M3 x y z xz yz r n1 n2 n3} : Miss M.Has (fork (stem x) y) z →
      EvalMSRec M x z xz n1 M1 → (∀ w, xz ≠ fork leaf w) →
      EvalMSRec M1 y z yz n2 M2 → EvalMSRec M2 xz yz r n3 M3 →
      EvalMSRec M (fork (stem x) y) z r (kc x n1 + kc y n2 + n3 + 1)
        ((fork (stem x) y, z, r) :: M3)
  | tleaf {M w x y} : Miss M.Has (fork (fork w x) y) leaf →
      EvalMSRec M (fork (fork w x) y) leaf w 1 ((fork (fork w x) y, leaf, w) :: M)
  | tstem {M M1 w x y u r n} : Miss M.Has (fork (fork w x) y) (stem u) →
      EvalMSRec M x u r n M1 →
      EvalMSRec M (fork (fork w x) y) (stem u) r (n + 1) ((fork (fork w x) y, stem u, r) :: M1)
  | tfork {M M1 M2 w x y u v yu r n1 n2} : Miss M.Has (fork (fork w x) y) (fork u v) →
      EvalMSRec M y u yu n1 M1 → EvalMSRec M1 yu v r n2 M2 →
      EvalMSRec M (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)
        ((fork (fork w x) y, fork u v, r) :: M2)

/-- The S step `△ (△ (△ △ K)) (△ △ K)`, with `K = △ △`: both branches are
written `△ △ K` and are read off. -/
def memoSkipS : Tree := fork (stem (fork leaf (stem leaf))) (fork leaf (stem leaf))

/-- **The effect of not recording skipped branches.** Applying the triage
`△ (△ △ △) memoSkipS` to `△ △ △` runs `memoSkipS △`, whose two branches
`(△ △ K) △` disp reads off, and then dispatches the K application
`(△ △ K) △` itself. The memoizing evaluator counts 3, which is disp's count and
the number of distinct charged applications; this is its only count. The
previous model recorded the skipped branch, answered the later K application
from the table, and counted 2. -/
theorem memo_skip :
    (∃ M', EvalMS .app [] (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf) 3 M') ∧
    (∀ r n M', EvalMS .app [] (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) r n M' →
      n = 3) ∧
    EvalDisp (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf) 3 ∧
    EvalDispT (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf)
      [(memoSkipS, leaf), (fork leaf (stem leaf), leaf),
        (fork (fork leaf leaf) memoSkipS, fork leaf leaf)] ∧
    (∃ M', EvalMSRec [] (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf) 2 M') := by
  have m0 : ∀ a b, Miss (Memo.Has []) a b := fun _ _ _ h => by cases h
  have hne : ∀ w, stem leaf ≠ fork leaf w := fun _ h => by cases h
  have hS : EvalMS .app [] memoSkipS leaf (fork leaf (stem leaf)) 1
      [(memoSkipS, leaf, fork leaf (stem leaf)), (stem leaf, stem leaf, fork leaf (stem leaf))] :=
    .s (m0 _ _) .lit hne .lit (.stem (m0 _ _))
  have hK : EvalMS .app [(memoSkipS, leaf, fork leaf (stem leaf)),
      (stem leaf, stem leaf, fork leaf (stem leaf))] (fork leaf (stem leaf)) leaf (stem leaf) 1
      [(fork leaf (stem leaf), leaf, stem leaf), (memoSkipS, leaf, fork leaf (stem leaf)),
        (stem leaf, stem leaf, fork leaf (stem leaf))] :=
    .k (fun _ h => by simp [Memo.Has, memoSkipS] at h)
  have hr : EvalMS .app [] (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf) 3 _ :=
    .tfork (m0 _ _) hS hK
  have ht : EvalDispT (fork (fork leaf leaf) memoSkipS) (fork leaf leaf) (stem leaf)
      [(memoSkipS, leaf), (fork leaf (stem leaf), leaf),
        (fork (fork leaf leaf) memoSkipS, fork leaf leaf)] :=
    .tfork (.s (.k _ _) hne (.k _ _) (.stem _ _)) (.k _ _)
  have hR1 : EvalMSRec [] (fork leaf (stem leaf)) leaf (stem leaf) 1
      [(fork leaf (stem leaf), leaf, stem leaf)] := .k (m0 _ _)
  have hRS : EvalMSRec [] memoSkipS leaf (fork leaf (stem leaf)) 1
      [(memoSkipS, leaf, fork leaf (stem leaf)), (stem leaf, stem leaf, fork leaf (stem leaf)),
        (fork leaf (stem leaf), leaf, stem leaf)] :=
    .s (m0 _ _) hR1 hne (.hit List.mem_cons_self)
      (.stem (fun _ h => by simp [Memo.Has] at h))
  refine ⟨⟨_, hr⟩, fun r n M' h => ((EvalMS.det MemoOK.nil hr h).2.1).symm, ht.evalDisp, ht,
    ⟨_, .tfork (m0 _ _) hRS (.hit (by simp))⟩⟩

/-! ## Duplicators -/

/-- Evaluation that charges each essential copy the size of the value it
copies and each routing copy nothing: the duplication cost in a net that
simplifies a duplicator with an erased output. As in `EvalE`, an S step is
charged exactly when neither branch ignores the argument, so the cost is
determined (`EvalW.det`). -/
inductive EvalW : Tree → Tree → Tree → Nat → Prop where
  | leaf (z) : EvalW leaf z (stem z) 0
  | stem (u z) : EvalW (stem u) z (fork u z) 0
  | k (y z) : EvalW (fork leaf y) z y 0
  | s {x y z xz yz r n1 n2 n3} : ¬ Ignores x → ¬ Ignores y →
      EvalW x z xz n1 → EvalW y z yz n2 → EvalW xz yz r n3 →
      EvalW (fork (stem x) y) z r (n1 + n2 + n3 + size z)
  | sr {x y z xz yz r n1 n2 n3} : Ignores x ∨ Ignores y →
      EvalW x z xz n1 → EvalW y z yz n2 → EvalW xz yz r n3 →
      EvalW (fork (stem x) y) z r (n1 + n2 + n3)
  | tleaf (w x y) : EvalW (fork (fork w x) y) leaf w 0
  | tstem {w x y u r n} : EvalW x u r n → EvalW (fork (fork w x) y) (stem u) r n
  | tfork {w x y u v yu r n1 n2} :
      EvalW y u yu n1 → EvalW yu v r n2 → EvalW (fork (fork w x) y) (fork u v) r (n1 + n2)

theorem EvalW.eval {a b r : Tree} {n : Nat} (h : EvalW a b r n) : Eval a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | sr _ _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **The duplication cost is determined**: the result and the cost are
functions of the two trees. -/
theorem EvalW.det {a b r r' : Tree} {n n' : Nat} (h : EvalW a b r n) (h' : EvalW a b r' n') :
    r = r' ∧ n = n' := by
  induction h generalizing r' n' with
  | leaf z => cases h'; exact ⟨rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl⟩
  | s hx hy _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s _ _ h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
    | sr hig => exact (hig.elim hx hy).elim
  | sr hig _ _ _ ih1 ih2 ih3 =>
    cases h' with
    | s hx hy => exact (hig.elim hx hy).elim
    | sr _ h1 h2 h3 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e1 e1' e2 e2'
      obtain ⟨e3, e3'⟩ := ih3 h3
      subst e3 e3'
      exact ⟨rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 => exact ih h1
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, e1'⟩ := ih1 h1
      subst e1 e1'
      obtain ⟨e2, e2'⟩ := ih2 h2
      subst e2 e2'
      exact ⟨rfl, rfl⟩

/-- **Every strict evaluation has a duplication cost.** -/
theorem Eval.evalW {a b r : Tree} (h : Eval a b r) : ∃ n, EvalW a b r n := by
  induction h with
  | leaf z => exact ⟨0, .leaf z⟩
  | stem u z => exact ⟨0, .stem u z⟩
  | k y z => exact ⟨0, .k y z⟩
  | @s x y z _ _ _ _ _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    obtain ⟨n3, h3⟩ := ih3
    by_cases hig : Ignores x ∨ Ignores y
    · exact ⟨_, .sr hig h1 h2 h3⟩
    · exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) h1 h2 h3⟩
  | tleaf w x y => exact ⟨0, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n, .tstem h⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    exact ⟨_, .tfork h1 h2⟩

/-- An evaluation with no essential copy has no duplication cost. -/
theorem EvalE.evalW_zero {a b r : Tree} {n : Nat} (h : EvalE a b r n) (h0 : n = 0) :
    EvalW a b r 0 := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ _ _ _ _ _ => omega
  | sr hig _ _ _ ih1 ih2 ih3 =>
    have := EvalW.sr hig (ih1 (by omega)) (ih2 (by omega)) (ih3 (by omega))
    simpa using this
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem (ih h0)
  | @tfork w x _ _ _ _ _ _ _ _ _ ih1 ih2 =>
    have := EvalW.tfork (w := w) (x := x) (ih1 (by omega)) (ih2 (by omega))
    simpa using this

namespace Expr
variable {V : Type}

/-- Evaluation of an expression with its duplication cost. -/
inductive EvW (ρ : V → Tree) : Expr V → Tree → Nat → Prop where
  | var (x) : EvW ρ (var x) (ρ x) 0
  | const (t) : EvW ρ (const t) t 0
  | app {e1 e2 a b r n1 n2 n3} : EvW ρ e1 a n1 → EvW ρ e2 b n2 → EvalW a b r n3 →
      EvW ρ (app e1 e2) r (n1 + n2 + n3)

theorem EvE.evW_zero {ρ : V → Tree} {e : Expr V} {r : Tree} {n : Nat} (h : EvE ρ e r n)
    (h0 : n = 0) : EvW ρ e r 0 := by
  induction h with
  | var x => exact .var x
  | const t => exact .const t
  | app _ _ h3 ih1 ih2 =>
    have := EvW.app (ih1 (by omega)) (ih2 (by omega)) (h3.evalW_zero (by omega))
    simpa using this

theorem idTri_evalW (v : Tree) : EvalW (fork (fork leaf leaf) leaf) v v 0 := by
  cases v with
  | leaf => exact .tleaf _ _ _
  | stem u => exact .tstem (.leaf u)
  | fork u w => exact .tfork (.leaf u) (.stem u w)

/-- **A compiled closure's duplication cost**: at least its body's, and at
most its body's plus the size of its argument once for each application node
that uses the variable on both sides. By `EvalW.det` the cost `m` is exact;
the upper bound can be strict (`lamA_dupcost_strict`). -/
theorem lamA_dupcost {ρ : V → Tree} : ∀ {e : Expr (Option V)} {v r : Tree} {n : Nat},
    EvW (ext ρ v) e r n →
      ∃ m, EvalW (lamA ρ e) v r m ∧ n ≤ m ∧ m ≤ n + ecopies e * size v := by
  intro e
  induction e with
  | var x =>
    intro v r n h
    cases x with
    | none => cases h; exact ⟨0, idTri_evalW v, Nat.le_refl _, Nat.zero_le _⟩
    | some x => cases h; exact ⟨0, .k _ _, Nat.le_refl _, Nat.zero_le _⟩
  | const a =>
    intro v r n h
    cases h
    exact ⟨0, .k _ _, Nat.le_refl _, Nat.zero_le _⟩
  | app p q ihp ihq =>
    intro v r n h
    cases h with
    | @app _ _ a b _ n1 n2 n3 h1 h2 h3 =>
      obtain ⟨m1, hp, l1, u1⟩ := ihp h1
      obtain ⟨m2, hq, l2, u2⟩ := ihq h2
      have hge : ecopies p * size v + ecopies q * size v ≤ ecopies (app p q) * size v := by
        rw [← Nat.add_mul]
        apply Nat.mul_le_mul_right
        simp only [ecopies]; split <;> omega
      by_cases hig : Ignores (lamA ρ p) ∨ Ignores (lamA ρ q)
      · exact ⟨_, .sr hig hp hq h3, by omega, by omega⟩
      · have he : ecopies (app p q) * size v
            = ecopies p * size v + ecopies q * size v + size v := by
          simp only [ecopies, ite_eq_left (occ_pos_of_not_ignores hig), Nat.add_mul,
            Nat.one_mul]
        exact ⟨_, .s (fun hx => hig (.inl hx)) (fun hy => hig (.inr hy)) hp hq h3,
          by omega, by omega⟩

/-- **The bound of `lamA_dupcost` can be strict.** For the body `p p` of
`Tree.RoutingShare`, which pays nothing for duplication and uses the variable
on both sides of one application node, the bound is `size △ = 1`, but the
compiled closure pays nothing, and no other cost is possible. -/
theorem lamA_dupcost_strict :
    EvW (ext ρ0 leaf) RoutingShare.e (stem leaf) 0 ∧
      ecopies RoutingShare.e * size leaf = 1 ∧
      EvalW (lamA ρ0 RoutingShare.e) leaf (stem leaf) 0 ∧
      ∀ m, EvalW (lamA ρ0 RoutingShare.e) leaf (stem leaf) m → m = 0 := by
  have hc : EvalW (lamA ρ0 RoutingShare.e) leaf (stem leaf) 0 :=
    RoutingShare.e_closure.evalW_zero rfl
  exact ⟨RoutingShare.e_body.evW_zero rfl, by decide, hc, fun _ h => (h.det hc).2⟩

end Expr

/-- **A binder of grade at most 1 compiles to a closure that pays nothing for
duplication**: its duplication cost is exactly its body's (the cost is
determined, `EvalW.det`). -/
theorem Usage.graded_dupcost {Γ : List Usage.UTy} {b : Usage.Tm} {q : Usage.Gr} {A B : Usage.UTy}
    {U : Nat → Usage.Gr} (h : Usage.UTyped Γ (.lam b) (.arr q A B) U) (hq : q ≤ Usage.Gr.one)
    {ρ : Nat → Tree} {v r : Tree} {n : Nat} (hb : Expr.EvW (ext ρ v) (Usage.body b) r n) :
    EvalW (Expr.lamA ρ (Usage.body b)) v r n := by
  obtain ⟨m, hm, l, u⟩ := Expr.lamA_dupcost hb
  rw [Usage.lam_routes_only h hq, Nat.zero_mul, Nat.add_zero] at u
  exact (Nat.le_antisymm u l) ▸ hm

end Tree
end TreeCalculus
