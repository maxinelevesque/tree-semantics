/-
# Speculation that is cancelled when it is no longer needed

`Tree.Bounded` models speculation with fuel `k`: at an S node `△ (△ x) y z`,
`y z` runs alongside `x z` on disp's sequential evaluator with a budget of `k`
of disp's steps. When `x z` turns out to be a constant function, `y z` is not
needed, but that policy does not cancel the speculation: it runs to its budget
or to completion, and all of it, `specWork k y z`, is wasted (`EvalB.sk`).

This module models the policy that cancels it. The round model is lock-step:
from the S dispatch on, the speculation advances one of disp's steps per round,
and `x z` takes some number `t` of rounds. When `x z` returns a constant
function the speculation is cancelled, having performed
`min (specWork k y z) t` steps (`cancelWork`), and only these are wasted. A
branch `x` written as a constant function is read off for nothing (disp's
`kc`), so then `t = 0` and nothing is wasted. When `y z` is needed nothing is
cancelled, and the policy is `EvalB`'s (`sFast`, `sSlow`).

How `t` is measured is a choice, recorded as a `Clock`:
* `Clock.disp`: `t` is disp's count for `x z` (`kc x n`), the time `x z`
  takes on disp's sequential evaluator. It ignores how the policy itself runs
  `x z` (its parallelism and its own waste); it is the clock of a model in
  which the needed computation advances one step of disp's count per round.
* `Clock.span`: `t` is the span of the cost graph of the policy's own run of
  `x z` (with its inner speculations cancelled in the same way), the number of
  rounds `x z` takes when every ready step runs in its round. This is the
  honest clock for a parallel scheduler with enough cores: the speculation
  chain then never lengthens the span at a discarded node.
Every result below holds for both clocks.

* `Clock`, `Clock.time`              the two ways of timing `x z`
* `cancelWork`, `cancelWork_eq`      the work of a cancelled speculation, `min (specWork k y z) t`;
                                     it is the speculation under the budget `min k t`
* `cancelWorkC`, `cancelWorkC_eq`    computed by `Tree.Budget`'s evaluator
* `span_discard_spanClock`           on the span clock the cancelled chain never lengthens
                                     the span of a discarded node
* `EvalCancel`                       the cancelling policy, as a disp run with its cost graph and waste
* `EvalCancel.det`                   **the run is determined: result, graph and waste**
* `EvalCancel.evalD`                 it computes what disp computes
* `evalCancel_of_evalDisp`, `evalCancel_unique`, `evalCancel_iff_evalD`   **every disp run
                                     has exactly one cancelling run: the policy finishes
                                     exactly when disp's evaluator does**
* `EvalCancel.bounds`, `EvalCancel.work_eq`   **the work is disp's count plus the waste,
                                     which is at most `k` per fork**
* `EvalCancel.disp_time`             the disp clock reads disp's count
* `EvalCancel.le_evalB`, `cancel_le_bounded`   **against `EvalB`: same result, waste, work and
                                     span at most `EvalB`'s, the same number of forks**
* `cancel_schedule`                  Brent's bound for the unique run
* `runCancel`, `runCancel_sound`, `EvalCancel.runCancel`, `runCancel_iff`   a computable
                                     evaluator with structural fuel, exact for `EvalCancel`
* `cancel_readOff_diverges`          a divergent speculation beside a branch written as a
                                     constant function is cancelled at once: waste `0`, not `k`
* `cancel_saves`, `cancel_saves_computed`   **a divergent speculation cancelled when `x z`
                                     finishes: waste `min k 7` on the disp clock and
                                     `min k 4` on the span clock, against `EvalB`'s `k`**;
                                     at `k = 10` also by evaluation, where the disp clock's
                                     chain lengthens the span (`8` against `5`)

Not proved: as in `Tree.Bounded`, `EvalCancel` is a big-step relation whose
waste is fixed by a clock, not a small-step interleaving machine, and "finishes"
means that the unique run exists. It remains a round model on tree evaluation,
not disp's net scheduler. With finitely many cores (the `p + 1` of Brent's
bound) the round at which `x z` finishes depends on the schedule; neither clock
is that round, and a policy that cancels at it is not modelled. The two clocks
are not compared in general (only in the example). Speculated branches run
sequentially, so their own S nodes are not speculated on; a needed speculation
that was cut off is rerun from scratch, as in `EvalB`.
-/
import TreeCalculus.Budget

namespace TreeCalculus

theorem SP.chain_span : ∀ n, (SP.chain n).span = n
  | 0 => rfl
  | n + 1 => by simp [SP.chain, SP.span, SP.chain_span n]; omega

namespace Tree

theorem span_kg (x : Tree) (g : SP) : (kg x g).span = kc x g.span := by
  unfold kg kc; split <;> rfl

/-! ## Clocks and the work of a cancelled speculation -/

/-- How the time of the first branch `x z` is measured. -/
inductive Clock where
  /-- disp's count for `x z`: its time on disp's sequential evaluator. -/
  | disp
  /-- the span of the policy's cost graph for `x z`: its time when every ready
  step runs in its round. -/
  | span
  deriving DecidableEq

/-- The time of a run of `x z` with cost graph `g` and waste `v`, before the
K-literal shortcut: on the disp clock `g.work - v`, which is disp's count
(`EvalCancel.disp_time`); on the span clock `g.span`. -/
def Clock.time : Clock → SP → Nat → Nat
  | .disp, g, v => g.work - v
  | .span, g, _ => g.span

/-- The work of a speculation of `y z` under budget `k` that is cancelled after
`t` rounds: what it would perform uncancelled, `specWork k y z`, but no more
than `t`. -/
noncomputable def cancelWork (k t : Nat) (y z : Tree) : Nat := min (specWork k y z) t

/-- **Cancelling after `t` rounds is speculating under the budget `min k t`.** -/
theorem cancelWork_eq (k t : Nat) (y z : Tree) : cancelWork k t y z = specWork (min k t) y z := by
  unfold cancelWork
  by_cases hex : ∃ r n, EvalDisp y z r n
  · obtain ⟨r, n, hn⟩ := hex
    rw [specWork_of_evalDisp hn, specWork_of_evalDisp hn]
    omega
  · have hd : ∀ r n, ¬ EvalDisp y z r n := fun r n hn => hex ⟨r, n, hn⟩
    rw [specWork_of_diverges hd, specWork_of_diverges hd]

theorem cancelWork_le_specWork (k t : Nat) (y z : Tree) : cancelWork k t y z ≤ specWork k y z :=
  Nat.min_le_left _ _

theorem cancelWork_le_time (k t : Nat) (y z : Tree) : cancelWork k t y z ≤ t :=
  Nat.min_le_right _ _

/-- The work of a cancelled speculation, computed by disp's budgeted evaluator. -/
def cancelWorkC (k t : Nat) (y z : Tree) : Nat := specWorkC (min k t) y z

theorem cancelWorkC_eq (k t : Nat) (y z : Tree) : cancelWorkC k t y z = cancelWork k t y z := by
  rw [cancelWorkC, specWorkC_eq, cancelWork_eq]

/-- **On the span clock a cancelled speculation never lengthens the span**: the
discarded node's two branches have the span of the first branch alone. -/
theorem span_discard_spanClock (k : Nat) (x y z : Tree) (g : SP) (v : Nat) :
    (SP.par (kg x g) (SP.chain (cancelWork k (kc x (Clock.span.time g v)) y z))).span
      = (kg x g).span := by
  have := cancelWork_le_time k (kc x g.span) y z
  simp only [SP.span, SP.chain_span, span_kg, Clock.time]
  omega

/-! ## The cancelling policy -/

/-- A disp run under speculation with fuel `k`, cancelled when not needed and
timed by the clock `c`: `EvalCancel c k a b r g v` says that the policy applies
`a` to `b`, returns `r`, has the cost graph `g` (in disp's units) and wastes
`v` steps. It differs from `EvalB` only at a discarded speculation (`sk`). -/
inductive EvalCancel (c : Clock) (k : Nat) : Tree → Tree → Tree → SP → Nat → Prop where
  | leaf (z) : EvalCancel c k leaf z (stem z) .nil 0
  | stem (u z) : EvalCancel c k (stem u) z (fork u z) .nil 0
  | k (y z) : EvalCancel c k (fork leaf y) z y .step 0
  /-- `x z` is a constant function: `y z` is not needed. `x z` took
  `kc x (c.time g v)` rounds (nothing if `x` is written as a constant
  function); the speculation is cancelled then, having performed
  `cancelWork k (kc x (c.time g v)) y z` steps, all wasted. -/
  | sk {x y z w g v} : EvalCancel c k x z (fork leaf w) g v →
      EvalCancel c k (fork (stem x) y) z w
        (.seq .step (.par (kg x g) (SP.chain (cancelWork k (kc x (c.time g v)) y z))))
        (v + cancelWork k (kc x (c.time g v)) y z)
  /-- `y z` was needed and the speculation finished within the budget: as
  `EvalB.sFast`. -/
  | sFast {x y z xz yz r g1 g3 v1 v3 n2} : EvalCancel c k x z xz g1 v1 →
      (∀ w, xz ≠ fork leaf w) →
      EvalDisp y z yz n2 → kc y n2 ≤ k → EvalCancel c k xz yz r g3 v3 →
      EvalCancel c k (fork (stem x) y) z r
        (.seq .step (.seq (.par (kg x g1) (SP.chain (specWork k y z))) g3)) (v1 + v3)
  /-- `y z` was needed but the speculation did not finish within the budget:
  as `EvalB.sSlow`, its `k` steps are thrown away and `y z` is rerun. -/
  | sSlow {x y z xz yz r g1 g2 g3 v1 v2 v3} : EvalCancel c k x z xz g1 v1 →
      (∀ w, xz ≠ fork leaf w) →
      (∀ r' n, EvalDisp y z r' n → k < kc y n) →
      EvalCancel c k y z yz g2 v2 → EvalCancel c k xz yz r g3 v3 →
      EvalCancel c k (fork (stem x) y) z r
        (.seq .step (.seq (.par (kg x g1) (SP.chain (specWork k y z))) (.seq g2 g3)))
        (v1 + specWork k y z + v2 + v3)
  | tleaf (w x y) : EvalCancel c k (fork (fork w x) y) leaf w .step 0
  | tstem {w x y u r g v} : EvalCancel c k x u r g v →
      EvalCancel c k (fork (fork w x) y) (stem u) r (.seq .step g) v
  | tfork {w x y u v yu r g1 g2 v1 v2} :
      EvalCancel c k y u yu g1 v1 → EvalCancel c k yu v r g2 v2 →
      EvalCancel c k (fork (fork w x) y) (fork u v) r (.seq .step (.seq g1 g2)) (v1 + v2)

variable {c : Clock} {k : Nat}

/-- A branch written as a constant function wastes nothing. -/
theorem EvalCancel.kc_waste {x z r : Tree} {g : SP} {v : Nat} (h : EvalCancel c k x z r g v) :
    kc x v = v := by
  unfold kc
  split
  · rename_i hx
    cases x with
    | fork a b => cases a with
      | leaf => cases h; rfl
      | _ => simp [isKLit] at hx
    | _ => simp [isKLit] at hx
  · rfl

/-- **The run is determined.** The result, the cost graph and the waste are
functions of the clock, the fuel and the two trees. -/
theorem EvalCancel.det {a b r r' : Tree} {g g' : SP} {v v' : Nat} (h : EvalCancel c k a b r g v)
    (h' : EvalCancel c k a b r' g' v') : r = r' ∧ g = g' ∧ v = v' := by
  induction h generalizing r' g' v' with
  | leaf z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | k y z => cases h'; exact ⟨rfl, rfl, rfl⟩
  | sk _ ih =>
    cases h' with
    | sk h1 =>
      obtain ⟨e, f, f'⟩ := ih h1
      cases e; subst f f'
      exact ⟨rfl, rfl, rfl⟩
    | sFast h1 hne _ _ _ => exact absurd (ih h1).1.symm (hne _)
    | sSlow h1 hne _ _ _ => exact absurd (ih h1).1.symm (hne _)
  | sFast _ hne h2 hk _ ih1 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | sFast h1 _ h2' _ h3 =>
      obtain ⟨e1, f1, f1'⟩ := ih1 h1
      subst e1 f1 f1'
      obtain ⟨e2, _⟩ := h2.det h2'
      subst e2
      obtain ⟨e3, f3, f3'⟩ := ih3 h3
      subst e3 f3 f3'
      exact ⟨rfl, rfl, rfl⟩
    | sSlow _ _ hcut _ _ => have := hcut _ _ h2; omega
  | sSlow _ hne hcut _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | sFast _ _ h2' hk _ => have := hcut _ _ h2'; omega
    | sSlow h1 _ _ h2 h3 =>
      obtain ⟨e1, f1, f1'⟩ := ih1 h1
      subst e1 f1 f1'
      obtain ⟨e2, f2, f2'⟩ := ih2 h2
      subst e2 f2 f2'
      obtain ⟨e3, f3, f3'⟩ := ih3 h3
      subst e3 f3 f3'
      exact ⟨rfl, rfl, rfl⟩
  | tleaf w x y => cases h'; exact ⟨rfl, rfl, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, f, f'⟩ := ih h1
      subst e f f'
      exact ⟨rfl, rfl, rfl⟩
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, f1, f1'⟩ := ih1 h1
      subst e1 f1 f1'
      obtain ⟨e2, f2, f2'⟩ := ih2 h2
      subst e2 f2 f2'
      exact ⟨rfl, rfl, rfl⟩

/-- **The cancelling policy computes what disp computes.** -/
theorem EvalCancel.evalD {a b r : Tree} {g : SP} {v : Nat} (h : EvalCancel c k a b r g v) :
    EvalD a b r := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | sk _ ih => exact .sk ih
  | sFast _ hne h2 _ _ ih1 ih3 => exact .s ih1 hne h2.evalD ih3
  | sSlow _ hne _ _ _ ih1 ih2 ih3 => exact .s ih1 hne ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- **The work is disp's count plus the waste, and the waste is at most `k`
per fork.** -/
theorem EvalCancel.bounds {a b r : Tree} {g : SP} {v : Nat} (h : EvalCancel c k a b r g v) :
    ∃ n, EvalDisp a b r n ∧ g.work = n + v ∧ v ≤ k * g.pars := by
  induction h with
  | leaf z => exact ⟨0, .leaf z, by simp [SP.work], by simp⟩
  | stem u z => exact ⟨0, .stem u z, by simp [SP.work], by simp⟩
  | k y z => exact ⟨1, .k y z, by simp [SP.work], by simp⟩
  | @sk x y z w g v hx ih =>
    obtain ⟨n, hn, l1, l2⟩ := ih
    refine ⟨_, EvalDisp.sk (y := y) hn, ?_, ?_⟩
    · simp only [SP.work, work_kg, SP.chain_work, l1, kc_add, hx.kc_waste]
      omega
    · simp only [SP.pars, pars_kg, SP.chain_pars, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      have := specWork_le k y z
      have := cancelWork_le_specWork k (kc x (c.time g v)) y z
      have h1 := kc_mono x l2
      rw [kc_mul, hx.kc_waste] at h1
      omega
  | @sFast x y z xz yz r g1 g3 v1 v3 n2 hx hne h2 hk _ ih1 ih3 =>
    obtain ⟨n1, h1, a1, b1⟩ := ih1
    obtain ⟨n3, h3, a3, b3⟩ := ih3
    refine ⟨_, EvalDisp.s h1 hne h2 h3, ?_, ?_⟩
    · simp only [SP.work, work_kg, SP.chain_work, a1, a3, kc_add, hx.kc_waste,
        specWork_done h2 hk]
      omega
    · simp only [SP.pars, pars_kg, SP.chain_pars, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      have c1 := kc_mono x b1
      rw [kc_mul, hx.kc_waste] at c1
      omega
  | @sSlow x y z xz yz r g1 g2 g3 v1 v2 v3 hx hne hcut _ _ ih1 ih2 ih3 =>
    obtain ⟨n1, h1, a1, b1⟩ := ih1
    obtain ⟨n2, h2, a2, b2⟩ := ih2
    obtain ⟨n3, h3, a3, b3⟩ := ih3
    have hy := kc_of_ne_zero (x := y) (a := n2) (by have := hcut _ _ h2; omega)
    refine ⟨_, EvalDisp.s h1 hne h2 h3, ?_, ?_⟩
    · simp only [SP.work, work_kg, SP.chain_work, a1, a2, a3, kc_add, hx.kc_waste, hy]
      omega
    · simp only [SP.pars, pars_kg, SP.chain_pars, Nat.add_zero, Nat.mul_add, Nat.mul_one]
      have c1 := kc_mono x b1
      rw [kc_mul, hx.kc_waste] at c1
      have := specWork_le k y z
      omega
  | tleaf w x y => exact ⟨1, .tleaf w x y, by simp [SP.work], by simp⟩
  | tstem _ ih =>
    obtain ⟨n, hn, l1, l2⟩ := ih
    refine ⟨_, EvalDisp.tstem hn, ?_, ?_⟩ <;> simp only [SP.work, SP.pars, Nat.zero_add] <;> omega
  | tfork _ _ ih1 ih2 =>
    obtain ⟨n1, h1, a1, b1⟩ := ih1
    obtain ⟨n2, h2, a2, b2⟩ := ih2
    refine ⟨_, EvalDisp.tfork h1 h2, ?_, ?_⟩
    · simp only [SP.work]; omega
    · simp only [SP.pars, Nat.mul_add, Nat.zero_add]; omega

/-- The work is disp's count plus the waste, whatever count is given. -/
theorem EvalCancel.work_eq {a b r r' : Tree} {g : SP} {v n : Nat} (h : EvalCancel c k a b r g v)
    (hn : EvalDisp a b r' n) : g.work = n + v := by
  obtain ⟨n', hn', l, _⟩ := h.bounds
  obtain ⟨_, e⟩ := hn.det hn'
  subst e
  exact l

/-- **The disp clock reads disp's count**: for a run of `x z` with graph `g`
and waste `v`, `Clock.disp.time g v` is disp's count `n` for `x z`, so at a
discarded node the speculation is cancelled after `kc x n` rounds. -/
theorem EvalCancel.disp_time {a b r r' : Tree} {g : SP} {v n : Nat}
    (h : EvalCancel c k a b r g v) (hn : EvalDisp a b r' n) : Clock.disp.time g v = n := by
  simp only [Clock.time, h.work_eq hn]
  omega

/-- **Every run of disp's evaluator is a run of the cancelling policy**,
whatever the clock and the fuel. -/
theorem evalCancel_of_evalDisp {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ g v, EvalCancel c k a b r g v := by
  induction h with
  | leaf z => exact ⟨_, _, .leaf z⟩
  | stem u z => exact ⟨_, _, .stem u z⟩
  | k y z => exact ⟨_, _, .k y z⟩
  | sk _ ih =>
    obtain ⟨g, v, hg⟩ := ih
    exact ⟨_, _, .sk hg⟩
  | @s x y z xz yz r n1 n2 n3 _ hne h2 _ ih1 ih2 ih3 =>
    obtain ⟨g1, v1, h1⟩ := ih1
    obtain ⟨g2, v2, h2'⟩ := ih2
    obtain ⟨g3, v3, h3⟩ := ih3
    by_cases hk : kc y n2 ≤ k
    · exact ⟨_, _, .sFast h1 hne h2 hk h3⟩
    · refine ⟨_, _, .sSlow h1 hne (fun r' m hm => ?_) h2' h3⟩
      obtain ⟨_, e⟩ := h2.det hm
      subst e
      omega
  | tleaf w x y => exact ⟨_, _, .tleaf w x y⟩
  | tstem _ ih => obtain ⟨g, v, hg⟩ := ih; exact ⟨_, _, .tstem hg⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨g1, v1, h1⟩ := ih1
    obtain ⟨g2, v2, h2⟩ := ih2
    exact ⟨_, _, .tfork h1 h2⟩

/-- **Every run of disp's evaluator has exactly one cancelling run.** -/
theorem evalCancel_unique {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ g v, EvalCancel c k a b r g v ∧ ∀ g' v', EvalCancel c k a b r g' v' → g' = g ∧ v' = v := by
  obtain ⟨g, v, hg⟩ := evalCancel_of_evalDisp (c := c) (k := k) h
  exact ⟨g, v, hg, fun g' v' h' => let ⟨_, e1, e2⟩ := h'.det hg; ⟨e1, e2⟩⟩

/-- **The cancelling policy finishes exactly when disp's evaluator does, with
the same result.** -/
theorem evalCancel_iff_evalD {a b r : Tree} : (∃ g v, EvalCancel c k a b r g v) ↔ EvalD a b r :=
  ⟨fun ⟨_, _, h⟩ => h.evalD, fun h => let ⟨_, hn⟩ := h.disp; evalCancel_of_evalDisp hn⟩

/-! ## Against the policy that does not cancel -/

/-- **Cancelling never costs more.** For the same application, a cancelling
run and a run of `EvalB` (same fuel) have the same result; the cancelling run's
waste, work and span are at most `EvalB`'s, and both have the same number of
forks. -/
theorem EvalCancel.le_evalB {a b r r' : Tree} {g g' : SP} {v v' : Nat}
    (h : EvalCancel c k a b r g v) (h' : EvalB k a b r' g' v') :
    r = r' ∧ v ≤ v' ∧ g.work ≤ g'.work ∧ g.span ≤ g'.span ∧ g.pars = g'.pars := by
  induction h generalizing r' g' v' with
  | leaf z => cases h'; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | stem u z => cases h'; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | k y z => cases h'; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | @sk x y z w g v _ ih =>
    cases h' with
    | @sk _ _ _ _ gb vb h1 =>
      obtain ⟨e, l1, l2, l3, l4⟩ := ih h1
      cases e
      have s1 := cancelWork_le_specWork k (kc x (c.time g v)) y z
      have m1 := kc_mono x l2
      have m2 := kc_mono x l3
      refine ⟨rfl, by omega, ?_, ?_, ?_⟩
      · simp only [SP.work, work_kg, SP.chain_work]; omega
      · simp only [SP.span, span_kg, SP.chain_span]; omega
      · simp only [SP.pars, pars_kg, SP.chain_pars, l4]
    | sFast h1 hne _ _ _ => exact absurd (ih h1).1.symm (hne _)
    | sSlow h1 hne _ _ _ => exact absurd (ih h1).1.symm (hne _)
  | @sFast x y z xz yz r g1 g3 v1 v3 n2 _ hne h2 _ _ ih1 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | sFast h1 _ h2' _ h3 =>
      obtain ⟨e1, a1, b1, c1, d1⟩ := ih1 h1
      subst e1
      obtain ⟨e2, _⟩ := h2.det h2'
      subst e2
      obtain ⟨e3, a3, b3, c3, d3⟩ := ih3 h3
      have m1 := kc_mono x b1
      have m2 := kc_mono x c1
      refine ⟨e3, by omega, ?_, ?_, ?_⟩
      · simp only [SP.work, work_kg, SP.chain_work]; omega
      · simp only [SP.span, span_kg, SP.chain_span]; omega
      · simp only [SP.pars, pars_kg, SP.chain_pars, d1, d3]
    | sSlow _ _ hcut _ _ => have := hcut _ _ h2; omega
  | @sSlow x y z xz yz r g1 g2 g3 v1 v2 v3 _ hne hcut _ _ ih1 ih2 ih3 =>
    cases h' with
    | sk h1 => exact absurd (ih1 h1).1 (hne _)
    | sFast _ _ h2' _ _ => have := hcut _ _ h2'; omega
    | sSlow h1 _ _ h2 h3 =>
      obtain ⟨e1, a1, b1, c1, d1⟩ := ih1 h1
      subst e1
      obtain ⟨e2, a2, b2, c2, d2⟩ := ih2 h2
      subst e2
      obtain ⟨e3, a3, b3, c3, d3⟩ := ih3 h3
      have m1 := kc_mono x b1
      have m2 := kc_mono x c1
      refine ⟨e3, by omega, ?_, ?_, ?_⟩
      · simp only [SP.work, work_kg, SP.chain_work]; omega
      · simp only [SP.span, span_kg, SP.chain_span]; omega
      · simp only [SP.pars, pars_kg, SP.chain_pars, d1, d2, d3]
  | tleaf w x y => cases h'; exact ⟨rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | tstem _ ih =>
    cases h' with
    | tstem h1 =>
      obtain ⟨e, a1, b1, c1, d1⟩ := ih h1
      refine ⟨e, a1, ?_, ?_, ?_⟩ <;> simp only [SP.work, SP.span, SP.pars] <;> omega
  | tfork _ _ ih1 ih2 =>
    cases h' with
    | tfork h1 h2 =>
      obtain ⟨e1, a1, b1, c1, d1⟩ := ih1 h1
      subst e1
      obtain ⟨e2, a2, b2, c2, d2⟩ := ih2 h2
      refine ⟨e2, by omega, ?_, ?_, ?_⟩ <;> simp only [SP.work, SP.span, SP.pars] <;> omega

/-- **The two policies on one disp run.** For every disp run costing `n`
steps, every clock and every fuel, the unique cancelling run and the unique
`EvalB` run both return disp's result; their works are `n` plus their wastes;
and the cancelling run's waste and span are at most `EvalB`'s. -/
theorem cancel_le_bounded {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (c : Clock) (k : Nat) :
    ∃ g v gB vB, EvalCancel c k a b r g v ∧ EvalB k a b r gB vB ∧
      g.work = n + v ∧ gB.work = n + vB ∧ v ≤ vB ∧ g.span ≤ gB.span := by
  obtain ⟨g, v, hg⟩ := evalCancel_of_evalDisp (c := c) (k := k) h
  obtain ⟨gB, vB, hB⟩ := evalB_of_evalDisp (k := k) h
  obtain ⟨_, l1, _, l3, _⟩ := hg.le_evalB hB
  exact ⟨g, v, gB, vB, hg, hB, hg.work_eq h, hB.work_eq h, l1, l3⟩

/-- **Brent's bound under cancelled speculation.** For every disp run costing
`n` steps, every clock and every fuel `k`, the policy's unique run has work `n`
plus its waste `v ≤ k · forks`, and a greedy scheduler with `p + 1` cores
finishes its cost graph within `(n + v) / (p + 1) + span` rounds. -/
theorem cancel_schedule {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (c : Clock) (k p : Nat) :
    ∃ g v, EvalCancel c k a b r g v ∧ (∀ g' v', EvalCancel c k a b r g' v' → g' = g ∧ v' = v)
      ∧ g.work = n + v ∧ v ≤ k * g.pars
      ∧ (p + 1) * SP.greedy p g ≤ n + v + (p + 1) * g.span := by
  obtain ⟨g, v, hg⟩ := evalCancel_of_evalDisp (c := c) (k := k) h
  obtain ⟨n', hn', l1, l2⟩ := hg.bounds
  obtain ⟨_, e'⟩ := h.det hn'
  subst e'
  have := SP.brent p g
  exact ⟨g, v, hg, fun g' v' h' => let ⟨_, e1, e2⟩ := h'.det hg; ⟨e1, e2⟩, l1, l2, by omega⟩

/-! ## A computable evaluator -/

/-- The cancelling policy as a program, with `f` fuel that bounds the depth of
recursion only. The speculation's work is computed by disp's budgeted
evaluator: `kcCall (budgetDisp k)` decides whether `y z` finishes within the
budget, and `cancelWorkC` gives a cancelled speculation's work. -/
def runCancel (c : Clock) (k : Nat) : Nat → Tree → Tree → Option (Tree × SP × Nat)
  | 0, _, _ => none
  | _ + 1, leaf, z => some (stem z, .nil, 0)
  | _ + 1, stem u, z => some (fork u z, .nil, 0)
  | _ + 1, fork leaf y, _ => some (y, .step, 0)
  | f + 1, fork (stem x) y, z =>
    match runCancel c k f x z with
    | none => none
    | some (xz, g1, v1) =>
      match isK xz with
      | some w =>
        some (w, .seq .step (.par (kg x g1) (SP.chain (cancelWorkC k (kc x (c.time g1 v1)) y z))),
          v1 + cancelWorkC k (kc x (c.time g1 v1)) y z)
      | none =>
        match kcCall (budgetDisp k) y z with
        | some (yz, m) =>
          match runCancel c k f xz yz with
          | none => none
          | some (r, g3, v3) =>
            some (r, .seq .step (.seq (.par (kg x g1) (SP.chain m)) g3), v1 + v3)
        | none =>
          match runCancel c k f y z with
          | none => none
          | some (yz, g2, v2) =>
            match runCancel c k f xz yz with
            | none => none
            | some (r, g3, v3) =>
              some (r, .seq .step (.seq (.par (kg x g1) (SP.chain k)) (.seq g2 g3)),
                v1 + k + v2 + v3)
  | _ + 1, fork (fork w _) _, leaf => some (w, .step, 0)
  | f + 1, fork (fork _ x) _, stem u =>
    match runCancel c k f x u with
    | none => none
    | some (r, g, v) => some (r, .seq .step g, v)
  | f + 1, fork (fork _ _) y, fork u v =>
    match runCancel c k f y u with
    | none => none
    | some (yu, g1, v1) =>
      match runCancel c k f yu v with
      | none => none
      | some (r, g2, v2) => some (r, .seq .step (.seq g1 g2), v1 + v2)

/-- **Soundness**: what the evaluator returns is the cancelling run. -/
theorem runCancel_sound : ∀ (f : Nat) (a b r : Tree) (g : SP) (v : Nat),
    runCancel c k f a b = some (r, g, v) → EvalCancel c k a b r g v := by
  intro f
  induction f with
  | zero => intro a b r g v h; simp [runCancel] at h
  | succ f ih =>
    intro a b r g v h
    match a, b with
    | leaf, z => simp [runCancel] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .leaf z
    | stem u, z => simp [runCancel] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .stem u z
    | fork leaf y, z => simp [runCancel] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .k y z
    | fork (stem x) y, z =>
      simp only [runCancel] at h
      rcases hx : runCancel c k f x z with _ | ⟨xz, g1, v1⟩
      · simp [hx] at h
      · simp only [hx] at h
        have e1 := ih _ _ _ _ _ hx
        rcases hk : isK xz with _ | w
        · simp only [hk] at h
          have hne := isK_none.mp hk
          rcases hy : kcCall (budgetDisp k) y z with _ | ⟨yz, m⟩
          · simp only [hy] at h
            have hcut : ∀ r' n, EvalDisp y z r' n → k < kc y n := by
              intro r' n hn
              apply Nat.lt_of_not_le
              intro hle
              rw [kcCall_budgetDisp_eq_some_iff.mpr ⟨n, hn, rfl, hle⟩] at hy
              cases hy
            rcases h2 : runCancel c k f y z with _ | ⟨yz, g2, v2⟩
            · simp [h2] at h
            · simp only [h2] at h
              rcases h3 : runCancel c k f xz yz with _ | ⟨r', g3, v3⟩
              · simp [h3] at h
              · simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                have := EvalCancel.sSlow e1 hne hcut (ih _ _ _ _ _ h2) (ih _ _ _ _ _ h3)
                rwa [specWork_cut hcut] at this
          · simp only [hy] at h
            obtain ⟨n2, hn2, rfl, hb⟩ := kcCall_budgetDisp_eq_some_iff.mp hy
            rcases h3 : runCancel c k f xz yz with _ | ⟨r', g3, v3⟩
            · simp [h3] at h
            · simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have := EvalCancel.sFast e1 hne hn2 hb (ih _ _ _ _ _ h3)
              rwa [specWork_done hn2 hb] at this
        · simp only [hk, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have := EvalCancel.sk (y := y) (isK_some.mp hk ▸ e1)
          rwa [← cancelWorkC_eq] at this
    | fork (fork w x) y, leaf =>
      simp [runCancel] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .tleaf w x y
    | fork (fork w x) y, stem u =>
      simp only [runCancel] at h
      rcases hx : runCancel c k f x u with _ | ⟨r', g', v'⟩
      · simp [hx] at h
      · simp only [hx, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .tstem (ih _ _ _ _ _ hx)
    | fork (fork w x) y, fork u v' =>
      simp only [runCancel] at h
      rcases hy : runCancel c k f y u with _ | ⟨yu, g1, v1⟩
      · simp [hy] at h
      · simp only [hy] at h
        rcases h2 : runCancel c k f yu v' with _ | ⟨r', g2, v2⟩
        · simp [h2] at h
        · simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .tfork (ih _ _ _ _ _ hy) (ih _ _ _ _ _ h2)

/-- **Completeness**: every cancelling run is found by the evaluator, with any
large enough fuel. -/
theorem EvalCancel.runCancel {a b r : Tree} {g : SP} {v : Nat} (h : EvalCancel c k a b r g v) :
    ∃ F, ∀ f, F ≤ f → Tree.runCancel c k f a b = some (r, g, v) := by
  induction h with
  | leaf z => exact ⟨1, fun f hf => by obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl⟩
  | stem u z => exact ⟨1, fun f hf => by obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl⟩
  | k y z => exact ⟨1, fun f hf => by obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl⟩
  | @sk x y z w g v _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [Tree.runCancel, hF f (by omega), isK, cancelWorkC_eq]
  | @sFast x y z xz yz r g1 g3 v1 v3 n2 _ hne h2 hk _ ih1 ih3 =>
    obtain ⟨F1, hF1⟩ := ih1
    obtain ⟨F3, hF3⟩ := ih3
    refine ⟨F1 + F3 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ey := kcCall_budgetDisp_eq_some_iff.mpr ⟨n2, h2, rfl, hk⟩
    simp [Tree.runCancel, hF1 f (by omega), hF3 f (by omega), isK_none.mpr hne, ey,
      specWork_done h2 hk]
  | @sSlow x y z xz yz r g1 g2 g3 v1 v2 v3 _ hne hcut _ _ ih1 ih2 ih3 =>
    obtain ⟨F1, hF1⟩ := ih1
    obtain ⟨F2, hF2⟩ := ih2
    obtain ⟨F3, hF3⟩ := ih3
    refine ⟨F1 + F2 + F3 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ey : kcCall (budgetDisp k) y z = none := by
      rcases e : kcCall (budgetDisp k) y z with _ | ⟨yz', m⟩
      · rfl
      · obtain ⟨n, hn, rfl, hb⟩ := kcCall_budgetDisp_eq_some_iff.mp e
        have := hcut _ _ hn
        omega
    simp [Tree.runCancel, hF1 f (by omega), hF2 f (by omega), hF3 f (by omega),
      isK_none.mpr hne, ey, specWork_cut hcut]
  | tleaf w x y =>
    exact ⟨1, fun f hf => by obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩; rfl⟩
  | tstem _ ih =>
    obtain ⟨F, hF⟩ := ih
    refine ⟨F + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [Tree.runCancel, hF f (by omega)]
  | tfork _ _ ih1 ih2 =>
    obtain ⟨F1, hF1⟩ := ih1
    obtain ⟨F2, hF2⟩ := ih2
    refine ⟨F1 + F2 + 1, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp [Tree.runCancel, hF1 f (by omega), hF2 f (by omega)]

/-- **The evaluator is exact**: it returns `(r, g, v)` for some fuel exactly
when that is the cancelling run. -/
theorem runCancel_iff {a b r : Tree} {g : SP} {v : Nat} :
    (∃ f, runCancel c k f a b = some (r, g, v)) ↔ EvalCancel c k a b r g v :=
  ⟨fun ⟨f, h⟩ => runCancel_sound f a b r g v h,
   fun h => let ⟨F, hF⟩ := h.runCancel; ⟨F, hF F (Nat.le_refl _)⟩⟩

/-! ## The waste computed -/

/-- **A speculation beside a branch written as a constant function is cancelled
at once.** In `△ (△ (K (K △))) Ω Ω` the first branch is read off, so the
divergent speculation on `Ω Ω` is cancelled before it takes a step: nothing is
wasted, on either clock and whatever the fuel, where `EvalB` wastes `k`
(`bounded_cut_diverges`). -/
theorem cancel_readOff_diverges (c : Clock) (k : Nat) :
    EvalCancel c k (fork (stem (fork leaf (fork leaf leaf))) omegaT) omegaT leaf
      (.seq .step (.par .nil .nil)) 0 := by
  have h := EvalCancel.sk (c := c) (k := k) (y := omegaT) (EvalCancel.k (fork leaf leaf) omegaT)
  have e : cancelWork k (kc (fork leaf (fork leaf leaf)) (c.time SP.step 0)) omegaT omegaT = 0 := by
    simp [kc, isKLit, cancelWork]
  rw [e] at h
  exact h

/-- `cancelT3 = △ (△ △ △) (K (K (△ △)))`: applied to any fork `△ u v` it returns
`△ △` in three of disp's steps (the triage dispatch and two K steps). -/
def cancelT3 : Tree := fork (fork leaf leaf) (fork leaf (fork leaf (stem leaf)))

/-- `cancelXS = △ (△ cancelT3) cancelT3`: applied to `Ω` it returns the constant function
`K (△ △)` after seven of disp's steps, four of them on the critical path when
its own two branches run in parallel. -/
def cancelXS : Tree := fork (stem cancelT3) cancelT3

/-- The program `△ (△ cancelXS) Ω`, applied to `Ω`: the first branch `cancelXS Ω` returns a
constant function, so the divergent speculation `Ω Ω` is discarded. -/
def cancelProg : Tree := fork (stem cancelXS) omegaT

theorem cancelT3_disp : EvalDisp cancelT3 omegaT (stem leaf) 3 :=
  EvalDisp.tfork (EvalDisp.k _ _) (EvalDisp.k _ _)

theorem cancelProg_disp : EvalDisp cancelProg omegaT (stem leaf) 8 :=
  EvalDisp.sk (EvalDisp.s cancelT3_disp (fun w h => by cases h) cancelT3_disp (EvalDisp.stem _ _))

theorem cancelT3_cancel : EvalCancel c k cancelT3 omegaT (stem leaf) (.seq .step (.seq .step .step)) 0 :=
  EvalCancel.tfork (EvalCancel.k _ _) (EvalCancel.k _ _)

theorem cancelT3_bounded : EvalB k cancelT3 omegaT (stem leaf) (.seq .step (.seq .step .step)) 0 :=
  EvalB.tfork (EvalB.k _ _) (EvalB.k _ _)

theorem cancelXS_cancel (hk : 3 ≤ k) : EvalCancel c k cancelXS omegaT (fork leaf (stem leaf))
    (.seq .step (.seq (.par (.seq .step (.seq .step .step)) (SP.chain 3)) .nil)) 0 := by
  have hk' : kc cancelT3 3 ≤ k := by simpa [kc, cancelT3, isKLit] using hk
  have h := EvalCancel.sFast cancelT3_cancel (fun w h => by cases h) cancelT3_disp hk'
    (EvalCancel.stem (c := c) leaf (stem leaf))
  rw [specWork_done cancelT3_disp hk'] at h
  simpa [kg, kc, cancelT3, cancelXS, isKLit] using h

theorem cancelXS_bounded (hk : 3 ≤ k) : EvalB k cancelXS omegaT (fork leaf (stem leaf))
    (.seq .step (.seq (.par (.seq .step (.seq .step .step)) (SP.chain 3)) .nil)) 0 := by
  have hk' : kc cancelT3 3 ≤ k := by simpa [kc, cancelT3, isKLit] using hk
  have h := EvalB.sFast cancelT3_bounded (fun w h => by cases h) cancelT3_disp hk'
    (EvalB.stem (k := k) leaf (stem leaf))
  rw [specWork_done cancelT3_disp hk'] at h
  simpa [kg, kc, cancelT3, cancelXS, isKLit] using h

/-- **A divergent speculation cancelled when the first branch finishes.** For
`△ (△ cancelXS) Ω` applied to `Ω` (disp's count `8`) and every fuel `k ≥ 3`, the
unique run of each policy returns `△ △` with the waste shown: `EvalB` wastes
the whole fuel `k`; the cancelling policy wastes `min k 7` on the disp clock
(`cancelXS Ω` costs disp `7`) and `min k 4` on the span clock (the policy runs `cancelXS Ω`
with span `4`). The two clocks differ, and both save `k - 7` resp. `k - 4`
steps against `EvalB` once `k` exceeds `7` resp. `4`. -/
theorem cancel_saves (hk : 3 ≤ k) :
    EvalDisp cancelProg omegaT (stem leaf) 8 ∧
    (∃ g, EvalB k cancelProg omegaT (stem leaf) g k ∧ g.work = 8 + k) ∧
    (∃ g, EvalCancel .disp k cancelProg omegaT (stem leaf) g (min k 7) ∧ g.work = 8 + min k 7) ∧
    (∃ g, EvalCancel .span k cancelProg omegaT (stem leaf) g (min k 4) ∧ g.work = 8 + min k 4) := by
  have hdiv : ∀ r n, ¬ EvalDisp omegaT omegaT r n := fun r n hn => omegaT_div r hn.evalD
  refine ⟨cancelProg_disp, ?_, ?_, ?_⟩
  · have h := EvalB.sk (y := omegaT) (cancelXS_bounded hk)
    rw [specWork_of_diverges hdiv, Nat.zero_add] at h
    exact ⟨_, h, h.work_eq cancelProg_disp⟩
  · have h := EvalCancel.sk (c := .disp) (y := omegaT) (cancelXS_cancel hk)
    have e : cancelWork k (kc cancelXS (Clock.disp.time
        (.seq .step (.seq (.par (.seq .step (.seq .step .step)) (SP.chain 3)) .nil)) 0))
        omegaT omegaT = min k 7 := by
      simp [cancelWork, specWork_of_diverges hdiv, kc, cancelXS, isKLit, Clock.time, SP.work,
        SP.chain_work]
    rw [e, Nat.zero_add] at h
    exact ⟨_, h, h.work_eq cancelProg_disp⟩
  · have h := EvalCancel.sk (c := .span) (y := omegaT) (cancelXS_cancel hk)
    have e : cancelWork k (kc cancelXS (Clock.span.time
        (.seq .step (.seq (.par (.seq .step (.seq .step .step)) (SP.chain 3)) .nil)) 0))
        omegaT omegaT = min k 4 := by
      simp [cancelWork, specWork_of_diverges hdiv, kc, cancelXS, isKLit, Clock.time, SP.span,
        SP.chain_span]
    rw [e, Nat.zero_add] at h
    exact ⟨_, h, h.work_eq cancelProg_disp⟩

/-- **The same, by evaluation**, at fuel `10`: the computable evaluator returns
`△ △`, with (work, span, waste) `(15, 8, 7)` on the disp clock and `(12, 5, 4)`
on the span clock; by `runCancel_sound` these are the runs of `EvalCancel`. On
the disp clock the cancelled chain (`7` steps) outlasts the first branch's own
span (`4`) and lengthens the span; on the span clock it does not. -/
theorem cancel_saves_computed :
    (runCancel .disp 10 6 cancelProg omegaT).map (fun p => (p.1, p.2.1.work, p.2.1.span, p.2.2))
      = some (stem leaf, 15, 8, 7) ∧
    (runCancel .span 10 6 cancelProg omegaT).map (fun p => (p.1, p.2.1.work, p.2.1.span, p.2.2))
      = some (stem leaf, 12, 5, 4) := by
  decide

end Tree
end TreeCalculus
