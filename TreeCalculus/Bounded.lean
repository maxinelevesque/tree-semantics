/-
# Speculation with a fuel bound: never hangs, wastes at most `k` per fork

Speculating on the second branch of every S node hangs on programs disp's
evaluator finishes (`Tree.speculation_can_diverge`); a correct certificate
makes speculation free (`Tree.evalSp_of_evalDC`), but certificates need
types. Without them, disp's design backs off adaptively ("speculate, measure,
back off", `RUST_IC_NET_DESIGN.md` §7). This module proves the guarantee of
the simplest such policy.

The policy, with fuel `k`: at every S node `△ (△ x) y z` run `x z` under the
policy and, alongside it, start `y z` on disp's sequential evaluator with a
budget of `k` of disp's steps. What the speculation does is determined by
disp's count `n` for `y z` (`specWork`): if `y z` finishes with `n ≤ k` steps it
performs `n` and its result is available; otherwise (it finishes later, or
never) it performs exactly `k` steps and is cut off. A branch written as a
constant function `△ △ u` is read off for free (disp's `kc`), so it performs
nothing.
* If `x z` is a constant function, `y z` is not needed. The speculation is not
  cancelled when `x z` finishes: it runs to its budget or to completion, and
  all of it, `specWork k y z`, is wasted (`EvalB.sk`).
* Otherwise `y z` is needed. If the speculation finished, its result is used
  and nothing is wasted (`EvalB.sFast`). If not, its `k` steps are thrown away
  and `y z` is run again, under the policy, after `x z` (`EvalB.sSlow`).

`EvalB k a b r g v` records the run's result `r`, its cost graph `g` and its
wasted work `v`, and all three are functions of `k`, `a` and `b`.

* `SP.chain`, `specWork`           a chain of steps; the work of a speculation under budget `k`
* `specWork_done`, `specWork_cut`  it is disp's count if that is at most `k`, else `k`
* `EvalB`                          the policy, as a disp run with its cost graph and waste
* `EvalB.det`                      **the run is determined: result, graph and waste**
* `EvalB.evalD`                    it computes what disp computes
* `evalB_of_evalDisp`, `evalB_unique`, `evalB_iff_evalD`   **every disp run has exactly
                                   one policy run: the policy finishes exactly when
                                   disp's evaluator does**
* `EvalB.bounds`, `EvalB.work_eq`  **the work is disp's count plus the waste, which is at
                                   most `k` per fork**
* `bounded_schedule`               Brent's bound for the unique run
* `EvalB.zero_waste`               with no fuel, nothing is wasted
* `bounded_finishes_where_unbounded_hangs`   the program on which unbounded
                                   speculation hangs runs under the policy
* `bounded_readOff`, `bounded_cut_diverges`, `bounded_cut_slow`   exact waste computed:
                                   `0` for the speculation `△ △`, `k` for a divergent
                                   speculation, `1 = k` for one that needs two steps;
                                   `bounded_readOff_not_one`: the one wasted step the
                                   earlier, unconstrained definition admitted is excluded

Not proved: `EvalB` is a big-step relation whose waste is fixed by disp's
count, not a small-step interleaving machine, so "finishes" means that the
unique `EvalB` run exists; the policy is a round model on tree evaluation, not
disp's net scheduler; the variant that cancels the speculation as soon as `x z` finishes
is `Tree.EvalCancel` (TreeCalculus/SpecCancel.lean); speculated branches run sequentially, so their own S nodes are not
speculated on.
-/
import TreeCalculus.Graded

namespace TreeCalculus

/-- A chain of `n` unit steps. -/
def SP.chain : Nat → SP
  | 0 => .nil
  | n + 1 => .seq .step (SP.chain n)

theorem SP.chain_work : ∀ n, (SP.chain n).work = n
  | 0 => rfl
  | n + 1 => by simp [SP.chain, SP.work, SP.chain_work n]; omega

theorem SP.chain_pars : ∀ n, (SP.chain n).pars = 0
  | 0 => rfl
  | n + 1 => by simp [SP.chain, SP.pars, SP.chain_pars n]

namespace Tree

/-- A branch's forks, as disp would make them: none if it is read off. -/
theorem pars_kg (x : Tree) (g : SP) : (kg x g).pars = kc x g.pars := by
  unfold kg kc; split <;> rfl

theorem kc_mul (x : Tree) (k n : Nat) : kc x (k * n) = k * kc x n := by
  unfold kc; split <;> simp

theorem kc_add (x : Tree) (a b : Nat) : kc x (a + b) = kc x a + kc x b := by
  unfold kc; split <;> simp

theorem kc_mono (x : Tree) {a b : Nat} (h : a ≤ b) : kc x a ≤ kc x b := by
  unfold kc; split <;> omega

theorem kc_of_ne_zero {x : Tree} {a : Nat} (h : kc x a ≠ 0) (b : Nat) : kc x b = b := by
  unfold kc at *; split at h <;> simp_all

/-! ## The work of a speculation under a budget -/

open Classical in
/-- The work, in disp's units, that the speculation of `y z` performs under the
budget `k`: disp's count for `y z` (with `kc`: nothing if `y` is written as a
constant function) if `y z` finishes within `k` steps, and exactly `k`
otherwise, whether `y z` finishes later or never. -/
noncomputable def specWork (k : Nat) (y z : Tree) : Nat :=
  if h : ∃ p : Tree × Nat, EvalDisp y z p.1 p.2 then min (kc y h.choose.2) k else k

theorem specWork_of_evalDisp {k : Nat} {y z r : Tree} {n : Nat} (h : EvalDisp y z r n) :
    specWork k y z = min (kc y n) k := by
  have hex : ∃ p : Tree × Nat, EvalDisp y z p.1 p.2 := ⟨(r, n), h⟩
  unfold specWork
  split
  · rename_i h'
    rw [(h.det h'.choose_spec).2]
  · contradiction

theorem specWork_of_diverges {k : Nat} {y z : Tree} (h : ∀ r n, ¬ EvalDisp y z r n) :
    specWork k y z = k := by
  unfold specWork
  split
  · rename_i h'
    obtain ⟨⟨r, n⟩, h'⟩ := h'
    exact absurd h' (h r n)
  · rfl

/-- A speculation that finishes within the budget performs its disp count. -/
theorem specWork_done {k : Nat} {y z r : Tree} {n : Nat} (h : EvalDisp y z r n)
    (hk : kc y n ≤ k) : specWork k y z = kc y n := by
  rw [specWork_of_evalDisp h]; omega

/-- A speculation that does not finish within the budget performs exactly `k`. -/
theorem specWork_cut {k : Nat} {y z : Tree} (h : ∀ r n, EvalDisp y z r n → k < kc y n) :
    specWork k y z = k := by
  by_cases hex : ∃ r n, EvalDisp y z r n
  · obtain ⟨r, n, hn⟩ := hex
    rw [specWork_of_evalDisp hn]
    have := h r n hn
    omega
  · exact specWork_of_diverges fun r n hn => hex ⟨r, n, hn⟩

theorem specWork_le (k : Nat) (y z : Tree) : specWork k y z ≤ k := by
  unfold specWork; split <;> omega

/-! ## The policy -/

/-- A disp run under speculation with fuel `k`: `EvalB k a b r g v` says that
the policy applies `a` to `b`, returns `r`, has the cost graph `g` (in disp's
units) and wastes `v` steps. -/
inductive EvalB (k : Nat) : Tree → Tree → Tree → SP → Nat → Prop where
  | leaf (z) : EvalB k leaf z (stem z) .nil 0
  | stem (u z) : EvalB k (stem u) z (fork u z) .nil 0
  | k (y z) : EvalB k (fork leaf y) z y .step 0
  /-- `x z` is a constant function: `y z` is not needed. The speculation on it
  ran to its budget or to completion, and all its work, `specWork k y z`, is
  wasted. -/
  | sk {x y z w g v} : EvalB k x z (fork leaf w) g v →
      EvalB k (fork (stem x) y) z w (.seq .step (.par (kg x g) (SP.chain (specWork k y z))))
        (v + specWork k y z)
  /-- `y z` was needed and the speculation finished within the budget (disp's
  count `kc y n2 ≤ k`): its result is used, the branches ran in parallel, and
  nothing is wasted at this node. -/
  | sFast {x y z xz yz r g1 g3 v1 v3 n2} : EvalB k x z xz g1 v1 → (∀ w, xz ≠ fork leaf w) →
      EvalDisp y z yz n2 → kc y n2 ≤ k → EvalB k xz yz r g3 v3 →
      EvalB k (fork (stem x) y) z r
        (.seq .step (.seq (.par (kg x g1) (SP.chain (specWork k y z))) g3)) (v1 + v3)
  /-- `y z` was needed but the speculation did not finish within the budget: its
  `specWork k y z = k` steps are thrown away and `y z` runs again, under the
  policy, after `x z`. -/
  | sSlow {x y z xz yz r g1 g2 g3 v1 v2 v3} : EvalB k x z xz g1 v1 → (∀ w, xz ≠ fork leaf w) →
      (∀ r' n, EvalDisp y z r' n → k < kc y n) →
      EvalB k y z yz g2 v2 → EvalB k xz yz r g3 v3 →
      EvalB k (fork (stem x) y) z r
        (.seq .step (.seq (.par (kg x g1) (SP.chain (specWork k y z))) (.seq g2 g3)))
        (v1 + specWork k y z + v2 + v3)
  | tleaf (w x y) : EvalB k (fork (fork w x) y) leaf w .step 0
  | tstem {w x y u r g v} : EvalB k x u r g v →
      EvalB k (fork (fork w x) y) (stem u) r (.seq .step g) v
  | tfork {w x y u v yu r g1 g2 v1 v2} :
      EvalB k y u yu g1 v1 → EvalB k yu v r g2 v2 →
      EvalB k (fork (fork w x) y) (fork u v) r (.seq .step (.seq g1 g2)) (v1 + v2)

variable {k : Nat}

/-- A branch written as a constant function wastes nothing. -/
theorem EvalB.kc_waste {x z r : Tree} {g : SP} {v : Nat} (h : EvalB k x z r g v) :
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
functions of the fuel and the two trees. -/
theorem EvalB.det {a b r r' : Tree} {g g' : SP} {v v' : Nat} (h : EvalB k a b r g v)
    (h' : EvalB k a b r' g' v') : r = r' ∧ g = g' ∧ v = v' := by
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

/-- **The policy computes what disp computes.** -/
theorem EvalB.evalD {a b r : Tree} {g : SP} {v : Nat} (h : EvalB k a b r g v) : EvalD a b r := by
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
theorem EvalB.bounds {a b r : Tree} {g : SP} {v : Nat} (h : EvalB k a b r g v) :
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
theorem EvalB.work_eq {a b r r' : Tree} {g : SP} {v n : Nat} (h : EvalB k a b r g v)
    (hn : EvalDisp a b r' n) : g.work = n + v := by
  obtain ⟨n', hn', l, _⟩ := h.bounds
  obtain ⟨_, e⟩ := hn.det hn'
  subst e
  exact l

/-- **Every run of disp's evaluator is a run of the policy**, whatever the
fuel. -/
theorem evalB_of_evalDisp {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ g v, EvalB k a b r g v := by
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

/-- **Every run of disp's evaluator has exactly one policy run.** -/
theorem evalB_unique {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) :
    ∃ g v, EvalB k a b r g v ∧ ∀ g' v', EvalB k a b r g' v' → g' = g ∧ v' = v := by
  obtain ⟨g, v, hg⟩ := evalB_of_evalDisp (k := k) h
  exact ⟨g, v, hg, fun g' v' h' => let ⟨_, e1, e2⟩ := h'.det hg; ⟨e1, e2⟩⟩

/-- **The policy finishes exactly when disp's evaluator does, with the same
result.** -/
theorem evalB_iff_evalD {a b r : Tree} : (∃ g v, EvalB k a b r g v) ↔ EvalD a b r :=
  ⟨fun ⟨_, _, h⟩ => h.evalD, fun h => let ⟨_, hn⟩ := h.disp; evalB_of_evalDisp hn⟩

/-- **Brent's bound under bounded speculation.** For every disp run costing
`n` steps and every fuel `k`, the policy's unique run has work `n` plus its
waste `v ≤ k · forks`, and a greedy scheduler with `p + 1` cores finishes its
cost graph within `(n + v) / (p + 1) + span` rounds. -/
theorem bounded_schedule {a b r : Tree} {n : Nat} (h : EvalDisp a b r n) (k p : Nat) :
    ∃ g v, EvalB k a b r g v ∧ (∀ g' v', EvalB k a b r g' v' → g' = g ∧ v' = v)
      ∧ g.work = n + v ∧ v ≤ k * g.pars
      ∧ (p + 1) * SP.greedy p g ≤ n + v + (p + 1) * g.span := by
  obtain ⟨g, v, hg⟩ := evalB_of_evalDisp (k := k) h
  obtain ⟨n', hn', l1, l2⟩ := hg.bounds
  obtain ⟨_, e'⟩ := h.det hn'
  subst e'
  have := SP.brent p g
  exact ⟨g, v, hg, fun g' v' h' => let ⟨_, e1, e2⟩ := h'.det hg; ⟨e1, e2⟩, l1, l2, by omega⟩

/-- **With no fuel, nothing is wasted.** -/
theorem EvalB.zero_waste {a b r : Tree} {g : SP} {v n : Nat} (h : EvalB 0 a b r g v)
    (hn : EvalDisp a b r n) : v = 0 ∧ g.work = n := by
  obtain ⟨_, _, _, l2⟩ := h.bounds
  have := h.work_eq hn
  simp at l2
  omega

/-- **Where unbounded speculation hangs, bounded speculation finishes**, with
exactly one run. -/
theorem bounded_finishes_where_unbounded_hangs (k : Nat) :
    ∃ f v r, (¬ ∃ r' n s, EvalSp (fun _ _ _ => True) f v r' n s) ∧
      ∃ g w, EvalB k f v r g w ∧ ∀ g' w', EvalB k f v r g' w' → g' = g ∧ w' = w := by
  obtain ⟨f, v, r, hd, hnot⟩ := speculation_can_diverge
  obtain ⟨n, hn⟩ := hd.disp
  exact ⟨f, v, r, hnot, evalB_unique hn⟩

/-! ## The waste computed -/

/-- The audit's program `△ (△ (K (K △))) △`: its first branch is the
constant function `K (K △)`, so the second branch `△` applied to `△` is
speculated on and discarded. That speculation finishes with no work, so
nothing is wasted, whatever the fuel. -/
theorem bounded_readOff (k : Nat) :
    EvalB k (fork (stem (fork leaf (fork leaf leaf))) leaf) leaf leaf
      (.seq .step (.par .nil .nil)) 0 := by
  have h := EvalB.sk (k := k) (y := leaf) (EvalB.k (fork leaf leaf) leaf)
  rwa [specWork_done (EvalDisp.leaf leaf) (by simp [kc, isKLit])] at h

/-- The graph and waste the earlier definition admitted for the audit's program
(one wasted step) are not a run of the policy. -/
theorem bounded_readOff_not_one :
    ¬ ∃ v, EvalB 1 (fork (stem (fork leaf (fork leaf leaf))) leaf) leaf leaf
      (.seq .step (.par .nil (SP.chain 1))) v := by
  rintro ⟨v, h⟩
  obtain ⟨_, e, _⟩ := h.det (bounded_readOff 1)
  cases e

/-- A divergent speculation wastes exactly the fuel: in `△ (△ (K (K △))) Ω Ω`
the speculation on `Ω Ω` is discarded after `k` steps. -/
theorem bounded_cut_diverges (k : Nat) :
    EvalB k (fork (stem (fork leaf (fork leaf leaf))) omegaT) omegaT leaf
      (.seq .step (.par .nil (SP.chain k))) k := by
  have h := EvalB.sk (k := k) (y := omegaT) (EvalB.k (fork leaf leaf) omegaT)
  rw [specWork_of_diverges (fun r n hn => omegaT_div r hn.evalD), Nat.zero_add] at h
  exact h

/-- A needed speculation that does not finish within the fuel wastes exactly the
fuel: in `△ (△ △) (△ (△ I) △) △` the second branch costs disp two steps, so with
fuel `1` it is cut off after one and rerun. disp's count for the whole
application is `3`; the policy's work is `4`. -/
theorem bounded_cut_slow :
    ∃ g, EvalB 1 (fork (stem leaf) (fork (stem idT) leaf)) leaf (fork leaf (stem (stem leaf)))
      g 1 ∧ g.work = 4 := by
  have hI : EvalB 1 idT leaf leaf (.seq .step (.par .nil .nil)) 0 := by
    have h := EvalB.sk (k := 1) (x := stem leaf) (y := leaf) (EvalB.stem leaf leaf)
    rwa [specWork_done (EvalDisp.leaf leaf) (by simp [kc, isKLit])] at h
  have hId : EvalDisp idT leaf leaf 1 := EvalDisp.sk (EvalDisp.stem leaf leaf)
  have hy : EvalDisp (fork (stem idT) leaf) leaf (stem (stem leaf)) 2 :=
    EvalDisp.s hId (fun w h => by cases h) (EvalDisp.leaf leaf) (EvalDisp.leaf _)
  have hyB : EvalB 1 (fork (stem idT) leaf) leaf (stem (stem leaf))
      (.seq .step (.seq (.par (kg idT (.seq .step (.par .nil .nil))) (SP.chain (specWork 1 leaf leaf)))
        (.nil))) 0 :=
    EvalB.sFast hI (fun w h => by cases h) (EvalDisp.leaf leaf) (by simp [kc, isKLit])
      (EvalB.leaf (stem leaf))
  have hcut : ∀ r n, EvalDisp (fork (stem idT) leaf) leaf r n →
      1 < kc (fork (stem idT) leaf) n := by
    intro r n hn
    obtain ⟨_, e⟩ := hy.det hn
    subst e
    simp [kc, isKLit]
  have h := EvalB.sSlow (EvalB.leaf leaf) (fun w h => by cases h) hcut hyB (EvalB.stem leaf _)
  rw [specWork_cut hcut] at h
  refine ⟨_, h, ?_⟩
  simp [SP.work, SP.chain, kg, kc, isKLit, idT, specWork_done (EvalDisp.leaf leaf) (k := 1)]

end Tree
end TreeCalculus
