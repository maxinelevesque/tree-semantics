/-
# Learning as caching: budgeted provability with disp's memo

`glProv P k J` (`GatRefl`) says that the runnable checker tree `gxCheckT`
accepts some derivation of `J` within `k` steps of `EvalC`, which counts every
rule application. disp's evaluator counts differently: with its memo off it
charges only the dispatches on fork heads (`EvalDisp`, `Disp`), and with a
fixed cache `C` it answers cached applications for free (`EvalM C`,
`Optimal`). This module defines budgeted provability on disp's count with a
cache and proves what the slogan "learning is caching" asks of it.

**The notion.** `gshProvM C P k J`: some derivation `d` of `J` is accepted by
`gxCheckT` within `k` dispatches of disp's evaluator with the cache `C`
(`EvalM C gxCheckT (gtEnc P J d) tt m` with `m ≤ k`). Throughout, the count is
disp's (`EvalM`/`EvalDisp`), never `EvalC`.

* **Sound for every correct cache** (`CacheOK C`: every entry is disp's
  result): an accepted run means `check P J d = true` (`gshM_check`), so `J`
  is derivable (`gshProvM_sound`). A cache cannot make a wrong derivation pass.
* **Monotone in the cache**: if `C ⊆ C'` and `C'` is correct, what is provable
  within `k` with `C` is provable within `k` with `C'`
  (`gshProvM_cache_mono`). The run with `C'` exists because disp's run does
  (`EvalDisp.memo`), and costs no more by `EvalM.antitone`.
* **The empty cache is disp's count**: `gshProvM noCache P k J` iff some
  derivation is accepted within `k` steps of `EvalDisp`
  (`gshProvM_noCache_iff`, from `EvalM.noCache_iff`).
* **Against `glProv`**: disp's count never exceeds the `EvalC` count
  (`gshDisp_of_evalC`; the S rule that discards a constant function's
  argument skips a sub-run that `EvalC` pays for, and leaf and stem heads are
  free), so `glProv P k J` implies `gshProvM C P k J` for every correct cache
  (`gshProvM_of_glProv`). The counts differ already on `△ △` (`gshCount_differ`:
  1 step of `EvalC`, 0 of disp). The converse, a bound of the `EvalC` count of
  the checker by its disp count, is not proved; the lower bounds of `GatCost`
  and `GatCostSize` are for `EvalC` and are not transferred here.
* **A strict example**: remembering one verdict of the checker
  (`gshVerdictCache`, a correct cache with one entry) makes the judgement
  provable within 0, while no judgement of any presentation is provable within
  0 without a cache (`gshProvM_noCache_zero`: a run with no dispatch applies a
  leaf or a stem, which only builds `△ x` or `△ u x` from its input `x`, and
  that is never `tt` when the input is a fork, as the checker's input is). So the cache strictly enlarges what is
  provable within 0 (`gshCache_strict`), concretely for the empty context of
  monoids (`gshCache_strict_mon`).

* `gshAccM`, **`gshProvM`**
* `gshM_check`, **`gshProvM_sound`**     **`CacheOK C → gshProvM C P k J → Derivable P J`**
* `gshAccM_cache_mono`, **`gshProvM_cache_mono`**   **`CacheOK C' → C ⊆ C' →
                                         gshProvM C P k J → gshProvM C' P k J`**
* **`gshProvM_noCache_iff`**, `gshProvM_of_noCache`
* **`gshDisp_of_evalC`**                 **`EvalC a b r n → ∃ m, m ≤ n ∧ EvalDisp a b r m`**
* `gshProvM_of_glProv`, `gshCount_differ`
* `gshDisp_fork_pos`, `gshDisp_zero_fork`, **`gshProvM_noCache_zero`**
* `gshVerdictCache`, `gshVerdictCache_ok`, **`gshCache_strict`**, `gshCache_strict_mon`

Not proved here. The strict example is the plainest kind of learning (the
cache holds the checker's own answer); a cache that holds the verdicts of
sub-derivations, and makes a family of larger derivations cheaper, would need
the checker tree's internal applications, which are not analysed (the
certificate-level version, where a lemma makes a whole class of judgements
cheap, is `gshMon_strict` in `GatShareMon`). No memoizing evaluator
(`EvalMS`) is run on the checker tree here, and no step count of `gxCheckT` on
disp is computed (`GatMemoCheck*` does both, with sub-derivation verdicts
cached). The cache is fixed during a run; how disp fills, keys or evicts
its memo is not modelled (see `Optimal`).
-/
import TreeCalculus.GatShare
import TreeCalculus.GatRefl
import TreeCalculus.Optimal

namespace TreeCalculus
namespace Gat
open Examples

/-! ## Budgeted provability with a cache, on disp's count -/

/-- The checker tree accepts `a` within `k` dispatches of disp's evaluator with
the cache `C`. -/
def gshAccM (C : Tree → Tree → Tree → Prop) (k : Nat) (a : Tree) : Prop :=
  ∃ m, m ≤ k ∧ Tree.EvalM C gxCheckT a Tree.tt m

/-- **Provable within `k` with the cache `C`**: some derivation of `J` is
accepted within `k` dispatches of disp's evaluator with cache `C`. -/
def gshProvM (C : Tree → Tree → Tree → Prop) (P : Pres) (k : Nat) (J : Judgement) : Prop :=
  ∃ d, gshAccM C k (gtEnc P J d)

/-- With a correct cache, an accepting run means the derivation is accepted. -/
theorem gshM_check {C : Tree → Tree → Tree → Prop} (hC : Tree.CacheOK C) {P : Pres}
    {J : Judgement} {d : Deriv} {m : Nat} (h : Tree.EvalM C gxCheckT (gtEnc P J d) Tree.tt m) :
    check P J d = true := by
  have e := Tree.EvalD.det (h.evalD hC) (gxCheckT_total P J d).evalD
  cases hc : check P J d with
  | true => rfl
  | false => rw [hc] at e; simp [gtBool, Tree.tt] at e

/-- **Soundness for every correct cache.** -/
theorem gshProvM_sound {C : Tree → Tree → Tree → Prop} (hC : Tree.CacheOK C) {P : Pres}
    {k : Nat} {J : Judgement} (h : gshProvM C P k J) : Derivable P J := by
  obtain ⟨d, m, _, h⟩ := h
  exact check_sound d (gshM_check hC h)

theorem gshAccM_cache_mono {C C' : Tree → Tree → Tree → Prop} (hC' : Tree.CacheOK C')
    (hsub : ∀ a b r, C a b r → C' a b r) {k : Nat} {a : Tree} (h : gshAccM C k a) :
    gshAccM C' k a := by
  obtain ⟨m, hm, h⟩ := h
  have hC : Tree.CacheOK C := fun a b r hc => hC' a b r (hsub a b r hc)
  obtain ⟨n, hd⟩ := (h.evalD hC).disp
  obtain ⟨n', h'⟩ := hd.memo hC'
  obtain ⟨_, hle⟩ := Tree.EvalM.antitone hC' hsub h h'
  exact ⟨n', by omega, h'⟩

/-- **A larger correct cache never shrinks what is provable within `k`.** -/
theorem gshProvM_cache_mono {C C' : Tree → Tree → Tree → Prop} (hC' : Tree.CacheOK C')
    (hsub : ∀ a b r, C a b r → C' a b r) {P : Pres} {k : Nat} {J : Judgement}
    (h : gshProvM C P k J) : gshProvM C' P k J :=
  let ⟨d, hd⟩ := h
  ⟨d, gshAccM_cache_mono hC' hsub hd⟩

/-- **With the empty cache, provability within `k` is on disp's count.** -/
theorem gshProvM_noCache_iff {P : Pres} {k : Nat} {J : Judgement} :
    gshProvM Tree.noCache P k J ↔
      ∃ d m, m ≤ k ∧ Tree.EvalDisp gxCheckT (gtEnc P J d) Tree.tt m := by
  constructor
  · rintro ⟨d, m, hm, h⟩
    exact ⟨d, m, hm, Tree.EvalM.noCache_iff.1 h⟩
  · rintro ⟨d, m, hm, h⟩
    exact ⟨d, m, hm, Tree.EvalM.noCache_iff.2 h⟩

/-- Every correct cache does at least as well as none. -/
theorem gshProvM_of_noCache {C : Tree → Tree → Tree → Prop} (hC : Tree.CacheOK C) {P : Pres}
    {k : Nat} {J : Judgement} (h : gshProvM Tree.noCache P k J) : gshProvM C P k J :=
  gshProvM_cache_mono hC (fun _ _ _ x => x.elim) h

/-! ## disp's count against the count of every rule -/

/-- **disp's count is at most `EvalC`'s.** -/
theorem gshDisp_of_evalC {a b r : Tree} {n : Nat} (h : Tree.EvalC a b r n) :
    ∃ m, m ≤ n ∧ Tree.EvalDisp a b r m := by
  induction h with
  | leaf z => exact ⟨0, Nat.zero_le _, .leaf z⟩
  | stem u z => exact ⟨0, Nat.zero_le _, .stem u z⟩
  | k y z => exact ⟨1, Nat.le_refl _, .k y z⟩
  | @s x y z xz yz r n1 n2 n3 _ _ h3 ih1 ih2 ih3 =>
    obtain ⟨m1, hm1, d1⟩ := ih1
    obtain ⟨m2, hm2, d2⟩ := ih2
    obtain ⟨m3, hm3, d3⟩ := ih3
    by_cases hk : ∃ w, xz = Tree.fork Tree.leaf w
    · obtain ⟨w, rfl⟩ := hk
      cases h3
      exact ⟨Tree.kc x m1 + 1, by have := Tree.kc_le x m1; omega, .sk d1⟩
    · have hne : ∀ w, xz ≠ Tree.fork Tree.leaf w := fun w e => hk ⟨w, e⟩
      exact ⟨_, by have := Tree.kc_le x m1; have := Tree.kc_le y m2; omega, .s d1 hne d2 d3⟩
  | tleaf w x y => exact ⟨1, Nat.le_refl _, .tleaf w x y⟩
  | tstem _ ih =>
    obtain ⟨m, hm, d⟩ := ih
    exact ⟨_, by omega, .tstem d⟩
  | tfork _ _ ih1 ih2 =>
    obtain ⟨m1, hm1, d1⟩ := ih1
    obtain ⟨m2, hm2, d2⟩ := ih2
    exact ⟨_, by omega, .tfork d1 d2⟩

/-- Provability within `k` steps of `EvalC` gives provability within `k` on
disp's count, with any correct cache. -/
theorem gshProvM_of_glProv {C : Tree → Tree → Tree → Prop} (hC : Tree.CacheOK C) {P : Pres}
    {k : Nat} {J : Judgement} (h : glProv P k J) : gshProvM C P k J := by
  obtain ⟨d, m, hm, hc⟩ := h
  obtain ⟨m', hm', hd⟩ := gshDisp_of_evalC hc
  exact gshProvM_of_noCache hC ⟨d, m', by omega, Tree.EvalM.noCache_iff.2 hd⟩

/-- The two counts differ: applying `△` to `△` is one rule of `EvalC` and no
dispatch of disp. -/
theorem gshCount_differ :
    Tree.EvalC Tree.leaf Tree.leaf (Tree.stem Tree.leaf) 1 ∧
      Tree.EvalDisp Tree.leaf Tree.leaf (Tree.stem Tree.leaf) 0 :=
  ⟨.leaf _, .leaf _⟩

/-! ## A cache strictly enlarges what is provable within a budget -/

/-- A run whose function is a fork dispatches at least once. -/
theorem gshDisp_fork_pos {x y b r : Tree} {n : Nat} (h : Tree.EvalDisp (Tree.fork x y) b r n) :
    1 ≤ n := by
  cases h <;> omega

/-- Nothing answers `tt` on a fork with no dispatch. -/
theorem gshDisp_zero_fork {f x y : Tree}
    (h : Tree.EvalDisp f (Tree.fork x y) (Tree.stem Tree.leaf) 0) : False := by
  cases f with
  | leaf => cases h
  | stem u => cases h
  | fork u v => have := gshDisp_fork_pos h; omega

/-- **Without a cache nothing is provable within 0.** -/
theorem gshProvM_noCache_zero (P : Pres) (J : Judgement) : ¬ gshProvM Tree.noCache P 0 J := by
  rintro ⟨d, m, hm, h⟩
  have hm0 : m = 0 := by omega
  subst hm0
  exact gshDisp_zero_fork (Tree.EvalM.noCache_iff.1 h)

/-- The cache that remembers one verdict: the checker tree answers `tt` on `a`. -/
def gshVerdictCache (a : Tree) : Tree → Tree → Tree → Prop :=
  fun x y r => x = gxCheckT ∧ y = a ∧ r = Tree.tt

theorem gshVerdictCache_ok {P : Pres} {J : Judgement} {d : Deriv} (h : check P J d = true) :
    Tree.CacheOK (gshVerdictCache (gtEnc P J d)) := by
  rintro x y r ⟨rfl, rfl, rfl⟩
  exact (gxCheckT_tt.2 h).evalD

/-- **A cache strictly enlarges what is provable within a budget**: for every
accepted derivation, remembering its verdict is a correct cache with which
its judgement is provable within 0, and nothing is provable within 0 without
a cache. -/
theorem gshCache_strict {P : Pres} {J : Judgement} {d : Deriv} (h : check P J d = true) :
    Tree.CacheOK (gshVerdictCache (gtEnc P J d)) ∧
      gshProvM (gshVerdictCache (gtEnc P J d)) P 0 J ∧ ¬ gshProvM Tree.noCache P 0 J :=
  ⟨gshVerdictCache_ok h, ⟨d, 0, Nat.le_refl 0, .hit ⟨rfl, rfl, rfl⟩⟩, gshProvM_noCache_zero P J⟩

/-- The example in monoids: the empty context. -/
theorem gshCache_strict_mon :
    ∃ C, Tree.CacheOK C ∧ gshProvM C Mon.pres 0 (.ctx []) ∧ ¬ gshProvM Tree.noCache Mon.pres 0 (.ctx []) :=
  ⟨_, gshCache_strict (P := Mon.pres) (J := .ctx []) (d := .teleNil) rfl⟩

end Gat
end TreeCalculus
