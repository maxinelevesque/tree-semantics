/-
# disp's memo, bounded by a cover of the applications it can meet

disp's memoizing evaluator (`EvalMS`, `Optimal`) answers a repeated
application from its table at no charge, and from the empty table its count
is exactly the number of distinct applications that disp's run (memo off)
charges (`EvalMS.nil_distinct`). This module turns that into an upper bound
that can be proved one application at a time, without following the order
in which the evaluator meets them.

**Runs that may consult a cache.** `gmoCR C a b r n` is a run of `a b` with
the rules and costs of `EvalC` (every rule application counts one), except
that an application with an entry `r` in the cache `C` may be answered from
it at any cost (`hit`), and a weakening rule raises the cost. It is a device
for upper bounds: from a correct cache it gives a run of disp's evaluator
with the fixed cache `C`, in which hits are forced (`EvalM` of `Optimal`),
recorded with the list of the applications it dispatches (`gmoMT`), and
that list is no longer than `n` (`gmoCR.mt`).

**The cover lemma.** Compare a run with the cache `C` to disp's run of the
same application with no cache (`EvalDispT`, which lists every charged
application). Every application charged by disp's run is either dispatched
by the cached run, or charged inside the run of one of the cache hits, and
that hit is either the application itself or has a strictly shorter list
(`gmoMT.cover`).

**The memo bound** (`gmoMemo_bound`). Let `Q` be a list of applications and
`w` a weight on them. Suppose each `q ∈ Q` has a run (`gmoCR`) of cost at
most `w q` with a correct cache whose entries are applications of `Q` other
than `q` itself. Then, for every `q ∈ Q`, the memoizing evaluator started
from the empty table runs `q` within `Σ_{q' ∈ Q} w q'` dispatches. The
proof: by induction on the length of disp's list, every application disp
charges is dispatched by the cached run of some member of `Q`; the
memoizing evaluator's count is the number of distinct ones; and there are at
most `Σ w` of those. Nothing about the order in which the memoizing
evaluator fills its table is used.

So to bound disp's memo on a program, it suffices to name the calls it can
repeat (`Q`) and to bound each call's own work with its sub-calls treated as
free; the rest of this family of modules does that for the checker tree.

* **`gmoCR`**, `gmoCR.cast`, `gmoCR.ofC`, `gmoCR.evalD`    runs with optional cache hits,
                                   `EvalC`'s costs otherwise; sound for a correct cache
* `gmoMT`, `gmoMT.evalD`            disp's run with a fixed cache, hits forced, with the list
                                   of its dispatched applications
* **`gmoCR.mt`**                   **`CacheOK C → gmoCR C a b r n → ∃ L, gmoMT C a b r L ∧
                                   L.length ≤ n`**
* `gmoCov`, `gmoCov.lift`, **`gmoMT.cover`**   every application disp charges is dispatched
                                   by the cached run or charged under a hit
* `gmoCat`, `gmoSum`, `gmo_cover`
* **`gmoMemo_bound`**              **`(∀ q ∈ Q, ∃ C r n, CacheOK C ∧ (∀ x y s, C x y s →
                                   (x, y) ∈ Q ∧ (x, y) ≠ q) ∧ gmoCR C q.1 q.2 r n ∧ n ≤ w q) →
                                   q ∈ Q → EvalMS .app [] q.1 q.2 r n M' → n ≤ gmoSum w Q`**
* `gmoSum_le`                      a sum of weights each at most `W` is at most `|Q| · W`

What is counted. `EvalMS` charges one step per dispatch on a fork head, as
disp does with its memo on; a hit, a lookup in the table, and recording a
result cost nothing, whatever the size of the trees compared. That is the
repository's model of disp's memo (`Optimal`), and this module inherits it.

Not proved here. Nothing about a particular program: the cover `Q` and the
cached runs are hypotheses (`GatMemoCheckSim` and `GatMemoCheckMon` supply
them for the checker tree). The bound is an upper bound only; it says
nothing about how far below `Σ w` the memoizing evaluator really is.
-/
import TreeCalculus.Optimal

namespace TreeCalculus
namespace Tree

/-! ## Runs that may consult a cache -/

/-- **A run with optional cache hits**: the rules and costs of `EvalC`, and an
application with an entry `r` in `C` may be answered by it, at any cost. -/
inductive gmoCR (C : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → Nat → Prop where
  | hit {a b r n} : C a b r → gmoCR C a b r n
  | leaf (z) : gmoCR C Tree.leaf z (stem z) 1
  | stem (u z) : gmoCR C (stem u) z (fork u z) 1
  | k (y z) : gmoCR C (fork Tree.leaf y) z y 1
  | s {x y z xz yz r n1 n2 n3} : gmoCR C x z xz n1 → gmoCR C y z yz n2 → gmoCR C xz yz r n3 →
      gmoCR C (fork (stem x) y) z r (n1 + n2 + n3 + 1)
  | tleaf (w x y) : gmoCR C (fork (fork w x) y) Tree.leaf w 1
  | tstem {w x y u r n} : gmoCR C x u r n → gmoCR C (fork (fork w x) y) (stem u) r (n + 1)
  | tfork {w x y u v yu r n1 n2} : gmoCR C y u yu n1 → gmoCR C yu v r n2 →
      gmoCR C (fork (fork w x) y) (fork u v) r (n1 + n2 + 1)
  | weaken {a b r n m} : gmoCR C a b r n → n ≤ m → gmoCR C a b r m

theorem gmoCR.cast {C : Tree → Tree → Tree → Prop} {a b r : Tree} {n m : Nat}
    (h : gmoCR C a b r n) (e : n = m) : gmoCR C a b r m := e ▸ h

/-- Every `EvalC` run is such a run, with no hit. -/
theorem gmoCR.ofC {C : Tree → Tree → Tree → Prop} {a b r : Tree} {n : Nat} (h : EvalC a b r n) :
    gmoCR C a b r n := by
  induction h with
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | s _ _ _ ih1 ih2 ih3 => exact .s ih1 ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2

/-- With a correct cache, a run computes what disp computes. -/
theorem gmoCR.evalD {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree} {n : Nat}
    (h : gmoCR C a b r n) : EvalD a b r := by
  induction h with
  | hit hc => exact hC _ _ _ hc
  | leaf z => exact .leaf z
  | stem u z => exact .stem u z
  | k y z => exact .k y z
  | @s x y z xz yz r n1 n2 n3 _ _ _ ih1 ih2 ih3 =>
    by_cases hk : ∃ w, xz = fork Tree.leaf w
    · obtain ⟨w, rfl⟩ := hk
      cases ih3
      exact .sk ih1
    · exact .s ih1 (fun w e => hk ⟨w, e⟩) ih2 ih3
  | tleaf w x y => exact .tleaf w x y
  | tstem _ ih => exact .tstem ih
  | tfork _ _ ih1 ih2 => exact .tfork ih1 ih2
  | weaken _ _ ih => exact ih

/-! ## disp's run with a fixed cache, with its dispatched applications -/

/-- disp's evaluator with the fixed cache `C` (as `EvalM`: hits are forced, a
K-literal S branch is not charged), with the list of the applications it
dispatches and charges, as `EvalDispT` lists them. -/
inductive gmoMT (C : Tree → Tree → Tree → Prop) : Tree → Tree → Tree → List (Tree × Tree) → Prop where
  | hit {a b r} : C a b r → gmoMT C a b r []
  | leaf {z} : Miss C Tree.leaf z → gmoMT C Tree.leaf z (stem z) []
  | stem {u z} : Miss C (stem u) z → gmoMT C (stem u) z (fork u z) []
  | k {y z} : Miss C (fork Tree.leaf y) z → gmoMT C (fork Tree.leaf y) z y [(fork Tree.leaf y, z)]
  | sk {x y z w L} : Miss C (fork (stem x) y) z → gmoMT C x z (fork Tree.leaf w) L →
      gmoMT C (fork (stem x) y) z w (kl x L ++ [(fork (stem x) y, z)])
  | s {x y z xz yz r L1 L2 L3} : Miss C (fork (stem x) y) z → gmoMT C x z xz L1 →
      (∀ w, xz ≠ fork Tree.leaf w) → gmoMT C y z yz L2 → gmoMT C xz yz r L3 →
      gmoMT C (fork (stem x) y) z r (kl x L1 ++ kl y L2 ++ L3 ++ [(fork (stem x) y, z)])
  | tleaf {w x y} : Miss C (fork (fork w x) y) Tree.leaf →
      gmoMT C (fork (fork w x) y) Tree.leaf w [(fork (fork w x) y, Tree.leaf)]
  | tstem {w x y u r L} : Miss C (fork (fork w x) y) (stem u) → gmoMT C x u r L →
      gmoMT C (fork (fork w x) y) (stem u) r (L ++ [(fork (fork w x) y, stem u)])
  | tfork {w x y u v yu r L1 L2} : Miss C (fork (fork w x) y) (fork u v) →
      gmoMT C y u yu L1 → gmoMT C yu v r L2 →
      gmoMT C (fork (fork w x) y) (fork u v) r (L1 ++ L2 ++ [(fork (fork w x) y, fork u v)])

theorem gmoMT.evalD {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree}
    {L : List (Tree × Tree)} (h : gmoMT C a b r L) : EvalD a b r := by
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

theorem gmo_kl_le (x : Tree) (L : List (Tree × Tree)) : (kl x L).length ≤ L.length := by
  rw [kl_length]; exact kc_le x _

/-- One step of building a cached run: a hit if the cache has an entry. -/
theorem gmoMT.of_miss {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree} {n : Nat}
    (hD : EvalD a b r) (k : Miss C a b → ∃ L, gmoMT C a b r L ∧ L.length ≤ n) :
    ∃ L, gmoMT C a b r L ∧ L.length ≤ n := by
  by_cases hc : ∃ r', C a b r'
  · obtain ⟨r', hc⟩ := hc
    rw [EvalD.det hD (hC _ _ _ hc)]
    exact ⟨[], .hit hc, Nat.zero_le _⟩
  · exact k (fun r' h => hc ⟨r', h⟩)

/-- **A run with optional hits bounds the forced-hit run**: from a correct
cache, the cached run of disp exists and dispatches at most `n`
applications. -/
theorem gmoCR.mt {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree} {n : Nat}
    (h : gmoCR C a b r n) : ∃ L, gmoMT C a b r L ∧ L.length ≤ n := by
  induction h with
  | hit hc => exact ⟨[], .hit hc, Nat.zero_le _⟩
  | leaf z => exact gmoMT.of_miss hC (.leaf z) fun hm => ⟨_, .leaf hm, by simp⟩
  | stem u z => exact gmoMT.of_miss hC (.stem u z) fun hm => ⟨_, .stem hm, by simp⟩
  | k y z => exact gmoMT.of_miss hC (.k y z) fun hm => ⟨_, .k hm, by simp⟩
  | @s x y z xz yz r n1 n2 n3 h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨L1, m1, l1⟩ := ih1
    obtain ⟨L2, m2, l2⟩ := ih2
    obtain ⟨L3, m3, l3⟩ := ih3
    refine gmoMT.of_miss hC ((gmoCR.s h1 h2 h3).evalD hC) fun hm => ?_
    have k1 := gmo_kl_le x L1
    have k2 := gmo_kl_le y L2
    by_cases hk : ∃ w, xz = fork Tree.leaf w
    · obtain ⟨w, rfl⟩ := hk
      have e3 := h3.evalD hC
      have e : r = w := by cases e3; rfl
      subst e
      exact ⟨_, .sk hm m1, by simp only [List.length_append, List.length_singleton]; omega⟩
    · exact ⟨_, .s hm m1 (fun w e => hk ⟨w, e⟩) m2 m3,
        by simp only [List.length_append, List.length_singleton]; omega⟩
  | tleaf w x y => exact gmoMT.of_miss hC (.tleaf w x y) fun hm => ⟨_, .tleaf hm, by simp⟩
  | tstem h1 ih =>
    obtain ⟨L1, m1, l1⟩ := ih
    exact gmoMT.of_miss hC ((gmoCR.tstem h1).evalD hC) fun hm => ⟨_, .tstem hm m1,
      by simp only [List.length_append, List.length_singleton]; omega⟩
  | tfork h1 h2 ih1 ih2 =>
    obtain ⟨L1, m1, l1⟩ := ih1
    obtain ⟨L2, m2, l2⟩ := ih2
    exact gmoMT.of_miss hC ((gmoCR.tfork h1 h2).evalD hC) fun hm => ⟨_, .tfork hm m1 m2,
      by simp only [List.length_append, List.length_singleton]; omega⟩
  | weaken _ hle ih =>
    obtain ⟨L, m, l⟩ := ih
    exact ⟨L, m, by omega⟩

/-! ## The cover lemma -/

/-- `q`, charged by disp's run `L` of `a b`, is dispatched by the cached run
(`Lc`), or charged by disp's run of a cache hit, which is `a b` itself or has
a shorter list. -/
def gmoCov (C : Tree → Tree → Tree → Prop) (a b : Tree) (Lc L : List (Tree × Tree))
    (q : Tree × Tree) : Prop :=
  q ∈ Lc ∨ ∃ x y s L', C x y s ∧ EvalDispT x y s L' ∧ q ∈ L' ∧
    ((x = a ∧ y = b) ∨ L'.length < L.length)

/-- From a sub-run to the run it is part of. -/
theorem gmoCov.lift {C : Tree → Tree → Tree → Prop} {a b x z s : Tree}
    {Lc L Ls Lcs : List (Tree × Tree)} {q : Tree × Tree}
    (hsub : ∀ {r' L'}, EvalDispT x z r' L' → ∀ q ∈ L', gmoCov C x z Lcs L' q)
    (ht : EvalDispT x z s Ls) (hlt : Ls.length < L.length) (hc : ∀ q ∈ Lcs, q ∈ Lc)
    (hq : q ∈ Ls) : gmoCov C a b Lc L q := by
  rcases hsub ht q hq with h | ⟨x', y', s', L', hC', ht', hq', hor⟩
  · exact Or.inl (hc q h)
  · refine Or.inr ⟨x', y', s', L', hC', ht', hq', Or.inr ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | hl
    · have e := (ht'.det ht).2
      subst e
      exact hlt
    · omega

theorem gmo_kl_eq {x : Tree} {L L' : List (Tree × Tree)} {q : Tree × Tree} (h : q ∈ kl x L) :
    kl x L' = L' := by
  by_cases hx : isKLit x = true
  · simp [kl, hx] at h
  · simp [kl, hx]

theorem gmo_kl_len {x : Tree} {L : List (Tree × Tree)} {q : Tree × Tree} (h : q ∈ kl x L) :
    (kl x L).length = L.length := by
  rw [gmo_kl_eq h]

/-- **The cover lemma.** Every application charged by disp's run is
dispatched by the cached run, or charged in disp's run of a cache hit that is
the application itself or has a strictly shorter list. -/
theorem gmoMT.cover {C : Tree → Tree → Tree → Prop} (hC : CacheOK C) {a b r : Tree}
    {Lc : List (Tree × Tree)} (h : gmoMT C a b r Lc) :
    ∀ {r' L}, EvalDispT a b r' L → ∀ q ∈ L, gmoCov C a b Lc L q := by
  induction h with
  | @hit a b r hc =>
    intro r' L ht q hq
    have e := EvalD.det ht.evalD (hC _ _ _ hc)
    exact Or.inr ⟨a, b, r, L, hc, e ▸ ht, hq, Or.inl ⟨rfl, rfl⟩⟩
  | leaf _ => intro r' L ht q hq; cases ht; cases hq
  | stem _ => intro r' L ht q hq; cases ht; cases hq
  | k _ => intro r' L ht q hq; cases ht; exact Or.inl hq
  | @sk x y z w L1 _ h1 ih =>
    intro r' L ht q hq
    cases ht with
    | sk h1' =>
      rcases List.mem_append.1 hq with hq | hq
      · have e := gmo_kl_eq (L' := L1) hq
        have hl := gmo_kl_len hq
        refine gmoCov.lift ih h1' (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => List.mem_append_left _ (by rw [e]; exact hq')) (mem_kl hq).1
      · exact Or.inl (List.mem_append_right _ hq)
    | s h1' hne' _ _ => exact absurd (EvalD.det (h1.evalD hC) h1'.evalD).symm (hne' _)
  | @s x y z xz yz r L1 L2 L3 _ h1 hne h2 h3 ih1 ih2 ih3 =>
    intro r' L ht q hq
    cases ht with
    | sk h1' => exact absurd (EvalD.det (h1.evalD hC) h1'.evalD) (hne _)
    | @s _ _ _ xz' yz' _ L1' L2' L3' h1' _ h2' h3' =>
      have e1 := EvalD.det (h1.evalD hC) h1'.evalD
      have e2 := EvalD.det (h2.evalD hC) h2'.evalD
      subst e1 e2
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with ((hq | hq) | hq) | hq
      · have e := gmo_kl_eq (L' := L1) hq
        have hl := gmo_kl_len hq
        refine gmoCov.lift ih1 h1'
          (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => by simp only [List.mem_append]; rw [e]; exact Or.inl (Or.inl (Or.inl hq')))
          (mem_kl hq).1
      · have e := gmo_kl_eq (L' := L2) hq
        have hl := gmo_kl_len hq
        refine gmoCov.lift ih2 h2'
          (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => by simp only [List.mem_append]; rw [e]; exact Or.inl (Or.inl (Or.inr hq')))
          (mem_kl hq).1
      · refine gmoCov.lift ih3 h3'
          (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => by simp only [List.mem_append]; exact Or.inl (Or.inr hq')) hq
      · subst hq
        exact Or.inl (by simp)
  | tleaf _ => intro r' L ht q hq; cases ht; exact Or.inl hq
  | tstem _ h1 ih =>
    intro r' L ht q hq
    cases ht with
    | tstem h1' =>
      rcases List.mem_append.1 hq with hq | hq
      · exact gmoCov.lift ih h1' (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => List.mem_append_left _ hq') hq
      · exact Or.inl (List.mem_append_right _ hq)
  | tfork _ h1 h2 ih1 ih2 =>
    intro r' L ht q hq
    cases ht with
    | tfork h1' h2' =>
      have e1 := EvalD.det (h1.evalD hC) h1'.evalD
      subst e1
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with (hq | hq) | hq
      · exact gmoCov.lift ih1 h1' (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => by simp only [List.mem_append]; exact Or.inl (Or.inl hq')) hq
      · exact gmoCov.lift ih2 h2' (by simp only [List.length_append, List.length_singleton]; omega)
          (fun q' hq' => by simp only [List.mem_append]; exact Or.inl (Or.inr hq')) hq
      · subst hq
        exact Or.inl (by simp)

/-! ## The memo bound -/

/-- The lists `cut q` for `q ∈ Q`, concatenated. -/
def gmoCat (cut : Tree × Tree → List (Tree × Tree)) : List (Tree × Tree) → List (Tree × Tree)
  | [] => []
  | q :: Q => cut q ++ gmoCat cut Q

/-- The sum of a weight over a list. -/
def gmoSum (w : Tree × Tree → Nat) : List (Tree × Tree) → Nat
  | [] => 0
  | q :: Q => w q + gmoSum w Q

theorem gmoCat_mem {cut : Tree × Tree → List (Tree × Tree)} {p : Tree × Tree} :
    ∀ {Q : List (Tree × Tree)}, p ∈ gmoCat cut Q ↔ ∃ q ∈ Q, p ∈ cut q
  | [] => by simp [gmoCat]
  | q :: Q => by
    simp only [gmoCat, List.mem_append, List.mem_cons, gmoCat_mem (Q := Q)]
    constructor
    · rintro (h | ⟨q', hq', h⟩)
      · exact ⟨q, Or.inl rfl, h⟩
      · exact ⟨q', Or.inr hq', h⟩
    · rintro ⟨q', (rfl | hq'), h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q', hq', h⟩

theorem gmoCat_length (cut : Tree × Tree → List (Tree × Tree)) :
    ∀ Q : List (Tree × Tree), (gmoCat cut Q).length = gmoSum (fun q => (cut q).length) Q
  | [] => rfl
  | q :: Q => by simp only [gmoCat, gmoSum, List.length_append, gmoCat_length cut Q]

theorem gmoSum_mono {w w' : Tree × Tree → Nat} :
    ∀ {Q : List (Tree × Tree)}, (∀ q ∈ Q, w q ≤ w' q) → gmoSum w Q ≤ gmoSum w' Q
  | [], _ => Nat.le_refl _
  | q :: Q, h => by
    have := h q (List.mem_cons_self ..)
    have := gmoSum_mono (Q := Q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [gmoSum]; omega

/-- **A sum of weights each at most `W` is at most `|Q| · W`.** -/
theorem gmoSum_le {w : Tree × Tree → Nat} {W : Nat} :
    ∀ {Q : List (Tree × Tree)}, (∀ q ∈ Q, w q ≤ W) → gmoSum w Q ≤ Q.length * W
  | [], _ => by simp [gmoSum]
  | q :: Q, h => by
    have := h q (List.mem_cons_self ..)
    have := gmoSum_le (Q := Q) fun q' hq' => h q' (List.mem_cons_of_mem _ hq')
    simp only [gmoSum, List.length_cons, Nat.succ_mul]; omega

/-- **Every application disp charges on a member of the cover is dispatched
by the cached run of some member.** -/
theorem gmo_cover {Q : List (Tree × Tree)} {cut : Tree × Tree → List (Tree × Tree)}
    (hQ : ∀ q ∈ Q, ∃ C r, CacheOK C ∧ (∀ x y s, C x y s → (x, y) ∈ Q ∧ (x, y) ≠ q) ∧
      gmoMT C q.1 q.2 r (cut q)) :
    ∀ (N : Nat) (q : Tree × Tree), q ∈ Q → ∀ r L, EvalDispT q.1 q.2 r L → L.length ≤ N →
      ∀ p ∈ L, ∃ q' ∈ Q, p ∈ cut q'
  | 0, q, _, r, L, _, hN, p, hp => by
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e; cases hp
  | N + 1, q, hq, r, L, ht, hN, p, hp => by
    obtain ⟨C, r0, hC, hsup, hmt⟩ := hQ q hq
    rcases hmt.cover hC ht p hp with h | ⟨x, y, s, L', hc, ht', hp', hor⟩
    · exact ⟨q, hq, h⟩
    · obtain ⟨hxy, hne⟩ := hsup x y s hc
      rcases hor with ⟨rfl, rfl⟩ | hlt
      · exact (hne rfl).elim
      · exact gmo_cover hQ N (x, y) hxy s L' ht' (by omega) p hp'

/-- **The memo bound.** If every application `q` of `Q` has a run of cost at
most `w q` in which the hits are on other applications of `Q`, the memoizing
evaluator, from the empty table, runs each `q ∈ Q` within `Σ_{q' ∈ Q} w q'`
dispatches. -/
theorem gmoMemo_bound {Q : List (Tree × Tree)} {w : Tree × Tree → Nat}
    (hQ : ∀ q ∈ Q, ∃ C r n, CacheOK C ∧ (∀ x y s, C x y s → (x, y) ∈ Q ∧ (x, y) ≠ q) ∧
      gmoCR C q.1 q.2 r n ∧ n ≤ w q)
    {q : Tree × Tree} (hq : q ∈ Q) {r : Tree} {n : Nat} {M' : Memo}
    (h : EvalMS .app [] q.1 q.2 r n M') : n ≤ gmoSum w Q := by
  have hex : ∀ q : Tree × Tree, ∃ Lc : List (Tree × Tree), q ∈ Q →
      (∃ C r, CacheOK C ∧ (∀ x y s, C x y s → (x, y) ∈ Q ∧ (x, y) ≠ q) ∧
        gmoMT C q.1 q.2 r Lc) ∧ Lc.length ≤ w q := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨C, r, n, hC, hsup, hcr, hn⟩ := hQ q hq
      obtain ⟨L, hL, hl⟩ := hcr.mt hC
      exact ⟨L, fun _ => ⟨⟨C, r, hC, hsup, hL⟩, by omega⟩⟩
    · exact ⟨[], fun h => absurd h hq⟩
  let cut := fun q => Classical.choose (hex q)
  have hcut : ∀ q, q ∈ Q → (∃ C r, CacheOK C ∧ (∀ x y s, C x y s → (x, y) ∈ Q ∧ (x, y) ≠ q) ∧
      gmoMT C q.1 q.2 r (cut q)) ∧ (cut q).length ≤ w q :=
    fun q => Classical.choose_spec (hex q)
  obtain ⟨hD, _⟩ := h.evalD MemoOK.nil
  obtain ⟨m, hd⟩ := hD.disp
  obtain ⟨L, ht, _⟩ := hd.trace
  rw [h.nil_distinct ht]
  have hsub : (distinct L).length ≤ (gmoCat cut Q).length := by
    refine List.Nodup.length_le_of_subset (nodup_distinct L) (fun p hp => ?_)
    obtain ⟨q', hq', hp'⟩ := gmo_cover (cut := cut) (fun q hq => (hcut q hq).1) L.length q hq _ L ht
      (Nat.le_refl _) p (mem_distinct.1 hp)
    exact gmoCat_mem.2 ⟨q', hq', hp'⟩
  rw [gmoCat_length] at hsub
  exact Nat.le_trans hsub (gmoSum_mono fun q hq => (hcut q hq).2)

end Tree
end TreeCalculus
