/-
# Actual costly reflection with accepted object antecedents

The finite stored-rank argument can be applied to the stronger supplied
evidence without selecting an irrelevant supported axiom. The expensive
reflection lies in this evidence derivation and on the actual execution's
S-route. Literal non-reentry identifies its query, as in the queued
checkpoint; the new conclusion also exposes an accepted premise proof.

Not proved here. The premise certificates have their own exact grades,
with no source-budget upper bound. Even the joint conclusion below is
not a strict paid dependency cycle or joint-query exclusion. No cheap
unboxing or size-preserving normalization is assumed. This continuation,
and its Joint/NoReentry prerequisites, await remote validation and review.
Neither this module nor Joint is added to the queued target.
-/
import TreeCalculus.GatBarePushResources
import TreeCalculus.GatBarePushJoint

namespace TreeCalculus
namespace Gat

def gbpSuppliedExpensiveTrace (t F X V : Tree) (B : Nat) : Prop :=
  ∃ kN φ v, gbpSuppliedReflection t kN φ v ∧
    gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) v ∧
    3 ^ B ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v

/-- The finite-rank proof uses the very same stored support and actual
counts as Quantitative. Only its reflection witness is strengthened. -/
theorem gbpSupplied_rank_bound_on_trace {t f x v : Tree}
    (h : gbpSuppliedEval t f x v) {B : Nat} (hsize : t.size ≤ B) :
    ∀ F X V, gbpSRoute F X V f x v →
      (∀ kN φ w, gbpSuppliedReflection t kN φ w →
        gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) w →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ B) →
      gbpCount f x v < 3 ^ (B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1) := by
  induction h with
  | run u f x v hu hv =>
    intro F X V hroute hcheap
    obtain ⟨m, hm, hb⟩ := r15BareStretch_ap_cost (gpwFuel u) f x v hv
    have hs := gbpAt_size hu
    have hf := r15BareStretch_fuel_lt_size u
    have he := gbpCount_eq hm
    have hd : gpwFuel u ≤ B := by simp only [gpwPRun, Tree.size] at hs; omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show gpwFuel u ≤ B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1 by omega)
    have hc : gbpCount f x v < 3 ^ (gpwFuel u) := by rw [he]; exact hb
    exact Nat.lt_of_lt_of_le hc hp
  | r1 kN φ p ha hcert hp =>
    intro F X V hroute hcheap
    have hb := hcheap kN φ Tree.tt (Or.inl ⟨rfl, ha, p, hcert, gbpRebuild_checked hcert, hp⟩) hroute
    exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  | r3 kN φ p ha hcert hp =>
    intro F X V hroute hcheap
    have hb := hcheap kN φ Tree.ff (Or.inr ⟨rfl, ha, p, hcert, gbpRebuild_checked hcert⟩) hroute
    exact Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  | step a b z az bz r _ h1 h2 h3 ih1 ih2 ih3 =>
    intro F X V hroute hcheap
    have e1 := gbpSuppliedEval_erase h1
    have e2 := gbpSuppliedEval_erase h2
    have e3 := gbpSuppliedEval_erase h3
    have ev1 := gbpEval_eval e1
    have ev2 := gbpEval_eval e2
    have ev3 := gbpEval_eval e3
    have route1 := gbpSRoute_trans hroute (.left ev1 ev2 ev3 (.refl _ _ _))
    have route2 := gbpSRoute_trans hroute (.middle ev1 ev2 ev3 (.refl _ _ _))
    have route3 := gbpSRoute_trans hroute (.right ev1 ev2 ev3 (.refl _ _ _))
    have hc1 := gbpEval_count e1
    have hc2 := gbpEval_count e2
    have hc3 := gbpEval_count e3
    have he := gbpCount_eq (Tree.EvalC.s hc1 hc2 hc3)
    have hl1 : gbpCount a z az < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hl2 : gbpCount b z bz < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hl3 : gbpCount az bz r < gbpCount (.fork (.stem a) b) z r := by rw [he]; omega
    have hs1 := gbpBelow_step (gbpEval_rank_mem e1) hl1
    have hs2 := gbpBelow_step (gbpEval_rank_mem e2) hl2
    have hs3 := gbpBelow_step (gbpEval_rank_mem e3) hl3
    have hp1 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount a z az) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hp2 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount b z bz) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hp3 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount az bz r) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) z r) by omega)
    have hb1 := Nat.lt_of_lt_of_le (ih1 F X V route1 hcheap) hp1
    have hb2 := Nat.lt_of_lt_of_le (ih2 F X V route2 hcheap) hp2
    have hb3 := Nat.lt_of_lt_of_le (ih3 F X V route3 hcheap) hp3
    rw [Nat.pow_succ]
    omega

/-- A runtime larger than the finite stored-rank ceiling requires a
costly supplied reflection on the exact execution route. This hypothesis
is discharged by the old eager-search bound in the applications below. -/
theorem gbpSupplied_big_trace {t F X V : Tree} {k : Nat}
    (h : gbpSuppliedEval t F X V) (ht : t.size ≤ k)
    (hl : 3 ^ (2 * k + 1) ≤ gbpCount F X V) :
    gbpSuppliedExpensiveTrace t F X V k := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcheap : ∀ kN φ w, gbpSuppliedReflection t kN φ w →
      gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) w →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ k := by
    intro kN φ w hr hroute
    apply Nat.lt_of_not_le
    intro hb
    exact hn ⟨kN, φ, w, hr, hroute, hb⟩
  have hb := gbpSupplied_rank_bound_on_trace h ht F X V (.refl _ _ _) hcheap
  have hs := gbpBelow_le (gbpRanks t) (gbpCount F X V)
  rw [gbpRanks_length] at hs
  have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
    (show k + gbpBelow (gbpRanks t) (gbpCount F X V) + 1 ≤ 2 * k + 1 by omega)
  omega

theorem gbpAffordable_supplied_bare_trace {k j : Nat} (hk : 9 ≤ k)
    {t Y v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) Y v, c))
    (hb : c ≤ k) : gbpSuppliedExpensiveTrace t (gbsBareP k j) Y v k := by
  have h := gbpChecked_supplied hc
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  apply gbpSupplied_big_trace h (by omega)
  have hcount := gbpEval_count (gbpSuppliedEval_erase h)
  have hl := r15BareStretch_bare_double_exponential (by omega : 3 ≤ k) hcount
  have hp := gbpRuntime_vs_exhaustion hk
  omega

/-- Stronger than exact axiom occurrence: the negative-box premise has
an actual original certificate. Its grade is exposed but not bounded by c
or k. This is the remaining quantitative separation in the main problem. -/
theorem gbpAffordable_DB_supplied_negative {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    gbpAxAt t (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt))) ∧
    ∃ p, gbpRebuild t p (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf) ∧
      gpwChk gpbAx .leaf p =
        some (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf, p.size) := by
  obtain ⟨kN, φ, w, href, hroute, hcost⟩ := gbpAffordable_supplied_bare_trace hk hc hb
  have hlarge : 3000 < gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w :=
    Nat.lt_of_lt_of_le (gbpNine_search_large hk) hcost
  have hfocus := gbpBare_DB_route_focus hroute hlarge
  obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root (gbpFirstDBSearch_eval k j) hfocus hlarge
  have hkn := congrArg (fun q => gfbFst (gfbSnd q)) hq
  have hφ := congrArg (fun q => gfbSnd (gfbSnd q)) hq
  change kN = gpwN k at hkn
  change φ = gpwEv gfbDB (gbsBareP k j) Tree.tt at hφ
  subst kN
  subst φ
  subst w
  rcases href with ⟨he, _, _⟩ | ⟨_, ha, hp⟩
  · exact False.elim (gpbTT_ne_FF he.symm)
  · exact ⟨ha, hp⟩

/-- Exact negative antecedent extraction with a finite original-source
dependency table and exact reconstruction mass. The table length is paid
by source.size; frontier multiplicity is exposed rather than bounded. -/
theorem gbpAffordable_DB_negative_resources {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ (p : Tree) (ps table : List Tree),
      let N := gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf
      gpwChk gpbAx .leaf p = some (N, p.size) ∧ gbpRebuild t p N ∧
        gbpFrontier p ps ∧ table.length = c ∧
        (∀ l, l ∈ ps → l ∈ table) ∧ gbpLeafMass ps = p.size + 5 := by
  obtain ⟨_, p, hp, hcP⟩ := gbpAffordable_DB_supplied_negative hk hc hb
  obtain ⟨ps, table, hfront, hlen, hmem, hmass⟩ := gbpRebuild_finite_support hp
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨p, ps, table, hcP, hp, hfront, by omega, hmem, hmass⟩

/-- Follow the actual route in the supplied derivation. In particular,
there is no selection of an enabled but unused axiom from the source. -/
theorem gbpSupplied_pullback_search {t F X V : Tree} (h : gbpSuppliedEval t F X V)
    {k : Nat} (hk : 9 ≤ k) (ht : t.size ≤ k) :
    ∀ q w, 3 ^ k ≤ gbpCount gpwSearchT q w →
      gbpSRoute F X V gpwSearchT q w → gbpSuppliedEval t gpwSearchT q w := by
  induction h with
  | run u f x v hu hv =>
    intro q w hlarge hroute
    obtain ⟨m, hm, hb⟩ := r15BareStretch_ap_cost (gpwFuel u) f x v hv
    have hs := gbpAt_size hu
    have hf := r15BareStretch_fuel_lt_size u
    have hrun := gbpCount_eq hm
    have hsub := gbpSRoute_count_le hroute
    have hd : gpwFuel u ≤ k := by simp only [gpwPRun, Tree.size] at hs; omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hd
    omega
  | r1 kN φ p ha hcert hp =>
    intro q w hlarge hroute
    have he := gbpEval_eval (gbpSuppliedEval_erase (.r1 kN φ p ha hcert hp))
    obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst q
    subst w
    exact .r1 kN φ p ha hcert hp
  | r3 kN φ p ha hcert hp =>
    intro q w hlarge hroute
    have he := gbpEval_eval (gbpSuppliedEval_erase (.r3 kN φ p ha hcert hp))
    obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst q
    subst w
    exact .r3 kN φ p ha hcert hp
  | step a b z az bz r ha h1 h2 h3 ih1 ih2 ih3 =>
    intro q w hlarge hroute
    cases hroute with
    | refl => exact .step _ _ _ _ _ _ ha h1 h2 h3
    | left he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval (gbpSuppliedEval_erase h1))
      have eq2 := Tree.Eval.det he2 (gbpEval_eval (gbpSuppliedEval_erase h2))
      subst eq1
      subst eq2
      exact ih1 q w hlarge hr
    | middle he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval (gbpSuppliedEval_erase h1))
      have eq2 := Tree.Eval.det he2 (gbpEval_eval (gbpSuppliedEval_erase h2))
      subst eq1
      subst eq2
      exact ih2 q w hlarge hr
    | right he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval (gbpSuppliedEval_erase h1))
      have eq2 := Tree.Eval.det he2 (gbpEval_eval (gbpSuppliedEval_erase h2))
      subst eq1
      subst eq2
      exact ih3 q w hlarge hr

theorem gbpSupplied_exact_search {t : Tree} {k : Nat} (hk : 9 ≤ k)
    (ht : t.size ≤ k) {φ v : Tree}
    (h : gbpSuppliedEval t gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v) :
    gbpSuppliedReflection t (gpwN k) φ v := by
  have heval := gbpEval_eval (gbpSuppliedEval_erase h)
  have hbig := gbpLiteral_search_rank_large hk heval
  obtain ⟨kN, ψ, w, href, hroute, hcost⟩ := gbpSupplied_big_trace h ht (by omega)
  obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root heval hroute
    (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hcost)
  have hkn := congrArg (fun q => gfbFst (gfbSnd q)) hq
  have hψ := congrArg (fun q => gfbSnd (gfbSnd q)) hq
  change kN = gpwN k at hkn
  change ψ = φ at hψ
  subst kN
  subst ψ
  subst w
  exact href

/-- Both R1 premises have actual closed original certificates, even when
the source proof used arbitrary higher-order MP and arbitrary run shortcuts.
The two reconstructed premise grades are not silently bounded by k. -/
theorem gbpAffordable_first_supplied_boxes {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c)) (hb : c ≤ k) :
    (∃ p, gbpRebuild t p (gpwBx k (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt)) ∧
      gpwChk gpbAx .leaf p = some
      (gpwBx k (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt), p.size) ∧
      gbpBoxOrigin t (gpwN k) (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt)) ∧
    (∃ q, gbpRebuild t q (gpwBx k (gpwEv (gbsBareP k k) gfbDB Tree.ff)) ∧
      gpwChk gpbAx .leaf q = some
      (gpwBx k (gpwEv (gbsBareP k k) gfbDB Tree.ff), q.size) ∧
      gbpBoxOrigin t (gpwN k) (gpwEv (gbsBareP k k) gfbDB Tree.ff)) := by
  have h := gbpChecked_supplied hc
  have heval := gbpEval_eval (gbpSuppliedEval_erase h)
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  have ht : t.size ≤ k := by omega
  obtain ⟨hr1, hr2⟩ := gbpBare_coop_search_routes heval
  simp only [gfbQuery] at hr1 hr2
  obtain ⟨hp1, hp2⟩ := (gbsBareP_coop_iff k k (gbsBareP k k)).1 heval
  have hs1 := (gpbSearch1_tt k _).2 hp1
  have hs2 := (gpbSearch1_tt k _).2 hp2
  have hb1 := gbpLiteral_search_rank_large hk hs1
  have hb2 := gbpLiteral_search_rank_large hk hs2
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 3) (show k ≤ 2 * k + 1 by omega)
  have h1 := gbpSupplied_pullback_search h hk ht _ _ (by omega) hr1
  have h2 := gbpSupplied_pullback_search h hk ht _ _ (by omega) hr2
  have href1 := gbpSupplied_exact_search hk ht h1
  have href2 := gbpSupplied_exact_search hk ht h2
  constructor
  · rcases href1 with ⟨_, _, hp⟩ | ⟨he, _, _⟩
    · exact hp
    · exact False.elim (gpbTT_ne_FF he)
  · rcases href2 with ⟨_, _, hp⟩ | ⟨he, _, _⟩
    · exact hp
    · exact False.elim (gpbTT_ne_FF he)

/-- The new joint structure is three OBJECT premise certificates. It is
still not a contradiction: paid descent of their grades is unresolved. -/
theorem gbpAffordable_pair_supplied {k : Nat} (hk : 9 ≤ k)
    {t u : Tree} {a b : Nat}
    (ht : gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, a)) (ha : a ≤ k)
    (hu : gpwChk gpbAx .leaf u = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, b)) (hb : b ≤ k) :
    (∃ p, gbpRebuild t p (gpwBx k (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt)) ∧
      gpwChk gpbAx .leaf p = some
      (gpwBx k (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt), p.size) ∧
      gbpBoxOrigin t (gpwN k) (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt)) ∧
    (∃ q, gbpRebuild t q (gpwBx k (gpwEv (gbsBareP k k) gfbDB Tree.ff)) ∧
      gpwChk gpbAx .leaf q = some
      (gpwBx k (gpwEv (gbsBareP k k) gfbDB Tree.ff), q.size) ∧
      gbpBoxOrigin t (gpwN k) (gpwEv (gbsBareP k k) gfbDB Tree.ff)) ∧
    (∃ r, gbpRebuild u r (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k k) Tree.tt)) .leaf) ∧
      gpwChk gpbAx .leaf r = some
      (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k k) Tree.tt)) .leaf, r.size)) := by
  obtain ⟨hA, hB⟩ := gbpAffordable_first_supplied_boxes hk ht ha
  exact ⟨hA, hB, (gbpAffordable_DB_supplied_negative hk hu hb).2⟩

end Gat
end TreeCalculus
