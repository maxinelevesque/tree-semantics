/-
# Exact query dependencies on both sides of original bare self-play

This continuation leaves the queued quantitative/non-reentry checkpoint
unchanged. It pulls provenance back along a long actual literal-search
subexecution: a small run cannot cover it, and a reflected ancestor can
only be that same call by operational non-reentry.

Not proved here. Query-specific R1/R3 leaves do not extract affordable
proofs of their boxed or negative-box premises. Joint affordable Ak/Bk
exclusion and eventual equal-budget defection remain open. No
size-preserving normalization, proof-sharing elimination or antecedent
cost bound is assumed. This file is a draft pending remote validation.
-/
import TreeCalculus.GatBarePushNoReentry

namespace TreeCalculus
namespace Gat

theorem gbpNine_search_large {k : Nat} (hk : 9 ≤ k) : 3000 < 3 ^ k := by
  have h9 : 3000 < 3 ^ 9 := by decide
  have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hk
  omega

/-- Every long literal-search subexecution of supported evidence has its own
supported evidence. An affordable run shortcut cannot cover it; a reflected
ancestor is fixed to the same query/result by the literal compiler theorem. -/
theorem gbpEval_pullback_search {t F X V : Tree} (h : gbpEval t F X V)
    {k : Nat} (hk : 9 ≤ k) (ht : t.size ≤ k) :
    ∀ q w, 3 ^ k ≤ gbpCount gpwSearchT q w →
      gbpSRoute F X V gpwSearchT q w → gbpEval t gpwSearchT q w := by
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
  | r1 kN φ ha hp =>
    intro q w hlarge hroute
    have he := gbpEval_eval (gbpEval.r1 kN φ ha hp)
    obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst q
    subst w
    exact .r1 kN φ ha hp
  | r3 kN φ ha hp =>
    intro q w hlarge hroute
    have he := gbpEval_eval (gbpEval.r3 kN φ ha hp)
    obtain ⟨hq, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst q
    subst w
    exact .r3 kN φ ha hp
  | step a b z az bz r ha h1 h2 h3 ih1 ih2 ih3 =>
    intro q w hlarge hroute
    cases hroute with
    | refl => exact .step _ _ _ _ _ _ ha h1 h2 h3
    | left he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval h1)
      have eq2 := Tree.Eval.det he2 (gbpEval_eval h2)
      subst eq1
      subst eq2
      exact ih1 q w hlarge hr
    | middle he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval h1)
      have eq2 := Tree.Eval.det he2 (gbpEval_eval h2)
      subst eq1
      subst eq2
      exact ih2 q w hlarge hr
    | right he1 he2 he3 hr =>
      have eq1 := Tree.Eval.det he1 (gbpEval_eval h1)
      have eq2 := Tree.Eval.det he2 (gbpEval_eval h2)
      subst eq1
      subst eq2
      exact ih3 q w hlarge hr

/-- The original eager search lower bound applies to either Boolean answer
and to every sentence, not only the bot's negative first query. -/
theorem gbpLiteral_search_rank_large {k : Nat} (hk : 9 ≤ k) {φ v : Tree}
    (h : Tree.Eval gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v) :
    3 ^ (2 * k + 1) < gbpCount gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v := by
  obtain ⟨m, hm⟩ := h.cost
  have he := gbpCount_eq hm
  have hl := r15BareStretch_search_count_lower hm
  rw [gpwVal_N] at hl
  have hd := r15BareStretch_count_double (k - 3)
  have hs : k - 3 + 2 = k - 1 := by omega
  rw [hs] at hd
  have hx := gbpRuntime_vs_exhaustion hk
  omega

/-- Exact symbolic reflection of a literal budget-k search, supported by an
arbitrary size-at-most-k original certificate. No standalone proof of this
subcall, and no size bound on its extracted derivation, is required. -/
theorem gbpEval_search_exact_reflection {t : Tree} {k : Nat} (hk : 9 ≤ k)
    (ht : t.size ≤ k) {φ v : Tree}
    (h : gbpEval t gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v) :
    gbpReflected t (gpwN k) φ v := by
  classical
  have heval := gbpEval_eval h
  have hbig := gbpLiteral_search_rank_large hk heval
  have hex : gbpExpensiveTraceReflection t gpwSearchT
      (.fork gpbAx (.fork (gpwN k) φ)) v k := by
    apply Classical.byContradiction
    intro hn
    have hcheap : ∀ kN ψ w, gbpReflected t kN ψ w →
        gbpSRoute gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v
          gpwSearchT (.fork gpbAx (.fork kN ψ)) w →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN ψ)) w < 3 ^ k := by
      intro kN ψ w hr hroute
      apply Nat.lt_of_not_le
      intro hb
      exact hn ⟨kN, ψ, w, hr, hroute, hb⟩
    have hb := gbpEval_rank_bound_on_trace h ht gpwSearchT
      (.fork gpbAx (.fork (gpwN k) φ)) v (.refl _ _ _) hcheap
    have hs := gbpBelow_le (gbpRanks t)
      (gbpCount gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v)
    rw [gbpRanks_length] at hs
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show k + gbpBelow (gbpRanks t)
        (gbpCount gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v) + 1 ≤ 2 * k + 1 by omega)
    omega
  obtain ⟨kN, ψ, w, href, hroute, hcost⟩ := hex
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

/-- Both actual searches are S-subexecutions of a cooperating original bare
call. Query construction, source names, and all returned values are literal. -/
theorem gbpBare_coop_search_routes {k j : Nat} {Y : Tree}
    (h : Tree.Eval (gbsBareP k j) Y Tree.tt) :
    gbpSRoute (gbsBareP k j) Y Tree.tt gpwSearchT
      (gfbQuery gpbAx k (gpwEv Y (gbsBareP k j) Tree.tt)) Tree.tt ∧
    gbpSRoute (gbsBareP k j) Y Tree.tt gpwSearchT
      (gfbQuery gpbAx j (gpwEv Y gfbDB Tree.ff)) Tree.tt := by
  obtain ⟨hp1, hp2⟩ := (gbsBareP_coop_iff k j Y).1 h
  have hs1 := (gpbSearch1_tt k _).2 hp1
  have hs2 := (gpbSearch1_tt j _).2 hp2
  obtain ⟨n1, hn1, hQ1⟩ := gbsBareQ1_run gpwSearchT gpbAx k j Y
  obtain ⟨n2, hn2, hQ2⟩ := gbsBareQ2_run gpbAx j Y
  have hC1 : Tree.Eval (gbsBareC1 gpwSearchT gpbAx k j) Y Tree.tt :=
    gfbComp_eval hQ1.eval hs1
  have hC2 : Tree.Eval (gbsBareC2 gpwSearchT gpbAx j) Y Tree.tt :=
    gfbComp_eval hQ2.eval hs2
  have hD := (gbsBareD_tt gpwSearchT gpbAx j).eval
  have hP1 : Tree.Eval (gbsBareP1 gpwSearchT gpbAx k j) Y
      (gbsBareC2 gpwSearchT gpbAx j) := gfbComp_eval hC1 hD
  have hI := (gpbI_run Y).eval
  constructor
  · exact gbpSRoute.left hP1 hI hC2
      (gbpSRoute.middle (Tree.Eval.k _ _) hC1 hD
        (gbpSRoute.right (Tree.Eval.k _ _) hQ1.eval hs1 (.refl _ _ _)))
  · exact gbpSRoute.right hP1 hI hC2
      (gbpSRoute.right (Tree.Eval.k _ _) hQ2.eval hs2 (.refl _ _ _))

/-- An affordable self-cooperation certificate needs BOTH original R1 query
instances, not just one unspecified reflection. This is a necessary
dependency statement, not the desired joint-query impossibility theorem. -/
theorem gbpAffordable_first_two_R1 {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t =
      some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c)) (hb : c ≤ k) :
    gbpR1At t (gpwN k) (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt) ∧
      gbpR1At t (gpwN k) (gpwEv (gbsBareP k k) gfbDB Tree.ff) := by
  have h := gbpChecked_provenance hc
  have heval := gbpEval_eval h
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
  have h1 := gbpEval_pullback_search h hk ht _ _ (by omega) hr1
  have h2 := gbpEval_pullback_search h hk ht _ _ (by omega) hr2
  have href1 := gbpEval_search_exact_reflection hk ht h1
  have href2 := gbpEval_search_exact_reflection hk ht h2
  constructor
  · rcases href1 with ⟨_, ha, _⟩ | ⟨he, _, _⟩
    · exact ha
    · exact False.elim (gpbTT_ne_FF he)
  · rcases href2 with ⟨_, ha, _⟩ | ⟨he, _, _⟩
    · exact ha
    · exact False.elim (gpbTT_ne_FF he)

/-- Combined original diagonal dependency obligations. Both certificates and
both budgets are unchanged. No contradiction or cost-free box elimination
is inferred from these three accepted axiom occurrences. -/
theorem gbpAffordable_pair_rules {k : Nat} (hk : 9 ≤ k) {p q : Tree} {a b : Nat}
    (hp : gpwChk gpbAx .leaf p =
      some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, a)) (ha : a ≤ k)
    (hq : gpwChk gpbAx .leaf q = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, b)) (hb : b ≤ k) :
    (gbpR1At p (gpwN k) (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt) ∧
      gbpR1At p (gpwN k) (gpwEv (gbsBareP k k) gfbDB Tree.ff)) ∧
    gbpAxAt q (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k k) Tree.tt))) :=
  ⟨gbpAffordable_first_two_R1 hk hp ha, gbpAffordable_second_exact_R3 hk hq hb⟩

end Gat
end TreeCalculus
