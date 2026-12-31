/-
# Exact symbolic S-frontiers of the original equal-budget bare bot

An affordable evaluation certificate cannot hide its final evaluation
behind arbitrary propositional MP formulas: the full-constructor provenance
theorem exposes the exact R2 instance and all three supported premises.
For the second query the intermediate values are fixed by actual evaluation.
Every supporting axiom is an accepted original-checker leaf on an MP path.

Not proved here. This is not a proof of an unavoidable R3 occurrence or of
eventual equal-budget defection. The supported S-premises need not be short
standalone certificates. No size-preserving normalization is assumed.
-/
import TreeCalculus.GatBarePushProvenance
import TreeCalculus.GatBareStretch15Exhaustion

namespace TreeCalculus
namespace Gat

/-- Uniform frontier for either original query and every opponent. Only
the stored source certificate is bounded; provenance size is not bounded. -/
theorem gbpAffordable_bare_step {k j : Nat} (hk : 6 ≤ k) {t Y v : Tree}
    (hb : t.size ≤ k) (h : gbpEval t (gbsBareP k j) Y v) :
    ∃ az bz,
      gbpR2At t (gbsBareP1 gpwSearchT gpbAx k j) gpbI Y az bz v ∧
      gbpEval t (gbsBareP1 gpwSearchT gpbAx k j) Y az ∧
      gbpEval t gpbI Y bz ∧ gbpEval t az bz v := by
  have hS : gbsBareP k j ≠ gpwSearchT := by
    intro he
    have hs := r15BareStretch_source_gt_search k j
    rw [he] at hs
    omega
  have hRun : ∀ u, gbpAt (gpwPRun u (gbsBareP k j) Y) t →
      Tree.ap (gpwFuel u) (gbsBareP k j) Y ≠ some v := by
    intro u hu hv
    have hd := r15BareStretch_bare_ap_lower hk hv
    have hf := r15BareStretch_fuel_lt_size u
    have hs := gbpAt_size hu
    simp only [gpwPRun, Tree.size] at hs
    omega
  obtain ⟨a, b, az, bz, he, ha, h1, h2, h3⟩ := gbpEval_step_of_no_run h hS hRun
  have hab : gbsBareP1 gpwSearchT gpbAx k j = a ∧ gpbI = b := by
    simpa only [gbsBareP, gbsBarePBOf, Tree.fork.injEq, Tree.stem.injEq] using he
  obtain ⟨rfl, rfl⟩ := hab
  exact ⟨az, bz, ha, h1, h2, h3⟩

/-- Actual deterministic intermediate value of the unchanged bot against DB.
This uses original soundness to reject DB's impossible cooperation query. -/
theorem gbpBareP1_DB_eval (k j : Nat) :
    Tree.Eval (gbsBareP1 gpwSearchT gpbAx k j) gfbDB (.fork .leaf Tree.ff) := by
  have hn : ¬ gpwPrv gpbAx k (gpwEv gfbDB (gbsBareP k j) Tree.tt) := by
    intro hp
    obtain ⟨n, h⟩ := gpwSound_prv gpbAx_true hp
    exact gpbTT_ne_FF (gpvAp_K h)
  have hs := (gpbSearch1_ff k (gpwEv gfbDB (gbsBareP k j) Tree.tt)).2 hn
  have hc := (gbsBareC1_eval k j gfbDB Tree.ff).2 hs
  exact gfbComp_eval hc (gbsBareD_ff gpwSearchT gpbAx j).eval

/-- Exact symbolic second-query decomposition below all propositional
intermediates, with the actual three evaluation premises of its R2 leaf. -/
theorem gbpAffordable_second_decompose {k : Nat} (hk : 6 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    gbpR2At t (gbsBareP1 gpwSearchT gpbAx k k) gpbI
        gfbDB (.fork .leaf Tree.ff) gfbDB Tree.ff ∧
      gbpEval t (gbsBareP1 gpwSearchT gpbAx k k) gfbDB (.fork .leaf Tree.ff) ∧
      gbpEval t gpbI gfbDB gfbDB ∧
      gbpEval t (.fork .leaf Tree.ff) gfbDB Tree.ff := by
  have hr := gpwChk_iff.1 hc
  have ht : t.size ≤ k := by have := gpwR_size hr rfl; omega
  obtain ⟨az, bz, ha, h1, h2, h3⟩ :=
    gbpAffordable_bare_step hk ht (gbpChecked_provenance hc)
  have he1 := Tree.Eval.det (gbpEval_eval h1) (gbpBareP1_DB_eval k k)
  have he2 := Tree.Eval.det (gbpEval_eval h2) (gpbI_run gfbDB).eval
  subst az
  subst bz
  exact ⟨ha, h1, h2, h3⟩

/-- Native acceptance and occurrence of the exact R2 leaf forced by an
affordable second certificate. This is stronger than an MP-root statement. -/
theorem gbpAffordable_second_R2_checked {k : Nat} (hk : 6 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ p u, let A := gbsBareP1 gpwSearchT gpbAx k k
      let leaf := gpwPAx u (.fork (.fork A gpbI) p)
      gbpAt leaf t ∧
        gpwChk gpbAx .leaf leaf =
          some (gfbR2 A gpbI gfbDB (.fork .leaf Tree.ff) gfbDB Tree.ff, leaf.size) ∧
        leaf.size ≤ c := by
  obtain ⟨ha, _⟩ := gbpAffordable_second_decompose hk hc hb
  obtain ⟨p, u, hu, hl⟩ := gbpR2At_checked ha
  have hs := gbpAt_size hu
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨p, u, hu, hl, by omega⟩

/-- A restricted-fragment original-bot consequence: if no affordable
original certificate contains the exact required R2 instance, self-play
defects at that equal budget. The excluded rule instances are explicit;
all other original constructors remain available. -/
theorem gbpDiagonal_defect_of_R2_gap {k : Nat} (hk : 6 ≤ k)
    (hgap : ∀ t c,
      gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) gfbDB Tree.ff, c) →
      c ≤ k → ¬ gbpR2At t (gbsBareP1 gpwSearchT gpbAx k k) gpbI
        gfbDB (.fork .leaf Tree.ff) gfbDB Tree.ff) :
    Tree.Eval (gbsBareP k k) (gbsBareP k k) Tree.ff := by
  apply (gbsBareP_defect_iff k k _).2
  rintro ⟨_, t, c, ht, hb⟩
  have hc := gpwChk_of_R ht
  exact hgap t c hc hb (gbpAffordable_second_decompose hk hc hb).1

end Gat
end TreeCalculus
