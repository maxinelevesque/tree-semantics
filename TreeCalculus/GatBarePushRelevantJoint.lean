/-
# Jointly paid actual Ak/Bk demands

Both original searches in self-cooperation have their own demanded R1
applications in one normalized native proof. They are distinct terminal
nodes of its positive dependency tree. A literal MP frontier cut charges
both physical occurrences, including repeated original support, to the
same copied/discarded resource account.

Not proved here. These are proofs of the original boxes, not cheap proofs
of their contents. The copying account is not uniformly linear (see
DemandGrowth). Joint strict descent and unrestricted diagonal defection
remain open. NEW c2 source only, unbuilt and unreviewed.
-/
import TreeCalculus.GatBarePushRelevantTrace

namespace TreeCalculus
namespace Gat

theorem gbpRelevant_big_trace_in {t n N F X V : Tree} {k : Nat}
    (h : gbpRelevantEval n F X V) (hb : gbpRebuild t n (gpwEv F X V))
    (hnode : gbpDemandNode n N) (ht : t.size ≤ k)
    (hl : 3 ^ (2 * k + 1) ≤ gbpCount F X V) :
    gbpRelevantExpensiveTrace N F X V k := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcheap : ∀ kN φ w, gbpRelevantReflection N kN φ w →
      gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) w →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ k := by
    intro kN φ w hr hroute
    apply Nat.lt_of_not_le
    intro hlarge
    exact hn ⟨kN, φ, w, hr, hroute, hlarge⟩
  have hb' := gbpRelevant_rank_bound h hb hnode ht F X V (.refl _ _ _) hcheap
  have hs := gbpBelow_le (gbpRanks t) (gbpCount F X V)
  rw [gbpRanks_length] at hs
  have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
    (show k + gbpBelow (gbpRanks t) (gbpCount F X V) + 1 ≤ 2 * k + 1 by omega)
  omega

/-- Pullback returns an actual physical proof node and its original-source
rebuild, rather than rebuilding the subcall with untracked sharing. -/
theorem gbpRelevant_pullback_search {n F X V : Tree} (h : gbpRelevantEval n F X V) :
    ∀ {t : Tree} {k : Nat}, gbpRebuild t n (gpwEv F X V) →
      9 ≤ k → t.size ≤ k → ∀ query w,
      3 ^ k ≤ gbpCount gpwSearchT query w →
      gbpSRoute F X V gpwSearchT query w →
      ∃ m, gbpDemandNode m n ∧ gbpRelevantEval m gpwSearchT query w ∧
        gbpRebuild t m (gpwEv gpwSearchT query w) := by
  induction h with
  | @run u f x v hv =>
    intro t k hb hk ht query w hlarge hroute
    have hu := gbpRebuild_opaque_at hb (.refl _) (.run _ _ _)
    obtain ⟨m, hm, hcost⟩ := r15BareStretch_ap_cost (gpwFuel u) f x v hv
    have hs := gbpAt_size hu
    have hf := r15BareStretch_fuel_lt_size u
    have hrun := gbpCount_eq hm
    have hsub := gbpSRoute_count_le hroute
    have hd : gpwFuel u ≤ k := by simp only [gpwPRun, Tree.size] at hs; omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3) hd
    omega
  | @r1 u tail q ha hq =>
    intro t k hb hk ht query w hlarge hroute
    have he := gbpEval_eval (gbpRelevantEval_erase (.r1 ha hq) hb)
    obtain ⟨hquery, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst query
    subst w
    exact ⟨_, .refl _, .r1 ha hq, hb⟩
  | @r3 u kN φ q ha hq =>
    intro t k hb hk ht query w hlarge hroute
    have he := gbpEval_eval (gbpRelevantEval_erase (.r3 ha hq) hb)
    obtain ⟨hquery, hw⟩ := gbpLiteral_search_long_route_root he hroute
      (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hlarge)
    subst query
    subst w
    exact ⟨_, .refl _, .r3 ha hq, hb⟩
  | @step u a b tail p q r ha h1 h2 h3 ih1 ih2 ih3 =>
    intro t k hb hk ht query w hlarge hroute
    have hp := gbpRebuild_at_native hb (.left (.left (.right (.refl _)))) (gbpRelevantEval_native h1)
    have hq := gbpRebuild_at_native hb (.left (.right (.refl _))) (gbpRelevantEval_native h2)
    have hr := gbpRebuild_at_native hb (.right (.refl _)) (gbpRelevantEval_native h3)
    have e1 := gbpEval_eval (gbpRelevantEval_erase h1 hp)
    have e2 := gbpEval_eval (gbpRelevantEval_erase h2 hq)
    have e3 := gbpEval_eval (gbpRelevantEval_erase h3 hr)
    cases hroute with
    | refl => exact ⟨_, .refl _, .step ha h1 h2 h3, hb⟩
    | left he1 he2 he3 hroute =>
      have eq1 := Tree.Eval.det he1 e1
      have eq2 := Tree.Eval.det he2 e2
      subst eq1
      subst eq2
      obtain ⟨m, hnode, hm, hreb⟩ := ih1 hp hk ht query w hlarge hroute
      exact ⟨m, .first hnode, hm, hreb⟩
    | middle he1 he2 he3 hroute =>
      have eq1 := Tree.Eval.det he1 e1
      have eq2 := Tree.Eval.det he2 e2
      subst eq1
      subst eq2
      obtain ⟨m, hnode, hm, hreb⟩ := ih2 hq hk ht query w hlarge hroute
      exact ⟨m, .second hnode, hm, hreb⟩
    | right he1 he2 he3 hroute =>
      have eq1 := Tree.Eval.det he1 e1
      have eq2 := Tree.Eval.det he2 e2
      subst eq1
      subst eq2
      obtain ⟨m, hnode, hm, hreb⟩ := ih3 hr hk ht query w hlarge hroute
      exact ⟨m, .third hnode, hm, hreb⟩

theorem gbpRelevant_exact_search_in {t m N : Tree} {k : Nat} (hk : 9 ≤ k)
    (ht : t.size ≤ k) {φ v : Tree}
    (h : gbpRelevantEval m gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v)
    (hb : gbpRebuild t m (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN k) φ)) v))
    (hnode : gbpDemandNode m N) : gbpRelevantReflection N (gpwN k) φ v := by
  have heval := gbpEval_eval (gbpRelevantEval_erase h hb)
  have hbig := gbpLiteral_search_rank_large hk heval
  obtain ⟨kN, ψ, w, href, hroute, hcost⟩ := gbpRelevant_big_trace_in h hb hnode ht (by omega)
  obtain ⟨hquery, hw⟩ := gbpLiteral_search_long_route_root heval hroute
    (Nat.lt_of_lt_of_le (gbpNine_search_large hk) hcost)
  have hkn := congrArg (fun q => gfbFst (gfbSnd q)) hquery
  have hψ := congrArg (fun q => gfbSnd (gfbSnd q)) hquery
  change kN = gpwN k at hkn
  change ψ = φ at hψ
  subst kN
  subst ψ
  subst w
  exact href

/-- Terminal positive nodes form a literal MP frontier. An R2 step cuts
all three evaluation arguments; its native axiom leaf is also paid. -/
inductive gbpDemandCut : Tree → List Tree → Prop where
  | stop (p : Tree) :
      (∀ u a b tail q r s, p ≠ gbpDemandR2Node u a b tail q r s) → gbpDemandCut p [p]
  | step {u a b tail p q r : Tree} {ps qs rs : List Tree} :
      gbpDemandCut p ps → gbpDemandCut q qs → gbpDemandCut r rs →
      gbpDemandCut (gbpDemandR2Node u a b tail p q r)
        ((([gpwPAx u (.fork (.fork a b) tail)] ++ ps) ++ qs) ++ rs)

theorem gbpDemandCut_exists {n f x v : Tree} (h : gbpRelevantEval n f x v) :
    ∃ leaves, gbpDemandCut n leaves := by
  induction h with
  | run hv => exact ⟨_, .stop _ (by intro u a b tail p q r he; cases he)⟩
  | r1 ha hq => exact ⟨_, .stop _ (by intro u a b tail p q r he; cases he)⟩
  | r3 ha hq => exact ⟨_, .stop _ (by intro u a b tail p q r he; cases he)⟩
  | step ha h1 h2 h3 ih1 ih2 ih3 =>
    obtain ⟨ps, hp⟩ := ih1
    obtain ⟨qs, hq⟩ := ih2
    obtain ⟨rs, hr⟩ := ih3
    exact ⟨_, .step hp hq hr⟩

theorem gbpDemandCut_frontier {n : Tree} {leaves : List Tree} (h : gbpDemandCut n leaves) :
    gbpFrontier n leaves := by
  induction h with
  | stop p hterm => exact .stop p
  | step h1 h2 h3 ih1 ih2 ih3 => exact .mp (.mp (.mp (.stop _) ih1) ih2) ih3

theorem gbpDemandCut_R1_mem {u tail q N : Tree}
    (hnode : gbpDemandNode (gpwPMP (gpwPAx u (.stem (.stem tail))) q) N) :
    ∀ {leaves}, gbpDemandCut N leaves →
      gpwPMP (gpwPAx u (.stem (.stem tail))) q ∈ leaves := by
  induction hnode with
  | refl => intro leaves hc; cases hc with | stop p ht => exact List.mem_cons_self ..
  | @first u a b tail p q r hnode ih =>
    intro leaves hc
    cases hc with
    | stop p ht => exact False.elim (ht _ _ _ _ _ _ _ rfl)
    | step hp hq hr => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (ih hp)))
  | @second u a b tail p q r hnode ih =>
    intro leaves hc
    cases hc with
    | stop p ht => exact False.elim (ht _ _ _ _ _ _ _ rfl)
    | step hp hq hr => exact List.mem_append_left _ (List.mem_append_right _ (ih hq))
  | @third u a b tail p q r hnode ih =>
    intro leaves hc
    cases hc with
    | stop p ht => exact False.elim (ht _ _ _ _ _ _ _ rfl)
    | step hp hq hr => exact List.mem_append_right _ (ih hr)

theorem gbpLeafMass_mem {p : Tree} {leaves : List Tree} (h : p ∈ leaves) :
    p.size + 5 ≤ gbpLeafMass leaves := by
  revert h
  induction leaves with
  | nil => intro h; simp at h
  | cons q rest ih =>
    intro h
    rw [gbpLeafMass_cons]
    rcases List.mem_cons.1 h with rfl | hp
    · omega
    · have hh := ih hp; omega

theorem gbpLeafMass_two {p q : Tree} {leaves : List Tree}
    (hp : p ∈ leaves) (hq : q ∈ leaves) (hne : p ≠ q) :
    (p.size + 5) + (q.size + 5) ≤ gbpLeafMass leaves := by
  revert hp hq hne
  induction leaves with
  | nil => intro hp hq hne; simp at hp
  | cons r rest ih =>
    intro hp hq hne
    rw [gbpLeafMass_cons]
    rcases List.mem_cons.1 hp with hp | hp
    · subst p
      rcases List.mem_cons.1 hq with hq | hq
      · exact False.elim (hne hq.symm)
      · have hh := gbpLeafMass_mem hq; omega
    · rcases List.mem_cons.1 hq with hq | hq
      · subst q
        have hh := gbpLeafMass_mem hp
        omega
      · have hh := ih hp hq hne; omega

/-- A complete MP-only cut of the ORIGINAL source. Quoted and template
bodies are opaque; equal trees at distinct positions remain occurrences. -/
inductive gbpDemandSourceCut : Tree → List Tree → Prop where
  | stop (p : Tree) : (∀ q r, p ≠ gpwPMP q r) → gbpDemandSourceCut p [p]
  | mp {p q : Tree} {ps qs : List Tree} : gbpDemandSourceCut p ps →
      gbpDemandSourceCut q qs → gbpDemandSourceCut (gpwPMP p q) (ps ++ qs)

theorem gbpDemandSourceCut_exists {ctx t s : Tree} {c : Nat}
    (hc : GpwChkR gpbAx ctx t s c) : ∃ leaves, gbpDemandSourceCut t leaves := by
  induction hc with
  | k ctx A B => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | s ctx A B C => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | mp hp hq ihp ihq =>
    obtain ⟨ps, hp⟩ := ihp
    obtain ⟨qs, hq⟩ := ihq
    exact ⟨_, .mp hp hq⟩
  | run hv => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | nec hp hb ih => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | bc h1 h2 => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | tmpl hT hb ih => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | hyp hh => exact ⟨_, .stop _ (by intro p q he; cases he)⟩
  | ax hv => exact ⟨_, .stop _ (by intro p q he; cases he)⟩

theorem gbpDemandSourceCut_frontier {t : Tree} {leaves : List Tree}
    (h : gbpDemandSourceCut t leaves) : gbpFrontier t leaves := by
  induction h with
  | stop p hterm => exact .stop p
  | mp hp hq ihp ihq => exact .mp ihp ihq

theorem gbpDemandSourceCut_ax_mem {u Y t : Tree} (hpath : gbpAt (gpwPAx u Y) t) :
    ∀ {leaves}, gbpDemandSourceCut t leaves → gpwPAx u Y ∈ leaves := by
  induction hpath with
  | refl => intro leaves hc; cases hc with | stop p ht => exact List.mem_cons_self ..
  | @left p q hpath ih =>
    intro leaves hc
    cases hc with
    | stop p ht => exact False.elim (ht _ _ rfl)
    | mp hp hq => exact List.mem_append_left _ (ih hp)
  | @right p q hpath ih =>
    intro leaves hc
    cases hc with
    | stop p ht => exact False.elim (ht _ _ rfl)
    | mp hp hq => exact List.mem_append_right _ (ih hq)

/-- Distinct required stored axiom leaves are charged once each even
before normalization. This bound needs no duplication estimate. -/
theorem gbpChecked_two_axiom_mass {t s u1 Y1 u2 Y2 : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (s, c))
    (h1 : gbpAt (gpwPAx u1 Y1) t) (h2 : gbpAt (gpwPAx u2 Y2) t)
    (hne : gpwPAx u1 Y1 ≠ gpwPAx u2 Y2) :
    (gpwPAx u1 Y1).size + (gpwPAx u2 Y2).size + 5 ≤ c := by
  obtain ⟨leaves, hcut⟩ := gbpDemandSourceCut_exists (gpwChk_iff.1 hc)
  have hm := gbpLeafMass_two (gbpDemandSourceCut_ax_mem h1 hcut)
    (gbpDemandSourceCut_ax_mem h2 hcut) hne
  rw [gbpFrontier_mass (gbpDemandSourceCut_frontier hcut)] at hm
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  omega

/-- Distinct demanded R1 nodes are disjoint physical resource entries.
Equal original support reused in both is still charged twice. -/
theorem gbpDemand_two_R1_mass {N f x v u1 tail1 q1 u2 tail2 q2 : Tree}
    (h : gbpRelevantEval N f x v)
    (h1 : gbpDemandNode (gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1) N)
    (h2 : gbpDemandNode (gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2) N)
    (hne : gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1 ≠
      gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2) :
    ((gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1).size + 5) +
      ((gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2).size + 5) ≤ N.size + 5 := by
  obtain ⟨leaves, hc⟩ := gbpDemandCut_exists h
  have hm := gbpLeafMass_two (gbpDemandCut_R1_mem h1 hc) (gbpDemandCut_R1_mem h2 hc) hne
  rw [gbpFrontier_mass (gbpDemandCut_frontier hc)] at hm
  exact hm

/-- Joint physical resource theorem for ANY relevant positive proof
reconstructed from the original source. This is independent of whether
full or selective demand computation produced that proof. -/
theorem gbpRelevant_first_pair_mass {k : Nat} (hk : 9 ≤ k)
    {t N : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c))
    (hb : c ≤ k)
    (hreb : gbpRebuild t N (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt))
    (hrel : gbpRelevantEval N (gbsBareP k k) (gbsBareP k k) Tree.tt) :
    ∃ u1 tail1 q1 u2 tail2 q2,
      let A := gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt
      let B := gpwEv (gbsBareP k k) gfbDB Tree.ff
      gfbFst tail1 = gpwN k ∧ gfbSnd tail1 = A ∧
      gfbFst tail2 = gpwN k ∧ gfbSnd tail2 = B ∧
      gbpDemandNode (gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1) N ∧
      gbpDemandNode (gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2) N ∧
      gpwChk gpbAx .leaf q1 = some (gpwBx k A, q1.size) ∧
      gpwChk gpbAx .leaf q2 = some (gpwBx k B, q2.size) ∧
      gbpRebuild t q1 (gpwBx k A) ∧ gbpRebuild t q2 (gpwBx k B) ∧
      gbpAt (gpwPAx u1 (.stem (.stem tail1))) t ∧
      gbpAt (gpwPAx u2 (.stem (.stem tail2))) t ∧
      (gpwPAx u1 (.stem (.stem tail1))).size +
        (gpwPAx u2 (.stem (.stem tail2))).size + 5 ≤ c ∧
      q1.size + q2.size + (gpwPAx u1 (.stem (.stem tail1))).size +
        (gpwPAx u2 (.stem (.stem tail2))).size + 15 ≤ N.size := by
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  have ht : t.size ≤ k := by omega
  have hev := gbpEval_eval (gbpRelevantEval_erase hrel hreb)
  obtain ⟨route1, route2⟩ := gbpBare_coop_search_routes hev
  simp only [gfbQuery] at route1 route2
  obtain ⟨hp1, hp2⟩ := (gbsBareP_coop_iff k k (gbsBareP k k)).1 hev
  have search1 := (gpbSearch1_tt k _).2 hp1
  have search2 := (gpbSearch1_tt k _).2 hp2
  have hlarge1 := gbpLiteral_search_rank_large hk search1
  have hlarge2 := gbpLiteral_search_rank_large hk search2
  have hpow := Nat.pow_le_pow_right (by omega : 0 < 3) (show k ≤ 2 * k + 1 by omega)
  obtain ⟨m1, hn1, hm1, hr1⟩ := gbpRelevant_pullback_search hrel hreb hk ht _ _ (by omega) route1
  obtain ⟨m2, hn2, hm2, hr2⟩ := gbpRelevant_pullback_search hrel hreb hk ht _ _ (by omega) route2
  have href1 := gbpRelevant_exact_search_in hk ht hm1 hr1 hn1
  have href2 := gbpRelevant_exact_search_in hk ht hm2 hr2 hn2
  rcases href1 with ⟨_, u1, tail1, q1, hk1, hA, hnode1, ha1, hq1⟩ | ⟨hw, _⟩
  · rcases href2 with ⟨_, u2, tail2, q2, hk2, hB, hnode2, ha2, hq2⟩ | ⟨hw, _⟩
    · have hneAx : gpwPAx u1 (.stem (.stem tail1)) ≠ gpwPAx u2 (.stem (.stem tail2)) := by
        intro hhead
        have hY := congrArg (fun p => gfbSnd (gfbSnd p)) hhead
        change Tree.stem (Tree.stem tail1) = Tree.stem (Tree.stem tail2) at hY
        have htail := Tree.stem.inj (Tree.stem.inj hY)
        have hsent := hA.symm.trans ((congrArg gfbSnd htail).trans hB)
        have hout := congrArg (fun s => gfbSnd (gfbSnd (gfbSnd s))) hsent
        change Tree.tt = Tree.ff at hout
        exact gpbTT_ne_FF hout
      have hne : gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1 ≠
          gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2 := by
        intro hsame
        exact hneAx (congrArg (fun p => gfbFst (gfbSnd p)) hsame)
      have hsum := gbpDemand_two_R1_mass hrel hnode1 hnode2 hne
      have hq1At := gbpAt_trans (.right (.refl q1)) (gbpDemandNode_at hnode1)
      have hq2At := gbpAt_trans (.right (.refl q2)) (gbpDemandNode_at hnode2)
      have hq1Reb := gbpRebuild_at_native hreb hq1At hq1
      have hq2Reb := gbpRebuild_at_native hreb hq2At hq2
      have ha1At := gbpRebuild_opaque_at hreb
        (gbpAt_trans (.left (.refl _)) (gbpDemandNode_at hnode1)) (.ax _ _)
      have ha2At := gbpRebuild_opaque_at hreb
        (gbpAt_trans (.left (.refl _)) (gbpDemandNode_at hnode2)) (.ax _ _)
      have hstored := gbpChecked_two_axiom_mass hc ha1At ha2At hneAx
      simp only [gbpPMP_size] at hsum
      exact ⟨u1, tail1, q1, u2, tail2, q2,
        hk1, hA, hk2, hB, hnode1, hnode2, gpwChk_of_R hq1, gpwChk_of_R hq2,
        hq1Reb, hq2Reb, ha1At, ha2At, hstored, by omega⟩
    · exact False.elim (gpbTT_ne_FF hw)
  · exact False.elim (gpbTT_ne_FF hw)

/-- The two original R1 antecedents are paid JOINTLY. This retains exact
query identities, both native premise grades, a shared original-source
rebuild and one multiplicity account for the whole certificate. -/
theorem gbpAffordable_first_joint_demand {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c))
    (hb : c ≤ k) :
    ∃ N copied discarded u1 tail1 q1 u2 tail2 q2,
      let A := gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt
      let B := gpwEv (gbsBareP k k) gfbDB Tree.ff
      gbpDemandSteps t N copied discarded ∧ gbpDemandNF N ∧
      gbpRelevantEval N (gbsBareP k k) (gbsBareP k k) Tree.tt ∧
      gfbFst tail1 = gpwN k ∧ gfbSnd tail1 = A ∧
      gfbFst tail2 = gpwN k ∧ gfbSnd tail2 = B ∧
      gbpDemandNode (gpwPMP (gpwPAx u1 (.stem (.stem tail1))) q1) N ∧
      gbpDemandNode (gpwPMP (gpwPAx u2 (.stem (.stem tail2))) q2) N ∧
      gpwChk gpbAx .leaf q1 = some (gpwBx k A, q1.size) ∧
      gpwChk gpbAx .leaf q2 = some (gpwBx k B, q2.size) ∧
      gbpRebuild t q1 (gpwBx k A) ∧ gbpRebuild t q2 (gpwBx k B) ∧
      gbpAt (gpwPAx u1 (.stem (.stem tail1))) t ∧
      gbpAt (gpwPAx u2 (.stem (.stem tail2))) t ∧
      (gpwPAx u1 (.stem (.stem tail1))).size +
        (gpwPAx u2 (.stem (.stem tail2))).size + 5 ≤ c ∧
      q1.size + q2.size + (gpwPAx u1 (.stem (.stem tail1))).size +
        (gpwPAx u2 (.stem (.stem tail2))).size + 15 + discarded ≤ c + copied := by
  obtain ⟨N, copied, discarded, hsteps, hnf, hreb, hrel, hmass⟩ := gbpChecked_relevant_normalize hc
  obtain ⟨u1, tail1, q1, u2, tail2, q2, hk1, hA, hk2, hB, hn1, hn2,
    hq1, hq2, hr1, hr2, ha1, ha2, hstored, hpaid⟩ :=
    gbpRelevant_first_pair_mass hk hc hb hreb hrel
  exact ⟨N, copied, discarded, u1, tail1, q1, u2, tail2, q2, hsteps, hnf, hrel,
    hk1, hA, hk2, hB, hn1, hn2, hq1, hq2, hr1, hr2, ha1, ha2, hstored, by omega⟩

end Gat
end TreeCalculus
