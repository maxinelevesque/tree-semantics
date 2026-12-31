/-
# Actual supplied reflection with a paid relevance bound

The finite-rank argument is applied to the normalized demand derivation,
while ranks and primitive-run sizes are still charged to the ORIGINAL
certificate. A reflection witness is a node of that particular demand
derivation and lies on the actual S-execution route. Its antecedent is a
literal native MP argument, so its grade is bounded by source cost plus
the normalization's explicit copying account, less discarded mass.

Not proved here. The copying account has no uniform source-size bound.
The bound therefore does not yet give an affordable negated-box premise,
a joint dependency contradiction or original diagonal defection. NEW c2
source only, unbuilt and unreviewed; earlier checkpoints remain frozen.
-/
import TreeCalculus.GatBarePushRelevant
import TreeCalculus.GatBarePushSuppliedTrace

namespace TreeCalculus
namespace Gat

/-- Only the three demanded evaluation arguments of a literal R2 node
are traversed. There is no edge into a discarded K argument, an arbitrary
MP argument, a reflected box proof or quoted/template program data. -/
inductive gbpDemandNode : Tree → Tree → Prop where
  | refl (p : Tree) : gbpDemandNode p p
  | first {l u a b tail p q r : Tree} : gbpDemandNode l p →
      gbpDemandNode l (gbpDemandR2Node u a b tail p q r)
  | second {l u a b tail p q r : Tree} : gbpDemandNode l q →
      gbpDemandNode l (gbpDemandR2Node u a b tail p q r)
  | third {l u a b tail p q r : Tree} : gbpDemandNode l r →
      gbpDemandNode l (gbpDemandR2Node u a b tail p q r)

theorem gbpDemandNode_trans {p q r : Tree}
    (h1 : gbpDemandNode p q) (h2 : gbpDemandNode q r) : gbpDemandNode p r := by
  revert h1
  induction h2 with
  | refl => intro h1; exact h1
  | first h ih => intro h1; exact .first (ih h1)
  | second h ih => intro h1; exact .second (ih h1)
  | third h ih => intro h1; exact .third (ih h1)

theorem gbpDemandNode_at {p q : Tree} (h : gbpDemandNode p q) : gbpAt p q := by
  induction h with
  | refl => exact .refl _
  | first h ih => exact .left (.left (.right ih))
  | second h ih => exact .left (.right ih)
  | third h ih => exact .right ih

theorem gbpRebuild_at_some {l p : Tree} (h : gbpAt l p) :
    ∀ {t s : Tree}, gbpRebuild t p s → ∃ A, gbpRebuild t l A := by
  induction h with
  | refl => intro t s hc; exact ⟨s, hc⟩
  | left h ih =>
    intro t s hc
    obtain ⟨A, hp, hq⟩ := gbpRebuild_mp_inv hc
    exact ih hp
  | right h ih =>
    intro t s hc
    obtain ⟨A, hp, hq⟩ := gbpRebuild_mp_inv hc
    exact ih hq

theorem gbpRebuild_at_native {t p s l A : Tree} (h : gbpRebuild t p s)
    (hl : gbpAt l p) (hc : GpwChkR gpbAx .leaf l A l.size) : gbpRebuild t l A := by
  obtain ⟨B, hb⟩ := gbpRebuild_at_some hl h
  have he := (gbpRebuild_checked hb).symm.trans (gpwChk_of_R hc)
  simp only [Option.some.injEq, Prod.mk.injEq] at he
  exact he.1 ▸ hb

theorem gbpRelevantEval_erase {n f x v : Tree} (h : gbpRelevantEval n f x v) :
    ∀ {t : Tree}, gbpRebuild t n (gpwEv f x v) → gbpEval t f x v := by
  induction h with
  | @run u f x v hv =>
    intro t hb
    exact .run u f x v (gbpRebuild_opaque_at hb (.refl _) (.run _ _ _)) hv
  | @r1 u tail q ha hq =>
    intro t hb
    have hat := gbpRebuild_opaque_at hb (.left (.refl _)) (.ax _ _)
    have hp := gpwQ_true.1 (gpwSound gpbAx_true hq rfl)
    generalize hgrade : (gpwPAx u (.stem (.stem tail))).size = c at ha
    cases ha with
    | ax hv => exact .r1 _ _ ⟨tail, ⟨u, hat, hv⟩, rfl, rfl⟩ hp
  | @r3 u kN φ q ha hq =>
    intro t hb
    have hat := gbpRebuild_opaque_at hb (.left (.refl _)) (.ax _ _)
    have hp : ¬ gpwPrv gpbAx (gpwVal kN) φ := by
      intro hp
      exact gpwSound gpbAx_true hq rfl (gpwQ_true.2 hp)
    generalize hgrade : (gpwPAx u (.stem (.fork kN φ))).size = c at ha
    cases ha with
    | ax hv => exact .r3 kN φ ⟨u, hat, hv⟩ hp
  | @step u a b tail p q r ha h1 h2 h3 ih1 ih2 ih3 =>
    intro t hb
    have hat := gbpRebuild_opaque_at hb (.left (.left (.left (.refl _)))) (.ax _ _)
    have hp := gbpRebuild_at_native hb (.left (.left (.right (.refl _)))) (gbpRelevantEval_native h1)
    have hq := gbpRebuild_at_native hb (.left (.right (.refl _))) (gbpRelevantEval_native h2)
    have hr := gbpRebuild_at_native hb (.right (.refl _)) (gbpRelevantEval_native h3)
    generalize hgrade : (gpwPAx u (.fork (.fork a b) tail)).size = c at ha
    cases ha with
    | ax hv =>
      exact .step a b _ _ _ _ ⟨tail, ⟨u, hat, hv⟩, rfl, rfl, rfl, rfl⟩
        (ih1 hp) (ih2 hq) (ih3 hr)

/-- A physical demanded R1/R3 node and its exact supplying native proof. -/
def gbpRelevantReflection (n kN φ v : Tree) : Prop :=
  (v = Tree.tt ∧ ∃ u tail q,
    gfbFst tail = kN ∧ gfbSnd tail = φ ∧
    gbpDemandNode (gpwPMP (gpwPAx u (.stem (.stem tail))) q) n ∧
    GpwChkR gpbAx .leaf (gpwPAx u (.stem (.stem tail)))
      (gfbR1 gpwSearchT gpbAx kN φ) (gpwPAx u (.stem (.stem tail))).size ∧
    GpwChkR gpbAx .leaf q (gpwQ kN φ) q.size) ∨
  (v = Tree.ff ∧ ∃ u q,
    gbpDemandNode (gpwPMP (gpwPAx u (.stem (.fork kN φ))) q) n ∧
    GpwChkR gpbAx .leaf (gpwPAx u (.stem (.fork kN φ)))
      (gpbR3 gpwSearchT gpbAx kN φ) (gpwPAx u (.stem (.fork kN φ))).size ∧
    GpwChkR gpbAx .leaf q (gpwImp (gpwQ kN φ) .leaf) q.size)

def gbpRelevantExpensiveTrace (n F X V : Tree) (B : Nat) : Prop :=
  ∃ kN φ v, gbpRelevantReflection n kN φ v ∧
    gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) v ∧
    3 ^ B ≤ gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) v

/-- Reuse of normalized leaves is charged by finite original ranks.
The reflection offered to hcheap is an actual node of the given demand
derivation, not merely an enabled original axiom elsewhere in t. -/
theorem gbpRelevant_rank_bound {n f x v : Tree} (h : gbpRelevantEval n f x v) :
    ∀ {t N : Tree} {B : Nat}, gbpRebuild t n (gpwEv f x v) →
      gbpDemandNode n N → t.size ≤ B → ∀ F X V,
      gbpSRoute F X V f x v →
      (∀ kN φ w, gbpRelevantReflection N kN φ w →
        gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) w →
        gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ B) →
      gbpCount f x v < 3 ^ (B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1) := by
  induction h with
  | @run u f x v hv =>
    intro t N B hb hnode hsize F X V hroute hcheap
    have hu := gbpRebuild_opaque_at hb (.refl _) (.run _ _ _)
    obtain ⟨m, hm, hcost⟩ := r15BareStretch_ap_cost (gpwFuel u) f x v hv
    have hs := gbpAt_size hu
    have hf := r15BareStretch_fuel_lt_size u
    have he := gbpCount_eq hm
    have hd : gpwFuel u ≤ B := by simp only [gpwPRun, Tree.size] at hs; omega
    have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show gpwFuel u ≤ B + gbpBelow (gbpRanks t) (gbpCount f x v) + 1 by omega)
    have hc : gbpCount f x v < 3 ^ (gpwFuel u) := by rw [he]; exact hcost
    exact Nat.lt_of_lt_of_le hc hp
  | @r1 u tail q ha hq =>
    intro t N B hb hnode hsize F X V hroute hcheap
    have hc := hcheap _ _ Tree.tt (Or.inl ⟨rfl, u, tail, q, rfl, rfl, hnode, ha, hq⟩) hroute
    exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
  | @r3 u kN φ q ha hq =>
    intro t N B hb hnode hsize F X V hroute hcheap
    have hc := hcheap kN φ Tree.ff (Or.inr ⟨rfl, u, q, hnode, ha, hq⟩) hroute
    exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega) (by omega))
  | @step u a b tail p q r ha h1 h2 h3 ih1 ih2 ih3 =>
    intro t N B hb hnode hsize F X V hroute hcheap
    have hp := gbpRebuild_at_native hb (.left (.left (.right (.refl _)))) (gbpRelevantEval_native h1)
    have hq := gbpRebuild_at_native hb (.left (.right (.refl _))) (gbpRelevantEval_native h2)
    have hr := gbpRebuild_at_native hb (.right (.refl _)) (gbpRelevantEval_native h3)
    have e1 := gbpRelevantEval_erase h1 hp
    have e2 := gbpRelevantEval_erase h2 hq
    have e3 := gbpRelevantEval_erase h3 hr
    have ev1 := gbpEval_eval e1
    have ev2 := gbpEval_eval e2
    have ev3 := gbpEval_eval e3
    have rt1 := gbpSRoute_trans hroute (.left ev1 ev2 ev3 (.refl _ _ _))
    have rt2 := gbpSRoute_trans hroute (.middle ev1 ev2 ev3 (.refl _ _ _))
    have rt3 := gbpSRoute_trans hroute (.right ev1 ev2 ev3 (.refl _ _ _))
    have hc1 := gbpEval_count e1
    have hc2 := gbpEval_count e2
    have hc3 := gbpEval_count e3
    have he := gbpCount_eq (Tree.EvalC.s hc1 hc2 hc3)
    have hl1 : gbpCount a (gfbFst tail) (gfbFst (gfbSnd tail)) <
        gbpCount (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail))) := by rw [he]; omega
    have hl2 : gbpCount b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail))) <
        gbpCount (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail))) := by rw [he]; omega
    have hl3 : gbpCount (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
        (gfbSnd (gfbSnd (gfbSnd tail))) <
        gbpCount (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail))) := by rw [he]; omega
    have hs1 := gbpBelow_step (gbpEval_rank_mem e1) hl1
    have hs2 := gbpBelow_step (gbpEval_rank_mem e2) hl2
    have hs3 := gbpBelow_step (gbpEval_rank_mem e3) hl3
    have hb1 := ih1 hp (gbpDemandNode_trans (.first (.refl p)) hnode) hsize F X V rt1 hcheap
    have hb2 := ih2 hq (gbpDemandNode_trans (.second (.refl q)) hnode) hsize F X V rt2 hcheap
    have hb3 := ih3 hr (gbpDemandNode_trans (.third (.refl r)) hnode) hsize F X V rt3 hcheap
    have hpow1 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount a (gfbFst tail) (gfbFst (gfbSnd tail))) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) (gfbFst tail)
          (gfbSnd (gfbSnd (gfbSnd tail)))) by omega)
    have hpow2 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail)))) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) (gfbFst tail)
          (gfbSnd (gfbSnd (gfbSnd tail)))) by omega)
    have hpow3 := Nat.pow_le_pow_right (by omega : 0 < 3)
      (show B + gbpBelow (gbpRanks t) (gbpCount (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
          (gfbSnd (gfbSnd (gfbSnd tail)))) + 1 ≤
        B + gbpBelow (gbpRanks t) (gbpCount (.fork (.stem a) b) (gfbFst tail)
          (gfbSnd (gfbSnd (gfbSnd tail)))) by omega)
    have hc1' := Nat.lt_of_lt_of_le hb1 hpow1
    have hc2' := Nat.lt_of_lt_of_le hb2 hpow2
    have hc3' := Nat.lt_of_lt_of_le hb3 hpow3
    rw [Nat.pow_succ]
    omega

theorem gbpRelevant_big_trace {t n F X V : Tree} {k : Nat}
    (h : gbpRelevantEval n F X V) (hb : gbpRebuild t n (gpwEv F X V))
    (ht : t.size ≤ k) (hl : 3 ^ (2 * k + 1) ≤ gbpCount F X V) :
    gbpRelevantExpensiveTrace n F X V k := by
  classical
  apply Classical.byContradiction
  intro hn
  have hcheap : ∀ kN φ w, gbpRelevantReflection n kN φ w →
      gbpSRoute F X V gpwSearchT (.fork gpbAx (.fork kN φ)) w →
      gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w < 3 ^ k := by
    intro kN φ w hr hroute
    apply Nat.lt_of_not_le
    intro hlarge
    exact hn ⟨kN, φ, w, hr, hroute, hlarge⟩
  have hb' := gbpRelevant_rank_bound h hb (.refl n) ht F X V (.refl _ _ _) hcheap
  have hs := gbpBelow_le (gbpRanks t) (gbpCount F X V)
  rw [gbpRanks_length] at hs
  have hp := Nat.pow_le_pow_right (by omega : 0 < 3)
    (show k + gbpBelow (gbpRanks t) (gbpCount F X V) + 1 ≤ 2 * k + 1 by omega)
  omega

/-- Concrete original-bot extraction. The exact R3 is genuinely used on
the actual first-search route. Its literal negative antecedent is native
and is paid by c+copied, with discarded mass and the R3 leaf charged.
The formula, original checker and budget k are unchanged. -/
theorem gbpAffordable_DB_relevant_negative {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ n copied discarded u q,
      gbpDemandSteps t n copied discarded ∧ gbpDemandNF n ∧
      gbpRelevantEval n (gbsBareP k j) gfbDB Tree.ff ∧
      gbpDemandNode (gpwPMP (gpwPAx u
        (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt)))) q) n ∧
      gpwChk gpbAx .leaf q = some
        (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf, q.size) ∧
      gbpRebuild t q (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf) ∧
      q.size + (gpwPAx u
        (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt)))).size + 5 + discarded
          ≤ c + copied := by
  obtain ⟨n, a, b, htn, hn, hreb, hrel, hmass⟩ := gbpChecked_relevant_normalize hc
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  have hcount := gbpEval_count (gbpRelevantEval_erase hrel hreb)
  have hlarge := r15BareStretch_bare_double_exponential (by omega : 3 ≤ k) hcount
  have hpow := gbpRuntime_vs_exhaustion hk
  obtain ⟨kN, φ, w, href, hroute, hcost⟩ :=
    gbpRelevant_big_trace (k := k) hrel hreb (by omega) (by omega)
  have hlong : 3000 < gbpCount gpwSearchT (.fork gpbAx (.fork kN φ)) w :=
    Nat.lt_of_lt_of_le (gbpNine_search_large hk) hcost
  have hfocus := gbpBare_DB_route_focus hroute hlong
  obtain ⟨hquery, hw⟩ := gbpLiteral_search_long_route_root (gbpFirstDBSearch_eval k j) hfocus hlong
  have hkn := congrArg (fun x => gfbFst (gfbSnd x)) hquery
  have hφ := congrArg (fun x => gfbSnd (gfbSnd x)) hquery
  change kN = gpwN k at hkn
  change φ = gpwEv gfbDB (gbsBareP k j) Tree.tt at hφ
  subst kN
  subst φ
  subst w
  rcases href with ⟨hw, _⟩ | ⟨_, u, q, hnode, ha, hq⟩
  · exact False.elim (gpbTT_ne_FF hw.symm)
  · have hnodeAt := gbpDemandNode_at hnode
    have hqAt := gbpAt_trans (.right (.refl q)) hnodeAt
    have hqReb := gbpRebuild_at_native hreb hqAt hq
    have hsize := gbpAt_size hnodeAt
    simp only [gbpPMP_size] at hsize
    exact ⟨n, a, b, u, q, htn, hn, hrel, hnode, gpwChk_of_R hq, hqReb, by omega⟩

end Gat
end TreeCalculus
