/-
# Selective positive demand and paid literal antecedents

Head computation exposes the original rule actually supplying a positive
evaluation claim. R1/R3 stop at the literal accepted argument, without
normalizing inside it. R2 recursively demands exactly its three positive
premises. Termination is proved by STRICT ACTUAL evaluation-count descent
on R2 children, after formula computability provides each head exposure.
There is no assumed derivation-size or normalization-size descent.

This gives an actual original Bk negated-box antecedent with a cost bound
paid only by this selected demand computation. Full normalization's
exponential counterroute is not silently transferred to this more selective
algorithm; a source-linear bound for selective extraction remains open.

Not proved here. Head S can still copy a large reconstructed premise, and
there is no bound on total copied mass. No cheap box elimination, joint
strict cycle, all-proof lower bound or diagonal result. NEW c2 source only,
unbuilt and unreviewed; the already green NoReentry source is frozen.
-/
import TreeCalculus.GatBarePushDemandHead
import TreeCalculus.GatBarePushDemandGrowth
import TreeCalculus.GatBarePushRelevantJoint

namespace TreeCalculus
namespace Gat

inductive gbpPositiveNormalize : Tree → Tree → Tree → Tree → Tree → Nat → Nat → Prop where
  | leaf {t n f x v : Tree} {a b : Nat} :
      gbpHeadSteps t n a b → gbpRelevantEval n f x v →
      (∀ u c d tail p q r, n ≠ gbpDemandR2Node u c d tail p q r) →
      gbpPositiveNormalize t n f x v a b
  | step {t u a b tail p q r pn qn rn : Tree} {d0 e0 d1 e1 d2 e2 d3 e3 : Nat} :
      gbpHeadSteps t (gbpDemandR2Node u a b tail p q r) d0 e0 →
      GpwChkR gpbAx .leaf (gpwPAx u (.fork (.fork a b) tail))
        (gpbR2Out a b tail) (gpwPAx u (.fork (.fork a b) tail)).size →
      gbpPositiveNormalize p pn a (gfbFst tail) (gfbFst (gfbSnd tail)) d1 e1 →
      gbpPositiveNormalize q qn b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail))) d2 e2 →
      gbpPositiveNormalize r rn (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
        (gfbSnd (gfbSnd (gfbSnd tail))) d3 e3 →
      gbpPositiveNormalize t (gbpDemandR2Node u a b tail pn qn rn)
        (.fork (.stem a) b) (gfbFst tail) (gfbSnd (gfbSnd (gfbSnd tail)))
        (d0 + d1 + d2 + d3) (e0 + e1 + e2 + e3)

theorem gbpPositiveNormalize_relevant {t n f x v : Tree} {a b : Nat}
    (h : gbpPositiveNormalize t n f x v a b) : gbpRelevantEval n f x v := by
  induction h with
  | leaf hhead hrel hterm => exact hrel
  | step hhead ha h1 h2 h3 ih1 ih2 ih3 => exact .step ha ih1 ih2 ih3

theorem gbpPositiveNormalize_steps {t n f x v : Tree} {a b : Nat}
    (h : gbpPositiveNormalize t n f x v a b) : gbpDemandSteps t n a b := by
  induction h with
  | leaf hhead hrel hterm => exact gbpHeadSteps_erase hhead
  | @step t u a b tail p q r pn qn rn d0 e0 d1 e1 d2 e2 d3 e3 hhead ha h1 h2 h3 ih1 ih2 ih3 =>
    exact .trans (.trans (.trans (gbpHeadSteps_erase hhead)
      (gbpDemandSteps_left (gbpDemandSteps_left
        (gbpDemandSteps_right (gpwPAx u (.fork (.fork a b) tail)) ih1) q) r))
      (gbpDemandSteps_left (gbpDemandSteps_right
        (gpwPMP (gpwPAx u (.fork (.fork a b) tail)) pn) ih2) r))
      (gbpDemandSteps_right
        (gpwPMP (gpwPMP (gpwPAx u (.fork (.fork a b) tail)) pn) qn) ih3)

theorem gbpPositiveNormalize_R1_stop {u tail q : Tree}
    (ha : GpwChkR gpbAx .leaf (gpwPAx u (.stem (.stem tail)))
      (gfbR1 gpwSearchT gpbAx (gfbFst tail) (gfbSnd tail))
      (gpwPAx u (.stem (.stem tail))).size)
    (hq : GpwChkR gpbAx .leaf q (gpwQ (gfbFst tail) (gfbSnd tail)) q.size) :
    gbpPositiveNormalize (gpwPMP (gpwPAx u (.stem (.stem tail))) q)
      (gpwPMP (gpwPAx u (.stem (.stem tail))) q)
      gpwSearchT (.fork gpbAx (.fork (gfbFst tail) (gfbSnd tail))) Tree.tt 0 0 :=
  .leaf (.refl _) (.r1 ha hq) (by intro u a b tail p q r he; cases he)

/-- The literal exponential full-normalization family is NOT an
amplification obstruction for selective demand: it stops at the original
accepted R1 argument with exactly zero copied/discarded mass. This is a
proved weaker invariant on that counterfamily, not a universal bound. -/
theorem gbpPositiveNormalize_avoids_R1_padding (C N : Nat) :
    ∃ t normalized q sourceArg u copied discarded,
      let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      let a := gpwPAx u (.stem (.stem (.fork (gpwN 5) φ)))
      t = gpwPMP a sourceArg ∧
      gpwChk gpbAx .leaf sourceArg = some (gpwBx 5 φ, sourceArg.size) ∧
      gbpPositiveNormalize t t gpwSearchT (.fork gpbAx (.fork (gpwN 5) φ)) Tree.tt 0 0 ∧
      gbpDemandSteps t normalized copied discarded ∧
      normalized = gpwPMP a q ∧
      gpwChk gpbAx .leaf q = some (gpwBx 5 φ, q.size) ∧
      C * (t.size + 5) + N < q.size := by
  obtain ⟨t, normalized, q, u, copied, discarded, sourceArg, ht, hsource, hc,
    hsteps, hnf, hn, hq, hrel, hprice⟩ := gbpDemand_R1_no_linear_witness_bound C N
  have hstop : gbpPositiveNormalize t t gpwSearchT
      (.fork gpbAx (.fork (gpwN 5) (gpwImp .leaf (gpwImp .leaf .leaf)))) Tree.tt 0 0 := by
    rw [ht]
    rw [hn] at hrel
    cases hrel with
    | r1 ha hq => exact gbpPositiveNormalize_R1_stop ha (gpwChk_iff.1 hsource)
  exact ⟨t, normalized, q, sourceArg, u, copied, discarded, ht, hsource, hstop,
    hsteps, hn, hq, hprice⟩

/-- Relevant normalization is well founded on actual execution, even if
head computation enlarges a native proof before its R2 arguments appear.
The reflected antecedents are never recursively normalized here. -/
theorem gbpPositiveNormalize_total {t f x v : Tree}
    (hc : GpwChkR gpbAx .leaf t (gpwEv f x v) t.size) :
    ∃ n copied discarded, gbpPositiveNormalize t n f x v copied discarded := by
  have go : ∀ m, ∀ t f x v : Tree, gbpCount f x v = m →
      GpwChkR gpbAx .leaf t (gpwEv f x v) t.size →
      ∃ n copied discarded, gbpPositiveNormalize t n f x v copied discarded := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro t f x v hcount hc
      obtain ⟨head, d0, e0, hhead, hroot⟩ := gbpChecked_head_demand hc
      cases hroot with
      | run hv => exact ⟨_, d0, e0, .leaf hhead (.run hv) (by
          intro u a b tail p q r he; cases he)⟩
      | r1 ha hq => exact ⟨_, d0, e0, .leaf hhead (.r1 ha hq) (by
          intro u a b tail p q r he; cases he)⟩
      | r3 ha hq => exact ⟨_, d0, e0, .leaf hhead (.r3 ha hq) (by
          intro u a b tail p q r he; cases he)⟩
      | @step u a b tail p q r ha hp hq hr =>
        have ep := gbpChecked_provenance (gpwChk_of_R hp)
        have eq := gbpChecked_provenance (gpwChk_of_R hq)
        have er := gbpChecked_provenance (gpwChk_of_R hr)
        have cp := gbpEval_count ep
        have cq := gbpEval_count eq
        have cr := gbpEval_count er
        have he := gbpCount_eq (Tree.EvalC.s cp cq cr)
        have hsmall :
            gbpCount a (gfbFst tail) (gfbFst (gfbSnd tail)) < m ∧
            gbpCount b (gfbFst tail) (gfbFst (gfbSnd (gfbSnd tail))) < m ∧
            gbpCount (gfbFst (gfbSnd tail)) (gfbFst (gfbSnd (gfbSnd tail)))
              (gfbSnd (gfbSnd (gfbSnd tail))) < m := by
          rw [he] at hcount
          omega
        obtain ⟨pn, d1, e1, hn1⟩ := ih _ hsmall.1 p _ _ _ rfl hp
        obtain ⟨qn, d2, e2, hn2⟩ := ih _ hsmall.2.1 q _ _ _ rfl hq
        obtain ⟨rn, d3, e3, hn3⟩ := ih _ hsmall.2.2 r _ _ _ rfl hr
        exact ⟨_, d0 + d1 + d2 + d3, e0 + e1 + e2 + e3, .step hhead ha hn1 hn2 hn3⟩
  exact go (gbpCount f x v) t f x v rfl hc

/-- Full original-checker extraction with only positive demand evaluated.
The same exact physical mass identity applies; no normalization-size
comparison is assumed. Native antecedents remain intact at reflection. -/
theorem gbpChecked_positive_demand {t f x v : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv f x v, c)) :
    ∃ n copied discarded,
      gbpPositiveNormalize t n f x v copied discarded ∧
      gbpRelevantEval n f x v ∧ gbpRebuild t n (gpwEv f x v) ∧
      n.size + 5 + discarded = c + 5 + copied := by
  have ht := gbpClosed_R_size (gpwChk_iff.1 hc)
  obtain ⟨n, a, b, hnorm⟩ := gbpPositiveNormalize_total ht
  have hsteps := gbpPositiveNormalize_steps hnorm
  have hs : gbpRebuild t t (gpwEv f x v) := .source (.refl _) ht
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨n, a, b, hnorm, gbpPositiveNormalize_relevant hnorm,
    gbpDemandSteps_rebuild hsteps hs, by
      have hm := gbpDemandSteps_mass hsteps
      omega⟩

/-- The actual selected R3 argument, with all costs paid by selective
positive demand rather than normalization inside unrelated boxed data.
This still does not claim q.size<=k. -/
theorem gbpAffordable_DB_selective_negative {k j : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k j) gfbDB Tree.ff, c))
    (hb : c ≤ k) :
    ∃ n copied discarded u q,
      gbpPositiveNormalize t n (gbsBareP k j) gfbDB Tree.ff copied discarded ∧
      gbpDemandNode (gpwPMP (gpwPAx u
        (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt)))) q) n ∧
      gpwChk gpbAx .leaf q = some
        (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf, q.size) ∧
      gbpRebuild t q (gpwImp (gpwBx k (gpwEv gfbDB (gbsBareP k j) Tree.tt)) .leaf) ∧
      q.size + (gpwPAx u
        (.stem (.fork (gpwN k) (gpwEv gfbDB (gbsBareP k j) Tree.tt)))).size + 5 + discarded
          ≤ c + copied := by
  obtain ⟨n, a, b, hnorm, hrel, hreb, hmass⟩ := gbpChecked_positive_demand hc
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
    exact ⟨n, a, b, u, q, hnorm, hnode, gpwChk_of_R hq, hqReb, by omega⟩

/-- Both actual boxed Ak/Bk arguments paid by SELECTIVE positive demand.
The two original R1 leaves are independently paid in the stored source;
the reconstructed antecedent occurrences are jointly paid in the demand
tree. No shared source leaf is silently charged as one expanded use. -/
theorem gbpAffordable_first_joint_selective {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt, c))
    (hb : c ≤ k) :
    ∃ N copied discarded u1 tail1 q1 u2 tail2 q2,
      let A := gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt
      let B := gpwEv (gbsBareP k k) gfbDB Tree.ff
      gbpPositiveNormalize t N (gbsBareP k k) (gbsBareP k k) Tree.tt copied discarded ∧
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
  obtain ⟨N, copied, discarded, hnorm, hrel, hreb, hmass⟩ := gbpChecked_positive_demand hc
  obtain ⟨u1, tail1, q1, u2, tail2, q2, hk1, hA, hk2, hB, hn1, hn2,
    hq1, hq2, hr1, hr2, ha1, ha2, hstored, hpaid⟩ :=
    gbpRelevant_first_pair_mass hk hc hb hreb hrel
  exact ⟨N, copied, discarded, u1, tail1, q1, u2, tail2, q2, hnorm, hrel,
    hk1, hA, hk2, hB, hn1, hn2, hq1, hq2, hr1, hr2, ha1, ha2, hstored, by omega⟩

end Gat
end TreeCalculus
