/-
# A nontrivial sealed producer is necessary for affordable self-cooperation

The first literal search asks for the very self-cooperation sentence being
proved. Supplied reflection gives a box producer for that same sentence.
Identity seals are pass-throughs. A necessitation producer contains a
strictly smaller stored native proof of the same sentence, so well-founded
source-size descent eventually reaches a nontrivial sealed producer.

The reported path is an actual checker-code path through MP and quotation,
with explicit paid overhead. It does not search arbitrary program data.
The local ambient certificate of the boxed producer is retained: the
frozen MP-only source relation is not extended silently through quotation.

Not proved here. Nontrivial seals remain allowed in the full original
checker. This is a rule-fragment obstruction and a structural necessity,
not original joint-query exclusion or a diagonal result. Nominal template
grade is not stored code size. All this continuation is unbuilt and
depends on the still-unvalidated Joint/NoReentry closure.
-/
import TreeCalculus.GatBarePushSuppliedTrace
import TreeCalculus.GatBarePushBoxed
import TreeCalculus.GatBarePushPaid

namespace TreeCalculus
namespace Gat

abbrev gbpFirstSentence (k : Nat) : Tree :=
  gpwEv (gbsBareP k k) (gbsBareP k k) Tree.tt

/-- A local producer in a native subproof, reached by actual context-
preserving checker edges of the original source. The local source w is
needed because frozen gbpAt deliberately does not enter quotation. -/
def gbpSealWitness (k : Nat) (t : Tree) : Prop :=
  ∃ w d hs jN T a, gbpCtxAt d w t ∧
    gpwChk gpbAx .leaf w = some (gbpFirstSentence k, w.size) ∧
    gbpAt (gpwPSeal hs jN T) w ∧ GpwChkR gpbAx hs T (gbpFirstSentence k) a ∧
    a ≤ gpwVal jN ∧ gpwVal jN ≤ k ∧ gbpOriginCtx w hs ∧
    ∀ i, T ≠ gpwPHyp i

/-- The finite source-size descent is paid by actual necessitation nodes.
No normalized proof size or assumed premise-extraction inequality occurs. -/
theorem gbpAffordable_first_nontrivial_seal {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c)) (hb : c ≤ k) :
    gbpSealWitness k t := by
  have go : ∀ n, ∀ t : Tree, t.size = n →
      gpwChk gpbAx .leaf t = some (gbpFirstSentence k, t.size) →
      t.size ≤ k → gbpSealWitness k t := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hn ht hsize
      obtain ⟨pQ, _, _, hbox⟩ := (gbpAffordable_first_supplied_boxes hk ht hsize).1
      rcases gbpBoxOrigin_producer hbox with
        ⟨jN, p, a, hpath, hp, hbudget, hj⟩ |
        ⟨hs, jN, T, a, hpath, hT, hbudget, hj, hctx, hnon⟩
      · obtain ⟨hpC, hpaid, hsmall⟩ := gbpBoxOrigin_nec_paid hpath hp
        have hpk : p.size ≤ k := by omega
        obtain ⟨w, d, hs, aN, T, b, hwt, hw, hseal, hT, hB, hK, hctx, hnon⟩ :=
          ih p.size (by omega) p rfl hpC hpk
        obtain ⟨e, houter⟩ := gbpAt_ctx hpath
        have hbody : gbpCtxAt 8 p (gpwPNec jN p) := .nec jN (.refl p)
        have hfull := gbpCtxAt_trans (gbpCtxAt_trans hwt hbody) houter
        exact ⟨w, d + 8 + e, hs, aN, T, b, hfull, hw, hseal, hT, hB, hK, hctx, hnon⟩
      · exact ⟨t, 0, hs, jN, T, a, .refl t, ht, hpath, hT, hbudget,
          by simpa only [gpwVal_N] using hj, hctx, hnon⟩
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  apply go t.size t rfl
  · simpa only [he] using hc
  · omega

/-- The necessary seal is a literal accepted invocation of the original
checker on an actual MP/necessitation path, and its stored grade is paid
by the input certificate. Its output still boxes exactly Ak. -/
theorem gbpAffordable_first_seal_checked {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c)) (hb : c ≤ k) :
    ∃ d hs jN T a, let node := gpwPSeal hs jN T
      gbpCtxAt d node t ∧ gpwChk gpbAx .leaf node =
        some (gpwChain hs (gpwQ jN (gbpFirstSentence k)), node.size) ∧
      node.size + d ≤ c ∧ GpwChkR gpbAx hs T (gbpFirstSentence k) a ∧
      a ≤ gpwVal jN ∧ gpwVal jN ≤ k ∧ ∀ i, T ≠ gpwPHyp i := by
  obtain ⟨w, d, hs, jN, T, a, hwt, hw, hseal, hT, hB, hK, hctx, hnon⟩ :=
    gbpAffordable_first_nontrivial_seal hk hc hb
  obtain ⟨e, hlocal⟩ := gbpAt_ctx hseal
  have hfull := gbpCtxAt_trans hlocal hwt
  have hpaid := gbpCtxAt_size hfull
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact ⟨e + d, hs, jN, T, a, hfull,
    gbpClosed_checked (GpwChkR.tmpl (ctx := .leaf) hT hB),
    by omega, hT, hB, hK, hnon⟩

/-- A checked context lookup in a nontrivial same-sentence seal.
The strict edge is a declared-grade edge; the input sentence may differ
from Ak, and no joint-query cycle is inferred from it. -/
def gbpCheckedHypSealWitness (k : Nat) (t : Tree) : Prop :=
  ∃ hs jN T a i e d, gbpAt (gpwPSeal hs jN T) t ∧
    GpwChkR gpbAx hs T (gbpFirstSentence k) a ∧ a ≤ gpwVal jN ∧ gpwVal jN ≤ k ∧
    gbpOriginCtx t hs ∧ (∀ j, T ≠ gpwPHyp j) ∧
    0 < d ∧ gbpCtxAt d (gpwPHyp i) T ∧ gpwNth hs (gpwFuel i) = some e ∧
    gbpBoxOrigin t (gpwEntK e) (gpwEntS e) ∧
    gpwVal (gpwEntK e) + d ≤ gpwVal jN

/-- A minimum native proof's seal contains a checked context lookup.
Otherwise the same template code checks closed and gives a smaller proof.
The input box pays a strictly smaller declared grade. Logical relevance
after K/S reductions is separate: K can discard a checked lookup.
Minimality is discharged below. -/
theorem gbpMinimal_first_checked_hyp {k : Nat} (hk : 9 ≤ k) {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c)) (hb : c ≤ k)
    (hmin : ∀ u b, gpwChk gpbAx .leaf u = some (gbpFirstSentence k, b) → c ≤ b) :
    gbpCheckedHypSealWitness k t := by
  classical
  obtain ⟨pQ, _, _, hbox⟩ := (gbpAffordable_first_supplied_boxes hk hc hb).1
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  rcases gbpBoxOrigin_producer hbox with
    ⟨jN, p, a, hpath, hp, hbudget, hj⟩ |
    ⟨hs, jN, T, a, hpath, hT, hbudget, hj, hctx, hnon⟩
  · obtain ⟨hpC, _, hsmall⟩ := gbpBoxOrigin_nec_paid hpath hp
    have hm := hmin p p.size hpC
    omega
  · have hused : ∃ i d, gbpCtxAt d (gpwPHyp i) T := by
      apply Classical.byContradiction
      intro hn
      have hclosed := gbpCtxNoHyp_erase hT (by
        intro i d hd
        exact hn ⟨i, d, hd⟩)
      have hm := hmin T T.size (gbpClosed_checked hclosed)
      have hs := gbpAt_size hpath
      simp only [gpwPSeal, Tree.size] at hs
      omega
    obtain ⟨i, d, hd⟩ := hused
    have hdpos : 0 < d := by
      apply Classical.byContradiction
      intro hn
      have hz : d = 0 := by omega
      exact hnon i (gbpCtxAt_zero hd hz).symm
    obtain ⟨A, b, hH, hgrade⟩ := gbpCtxAt_accepted hd hT
    have hentry : ∃ e, gpwNth hs (gpwFuel i) = some e := by
      have hcheck := gpwChk_of_R hH
      cases hh : gpwNth hs (gpwFuel i) with
      | none => simp [gpwPHyp, gpwChk, gpwHypC, hh] at hcheck
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e, he'⟩ := hentry
    have hpaid := gbpCtxAt_hyp_grade hT hd he'
    exact ⟨hs, jN, T, a, i, e, d, hpath, hT, hbudget,
      by simpa only [gpwVal_N] using hj, hctx, hnon, hdpos, hd, he',
      hctx (gpwFuel i) e he', by omega⟩

/-- No extra hypothesis about minimum proofs: every hypothesized affordable
Ak certificate has a minimum affordable replacement with the strict checked
template dependency above. This does not bound the replacement's filled
template proof by its stored source size. -/
theorem gbpAffordable_first_minimal_checked_hyp {k : Nat} (hk : 9 ≤ k)
    {t : Tree} {c : Nat}
    (hc : gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c)) (hb : c ≤ k) :
    ∃ w m, gpwChk gpbAx .leaf w = some (gbpFirstSentence k, m) ∧ m ≤ c ∧
      (∀ u b, gpwChk gpbAx .leaf u = some (gbpFirstSentence k, b) → m ≤ b) ∧
      gbpCheckedHypSealWitness k w := by
  classical
  let P := fun n => ∃ u, gpwChk gpbAx .leaf u = some (gbpFirstSentence k, n)
  have chooseMin : ∀ n, P n → ∃ m, P m ∧ m ≤ n ∧ ∀ b, P b → m ≤ b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hp
      by_cases hs : ∃ b, b < n ∧ P b
      · obtain ⟨b, hb, hpb⟩ := hs
        obtain ⟨m, hpm, hm, hmin⟩ := ih b hb hpb
        exact ⟨m, hpm, by omega, hmin⟩
      · exact ⟨n, hp, Nat.le_refl _, fun b hb => by
          apply Classical.byContradiction
          intro hlt
          exact hs ⟨b, by omega, hb⟩⟩
  obtain ⟨m, hmP, hm, hminimal⟩ := chooseMin c ⟨t, hc⟩
  obtain ⟨w, hw⟩ := hmP
  have hmin : ∀ u b, gpwChk gpbAx .leaf u = some (gbpFirstSentence k, b) → m ≤ b := by
    intro u b hu
    exact hminimal b ⟨u, hu⟩
  exact ⟨w, m, hw, hm, hmin,
    gbpMinimal_first_checked_hyp hk hw (by omega) hmin⟩

/-- Every original constructor is retained except seals with a body other
than a single hypothesis. This is proof-code syntax, not syntax of
programs or formulas stored inside a certificate. -/
inductive gbpTrivialSealProof : Tree → Prop where
  | k (A B : Tree) : gbpTrivialSealProof (gpwPK A B)
  | s (A B C : Tree) : gbpTrivialSealProof (gpwPS A B C)
  | mp {p q : Tree} : gbpTrivialSealProof p → gbpTrivialSealProof q →
      gbpTrivialSealProof (gpwPMP p q)
  | run (u f x : Tree) : gbpTrivialSealProof (gpwPRun u f x)
  | nec (kN : Tree) {p : Tree} : gbpTrivialSealProof p →
      gbpTrivialSealProof (gpwPNec kN p)
  | bc (kN n f x m g y : Tree) : gbpTrivialSealProof (gpwPBc kN n f x m g y)
  | hyp (i : Tree) : gbpTrivialSealProof (gpwPHyp i)
  | ax (u Y : Tree) : gbpTrivialSealProof (gpwPAx u Y)
  | seal (hs kN i : Tree) : gbpTrivialSealProof (gpwPSeal hs kN (gpwPHyp i))

theorem gbpTrivialSealProof_ctx {p t : Tree} {d : Nat}
    (ht : gbpTrivialSealProof t) (hpath : gbpCtxAt d p t) : gbpTrivialSealProof p := by
  induction hpath with
  | refl => exact ht
  | left _ ih => exact ih (by cases ht; assumption)
  | right _ ih => exact ih (by cases ht; assumption)
  | nec kN _ ih => exact ih (by cases ht; assumption)

theorem gbpTrivialSealProof_body {hs kN T : Tree}
    (h : gbpTrivialSealProof (gpwPSeal hs kN T)) : ∃ i, T = gpwPHyp i := by
  cases h
  exact ⟨_, rfl⟩

/-- Independent restricted-fragment consequence: the excluded rule is
explicit nontrivial sealing. All original reflection, K/S, arbitrary MP,
quotation, box congruence and arbitrary runs remain available. This does
not classify searches that may find proofs outside this fragment. -/
theorem gbpTrivialSeals_no_affordable_first {k : Nat} (hk : 9 ≤ k) {t : Tree}
    (ht : gbpTrivialSealProof t) :
    ¬ ∃ c, gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c) ∧ c ≤ k := by
  rintro ⟨c, hc, hb⟩
  obtain ⟨d, hs, jN, T, a, hpath, _, _, _, _, _, hnon⟩ :=
    gbpAffordable_first_seal_checked hk hc hb
  obtain ⟨i, hi⟩ := gbpTrivialSealProof_body (gbpTrivialSealProof_ctx ht hpath)
  exact hnon i hi

/-- Nonvacuous symbolic reflection inside the fragment, at every B >= 5.
The same literal eager search still runs; no replacement checker is used.
This is not a self-cooperation proof or an all-proof runtime bound. -/
theorem gbpTrivialSeals_search_witness (B : Nat) (hB : 5 ≤ B) :
    ∃ t, let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      gbpTrivialSealProof t ∧ gpwChk gpbAx .leaf t = some
        (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN B) φ)) Tree.tt, t.size) ∧
      t.size ≤ 2 * (gpwN B).size + 1041 := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let p := gpwPK .leaf .leaf
  obtain ⟨n, hn, hax⟩ := gpbRun1 gpwSearchT (.fork (gpwN B) φ)
  let Y : Tree := .stem (.stem (.fork (gpwN B) φ))
  let a := gpwPAx (Tree.num n) Y
  have hp : GpwChkR gpbAx .leaf p φ 5 := .k .leaf .leaf .leaf
  have hq := GpwChkR.nec (kN := gpwN B) hp (by simpa only [gpwVal_N] using hB)
  have hv : Tree.ap (gpwFuel (Tree.num n)) gpbAx Y =
      some (gfbR1 gpwSearchT gpbAx (gpwN B) φ) := by
    rw [gpwFuel_num]
    exact hax.ap
  have ha : GpwChkR gpbAx .leaf a (gfbR1 gpwSearchT gpbAx (gpwN B) φ) _ := .ax hv
  let t := gpwPMP a (gpwPNec (gpwN B) p)
  refine ⟨t, gbpTrivialSealProof.mp (.ax _ _) (.nec _ (.k _ _)),
    gbpClosed_checked (.mp ha hq), ?_⟩
  simp only [t, a, Y, p, φ, gpwPMP, gpwPAx, gpwPNec, gpwPK, gpwImp, Tree.size, gpwNum_size]
  omega

end Gat
end TreeCalculus
