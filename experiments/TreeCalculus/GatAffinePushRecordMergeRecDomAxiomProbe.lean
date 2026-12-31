/-
N2 diagnostic probe (follow-up to dep-diagnostic1 and the IsNum probe): exact-
statement twins of the two remaining candidate ingress declarations
`r15APQCRecDom_run` (RecognizerCost) and `r15APRMerge_run` (Record). Source-only
diagnostic preparation; not a mathematical layer; not imported by the root; no
original proof is changed and no twin is used by any program or pipeline theorem.
Imports ONLY the frozen, compiled `TreeCalculus.GatAffinePushRecordRecognizerCost`.
Nothing here asserts or predicts an axiom result.

Observed so far (dep-diagnostic1, IsNum probe): both originals print
[propext, Classical.choice, Quot.sound], while every PRINTED project dependency
they use prints without `Classical.choice`. The IsNum probe's exact-statement
structural-recursion twin printed without it, while the original did not.

Proof routes (explicit):
* `r15APMX_recDom_twin`: the EXACT statement of `r15APQCRecDom_run` (same program
  `r15APIVRecDomF`, input `fork (fork nT mT) R`, output
  `gtBool (r15APIVRecDomT nT mT R)`, hypotheses `Q`, `V`, bound
  `6000 * Tree.size R`), by equation-compiler structural recursion on `R` instead
  of tactic `induction R`. The `fork (fork kT c) rest` case is the original's case
  text verbatim, except that its induction hypothesis `ih` is replaced by the
  recursive call on `rest`. In the original every `fork` sub-case runs
  `r15apr_bound` with both induction hypotheses in context; here no induction
  hypothesis is in context except the one obtained in the recursive branch.
* `r15APMX_merge_twin` with helper `r15APMX_mergeInner`: the EXACT statement of
  `r15APRMerge_run` (same program `r15APRMergeF`, inputs `fork (list A) (list B)`,
  output `r15APROpt (r15APRMerge A B)`, hypothesis `H`, bound
  `10000 * (size (list A) + size (list B))`). The original nests tactic
  `induction B` inside tactic `induction A`; the twin splits it into the inner
  helper (structural recursion on `B`, taking the hypothesis for `A` as the
  parameter `ihA`) and the outer twin (structural recursion on `A`, feeding itself
  as `ihA`). The case texts are the original's verbatim, except that `ihB` is
  replaced by the inner helper's recursive call. `ihA` stays in context as in the
  original (as a parameter); `ihB` does not. The same helper lemmas, `by_cases`,
  `Nat.lt_trichotomy` and `r15apr_bound` are used.
Neither twin refers to its original theorem.

Printed: both originals and twins, the new helper, the unprinted existing helpers
on the Merge route (`r15APRMerge_lt/_gt/_same/_conflict`, `r15APRCmpT_lt/_eq/_gt`,
`r15APRCode_inj`, `r15APRSize_pos`, core `Nat.lt_trichotomy`) and the RecDom
mirror/program (`r15APIVRecDomT`, `r15APIVRecDomF`).
Reading the result: a twin differing from its original only in the recursion
route narrows the ingress for THAT statement to the original proof's elaboration;
it does not identify a tactic or lemma. A helper printing `Classical.choice`
would be a candidate on its own.
-/
import TreeCalculus.GatAffinePushRecordRecognizerCost

set_option autoImplicit false

namespace TreeCalculus
namespace Gat

/-! ## Exact-statement twin of `r15APQCRecDom_run` (structural recursion on `R`) -/

theorem r15APMX_recDom_twin (Q : List Tree.FO) (V : r15APIVHyp Q) (nT mT : Tree) :
    ∀ R : Tree, ∃ k N, Tree.gcRunC (garProg ++ Q) [.fork (.fork nT mT) R] r15APIVRecDomF
      (gtBool (r15APIVRecDomT nT mT R)) k N ∧ N ≤ 6000 * Tree.size R
  | .leaf => r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem .leaf)))) (by r15apr_bound)
  | .stem _ => r15APRLe (garCVF rfl (garCVF rfl (garCVS rfl .leaf))) (by r15apr_bound)
  | .fork .leaf _ =>
    r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVL rfl .leaf)))) (by r15apr_bound)
  | .fork (.stem _) _ =>
    r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVS rfl .leaf)))) (by r15apr_bound)
  | .fork (.fork kT c) rest => by
    have H := V.base.base.base.base
    obtain ⟨k1, N1, h1, hN1, _⟩ := r15APRCmp_run Q H kT mT
    cases hc : r15APRCmpT kT mT with
    | stem u =>
      rw [hc] at h1
      have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
        simp [r15APIVRecDomT, hc]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
    | fork u w =>
      rw [hc] at h1
      have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
        simp [r15APIVRecDomT, hc]
      rw [hv]
      exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
        (garCCF h1 H.cmp (.fork (.var rfl) (.var rfl)) .leaf))))) (by r15apr_bound)
    | leaf =>
      rw [hc] at h1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APRContentLt_run Q V.base nT c
      cases hl : r15APRContentLtT nT c with
      | false =>
        rw [hl] at h2
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) = false := by
          simp [r15APIVRecDomT, hc, hl]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCCL h2 V.base.contentLt (.fork (.var rfl) (.var rfl)) .leaf))))))
          (by r15apr_bound)
      | true =>
        rw [hl] at h2
        obtain ⟨k3, N3, h3, hN3⟩ := r15APMX_recDom_twin Q V nT mT rest
        have hv : r15APIVRecDomT nT mT (.fork (.fork kT c) rest) =
            r15APIVRecDomT nT mT rest := by
          simp [r15APIVRecDomT, hc, hl]
        rw [hv]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCCS h2 V.base.contentLt (.fork (.var rfl) (.var rfl))
              (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) V.recDom h3)))))))
          (by r15apr_bound)

/-! ## Exact-statement twin of `r15APRMerge_run` (structural recursion, split as
outer on `A` / inner helper on `B`; the case proofs are the original's) -/

/-- Inner helper: for fixed head `a :: A` and the hypothesis `ihA` for `A`, every `B`,
by structural recursion on `B`. -/
theorem r15APMX_mergeInner (Q : List Tree.FO) (H : r15APRHyp Q) (a : r15APRRec)
    (A : List r15APRRec)
    (ihA : ∀ B : List r15APRRec, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRList A) (r15APRList B)] r15APRMergeF (r15APROpt (r15APRMerge A B)) k N ∧
      N ≤ 10000 * (Tree.size (r15APRList A) + Tree.size (r15APRList B))) :
    ∀ B : List r15APRRec, ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRList (a :: A)) (r15APRList B)] r15APRMergeF (r15APROpt (r15APRMerge (a :: A) B)) k N ∧
      N ≤ 10000 * (Tree.size (r15APRList (a :: A)) + Tree.size (r15APRList B))
  | [] => by
    have e : r15APRMerge (a :: A) [] = some (a :: A) := rfl
    rw [e]
    have hp := r15APRSize_pos (r15APRList A)
    exact r15APRLe (garCVF rfl (garCVF rfl (garCVL rfl (.stem (.var rfl)))))
      (by r15apr_bound)
  | b :: B => by
    obtain ⟨k1, N1, h1, hN1a, hN1b⟩ := r15APRCmp_run Q H (Tree.num a.key) (Tree.num b.key)
    have hpa := r15APRSize_pos (r15APRContent a)
    have hpb := r15APRSize_pos (r15APRContent b)
    have hpA := r15APRSize_pos (r15APRList A)
    have hpB := r15APRSize_pos (r15APRList B)
    rcases Nat.lt_trichotomy a.key b.key with hlt | heq | hgt
    · -- left head first
      rw [r15APRCmpT_lt _ _ hlt] at h1
      obtain ⟨k2, N2, h2, hN2⟩ := ihA (b :: B)
      rw [r15APRMerge_lt a b A B hlt]
      cases hm : r15APRMerge A (b :: B) with
      | none =>
        rw [hm] at h2
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf)))))))
          (by r15apr_bound)
      | some R =>
        rw [hm] at h2
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCL h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
              (.stem (.fork (.var rfl) (.var rfl))))))))))
          (by r15apr_bound)
    · -- equal keys: one copy of an identical record, otherwise conflict
      have hc : r15APRCmpT (Tree.num a.key) (Tree.num b.key) = .stem .leaf := by
        rw [heq]; exact r15APRCmpT_eq b.key
      rw [hc] at h1
      obtain ⟨k3, N3, h3, hN3, _⟩ := r15APREq_run Q (r15APRContent a) (r15APRContent b)
      by_cases hab : a = b
      · have hd : decide (r15APRContent a = r15APRContent b) = true :=
          decide_eq_true (by rw [hab])
        rw [hd] at h3
        obtain ⟨k2, N2, h2, hN2⟩ := ihA B
        have e : r15APRMerge (a :: A) (b :: B) = (r15APRMerge A B).map (a :: ·) := by
          rw [← hab]; exact r15APRMerge_same a A B
        rw [e]
        cases hm : r15APRMerge A B with
        | none =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCVL rfl
                (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                  (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf)))))))))
            (by r15apr_bound)
        | some R =>
          rw [hm] at h2
          exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
            (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
              (garCVL rfl
                (garCCS h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl))
                  (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
                    (.stem (.fork (.var rfl) (.var rfl))))))))))))
            (by r15apr_bound)
      · have hne : r15APRContent a ≠ r15APRContent b := by
          intro hcab
          apply hab
          apply r15APRCode_inj
          show Tree.fork (Tree.num a.key) (r15APRContent a) =
            Tree.fork (Tree.num b.key) (r15APRContent b)
          rw [heq, hcab]
        rw [decide_eq_false hne] at h3
        rw [r15APRMerge_conflict a b A B heq hab]
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCVL rfl
              (garCCL h3 (r15APREqIdx Q) (.fork (.var rfl) (.var rfl)) .leaf))))))))
          (by r15apr_bound)
    · -- right head first
      rw [r15APRCmpT_gt _ _ hgt] at h1
      obtain ⟨k2, N2, h2, hN2⟩ := r15APMX_mergeInner Q H a A ihA B
      rw [r15APRMerge_gt a b A B hgt]
      cases hm : r15APRMerge (a :: A) B with
      | none =>
        rw [hm] at h2
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCVS rfl
              (garCCL h2 H.merge (.fork (.var rfl) (.var rfl)) .leaf))))))))
          (by r15apr_bound)
      | some R =>
        rw [hm] at h2
        exact r15APRLe (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl (garCVF rfl
          (garCCS h1 H.cmp (.fork (.var rfl) (.var rfl))
            (garCVS rfl
              (garCCS h2 H.merge (.fork (.var rfl) (.var rfl))
                (.stem (.fork (.var rfl) (.var rfl)))))))))))
          (by r15apr_bound)

theorem r15APMX_merge_twin (Q : List Tree.FO) (H : r15APRHyp Q) :
    ∀ (A B : List r15APRRec), ∃ k N, Tree.gcRunC (garProg ++ Q)
      [.fork (r15APRList A) (r15APRList B)] r15APRMergeF (r15APROpt (r15APRMerge A B)) k N ∧
      N ≤ 10000 * (Tree.size (r15APRList A) + Tree.size (r15APRList B))
  | [], B => by
    have hp := r15APRSize_pos (r15APRList B)
    exact r15APRLe (garCVF rfl (garCVL rfl (.stem (.var rfl)))) (by r15apr_bound)
  | a :: A, B => r15APMX_mergeInner Q H a A (fun B' => r15APMX_merge_twin Q H A B') B

end Gat
end TreeCalculus

#print axioms TreeCalculus.Gat.r15APQCRecDom_run
#print axioms TreeCalculus.Gat.r15APMX_recDom_twin
#print axioms TreeCalculus.Gat.r15APRMerge_run
#print axioms TreeCalculus.Gat.r15APMX_merge_twin
#print axioms TreeCalculus.Gat.r15APMX_mergeInner
#print axioms TreeCalculus.Gat.r15APRMerge_lt
#print axioms TreeCalculus.Gat.r15APRMerge_gt
#print axioms TreeCalculus.Gat.r15APRMerge_same
#print axioms TreeCalculus.Gat.r15APRMerge_conflict
#print axioms TreeCalculus.Gat.r15APRCmpT_lt
#print axioms TreeCalculus.Gat.r15APRCmpT_eq
#print axioms TreeCalculus.Gat.r15APRCmpT_gt
#print axioms TreeCalculus.Gat.r15APRCode_inj
#print axioms TreeCalculus.Gat.r15APRSize_pos
#print axioms Nat.lt_trichotomy
#print axioms TreeCalculus.Gat.r15APIVRecDomT
#print axioms TreeCalculus.Gat.r15APIVRecDomF
