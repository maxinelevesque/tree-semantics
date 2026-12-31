/-
# A larger original-checker fragment with paid demand-erased contexts

The restriction on a seal is syntactic: its body is either a single
hypothesis, or finite K/S demand computation erases every ambient-context
lookup while its copied mass is paid by discarded mass. The condition
permits genuinely checked hypotheses that K discards, and S computation
whose duplication is actually paid. Nested seals bind their own contexts.
Every original constructor, reflection rule and arbitrary MP is retained.

This is a strict extension of the earlier identity-seal fragment. A
literal accepted nontrivial seal with a K-discarded PHyp witnesses the
extension. A minimum affordable Ak proof in this fragment would give a
strictly smaller proof in the same fragment, so none exists for k>=9.

Not proved here. The unrestricted original search may find proofs outside
the fragment. In particular relevant context lookups and unpaid net
expansion in seal bodies remain allowed in the full checker. No original
diagonal classification. NEW c2 source only, unbuilt and unreviewed.
-/
import TreeCalculus.GatBarePushDemandSupport
import TreeCalculus.GatBarePushDemandGrowth
import TreeCalculus.GatBarePushNoActiveS
import TreeCalculus.GatBarePushRelevantJoint
import TreeCalculus.GatBarePushDemandSelective
import TreeCalculus.GatBarePushSealNecessity

namespace TreeCalculus
namespace Gat

/-- Pure proof-code data, independent of any formula, checker answer or
budget. A zero-copy reduction cannot contain an S step, since every S
step copies a strictly positive physical mass. It may erase K arguments. -/
def gbpDemandKClosed (T : Tree) : Prop :=
  ∃ n discarded, gbpDemandSteps T n 0 discarded ∧
    ∀ i d, ¬ gbpCtxAt d (gpwPHyp i) n

/-- A weaker weighted invariant than zero copying. This finite syntactic
computation can duplicate, provided its own discarded resource pays for
every copy. It is independent of the output formula and budget. -/
def gbpDemandPaidClosed (T : Tree) : Prop :=
  ∃ n copied discarded, gbpDemandSteps T n copied discarded ∧ copied ≤ discarded ∧
    ∀ i d, ¬ gbpCtxAt d (gpwPHyp i) n

theorem gbpDemandKClosed_paid {T : Tree} (h : gbpDemandKClosed T) :
    gbpDemandPaidClosed T := by
  obtain ⟨n, d, hs, hn⟩ := h
  exact ⟨n, 0, d, hs, Nat.zero_le _, hn⟩

/-- The exact mass equation proves the size inequality; it is not an
extra premise-extraction or normalization assumption. -/
theorem gbpDemandPaidClosed_extract {T ctx s : Tree} {c : Nat}
    (h : gbpDemandPaidClosed T) (hc : GpwChkR gpbAx ctx T s c) :
    ∃ n copied discarded, gbpDemandSteps T n copied discarded ∧
      copied ≤ discarded ∧ gpwChk gpbAx .leaf n = some (s, n.size) ∧ n.size ≤ T.size := by
  obtain ⟨n, a, b, hsteps, hpaid, hnone⟩ := h
  obtain ⟨d, hd⟩ := gbpDemandSteps_native hsteps hc
  have hclosed := gbpCtxNoHyp_erase hd hnone
  have hm := gbpDemandSteps_mass hsteps
  exact ⟨n, a, b, hsteps, hpaid, gbpClosed_checked hclosed, by omega⟩

/-- In this explicit case relevant context elimination gives a native
closed proof at most as large as the STORED body, not its nominal grade. -/
theorem gbpDemandKClosed_extract {T ctx s : Tree} {c : Nat}
    (h : gbpDemandKClosed T) (hc : GpwChkR gpbAx ctx T s c) :
    ∃ n discarded, gbpDemandSteps T n 0 discarded ∧
      gpwChk gpbAx .leaf n = some (s, n.size) ∧ n.size ≤ T.size := by
  obtain ⟨n, d, hsteps, hnone⟩ := h
  obtain ⟨a, ha⟩ := gbpDemandSteps_native hsteps hc
  have hclosed := gbpCtxNoHyp_erase ha hnone
  have hm := gbpDemandSteps_mass hsteps
  exact ⟨n, d, hsteps, gbpClosed_checked hclosed, by omega⟩

inductive gbpDemandSealFragment : Tree → Prop where
  | k (A B : Tree) : gbpDemandSealFragment (gpwPK A B)
  | s (A B C : Tree) : gbpDemandSealFragment (gpwPS A B C)
  | mp {p q : Tree} : gbpDemandSealFragment p → gbpDemandSealFragment q →
      gbpDemandSealFragment (gpwPMP p q)
  | run (u f x : Tree) : gbpDemandSealFragment (gpwPRun u f x)
  | nec (kN : Tree) {p : Tree} : gbpDemandSealFragment p →
      gbpDemandSealFragment (gpwPNec kN p)
  | bc (kN n f x m g y : Tree) : gbpDemandSealFragment (gpwPBc kN n f x m g y)
  | hyp (i : Tree) : gbpDemandSealFragment (gpwPHyp i)
  | ax (u Y : Tree) : gbpDemandSealFragment (gpwPAx u Y)
  | seal (hs kN : Tree) {T : Tree} : gbpDemandSealFragment T →
      ((∃ i, T = gpwPHyp i) ∨ gbpDemandPaidClosed T) →
      gbpDemandSealFragment (gpwPSeal hs kN T)

theorem gbpDemandSealFragment_ctx {p t : Tree} {d : Nat}
    (ht : gbpDemandSealFragment t) (hpath : gbpCtxAt d p t) : gbpDemandSealFragment p := by
  revert ht
  induction hpath with
  | refl => intro ht; exact ht
  | left h ih => intro ht; exact ih (by cases ht; assumption)
  | right h ih => intro ht; exact ih (by cases ht; assumption)
  | nec kN h ih => intro ht; exact ih (by cases ht; assumption)

theorem gbpDemandSealFragment_body {hs kN T : Tree}
    (h : gbpDemandSealFragment (gpwPSeal hs kN T)) :
    gbpDemandSealFragment T ∧ ((∃ i, T = gpwPHyp i) ∨ gbpDemandPaidClosed T) := by
  cases h with
  | «seal» hs kN hbody hguard => exact ⟨hbody, hguard⟩

theorem gbpDemandSealFragment_step {p q : Tree} {a b : Nat}
    (h : gbpDemandStep p q a b) :
    gbpDemandSealFragment p → gbpDemandSealFragment q := by
  induction h with
  | k A B p q =>
    intro ht
    cases ht with
    | mp hf hq => cases hf with | mp hk hp => exact hp
  | s A B C p q r =>
    intro ht
    cases ht with
    | mp hf hr =>
      cases hf with
      | mp hg hq => cases hg with | mp hs hp => exact .mp (.mp hp hr) (.mp hq hr)
  | left h r ih => intro ht; cases ht with | mp hp hr => exact .mp (ih hp) hr
  | right r h ih => intro ht; cases ht with | mp hr hp => exact .mp hr (ih hp)

theorem gbpDemandSealFragment_steps {p q : Tree} {a b : Nat}
    (h : gbpDemandSteps p q a b) :
    gbpDemandSealFragment p → gbpDemandSealFragment q := by
  induction h with
  | refl => intro ht; exact ht
  | one h => exact gbpDemandSealFragment_step h
  | trans h1 h2 ih1 ih2 => intro ht; exact ih2 (ih1 ht)

/-- The old syntactic fragment embeds literally, at unchanged grades. -/
theorem gbpTrivialSealProof_demand {p : Tree} (h : gbpTrivialSealProof p) :
    gbpDemandSealFragment p := by
  induction h with
  | k A B => exact .k A B
  | s A B C => exact .s A B C
  | mp hp hq ihp ihq => exact .mp ihp ihq
  | run u f x => exact .run u f x
  | nec kN hp ih => exact .nec kN ih
  | bc kN n f x m g y => exact .bc kN n f x m g y
  | hyp i => exact .hyp i
  | ax u Y => exact .ax u Y
  | «seal» hs kN i => exact .seal hs kN (.hyp i) (Or.inl ⟨i, rfl⟩)

/-- Relevant-context refinement of the c1 fragment theorem. K-discarded
checked hypotheses are allowed. Source-size descent stays inside this
independently defined fragment and keeps exactly the original Ak. -/
theorem gbpDemandSealFragment_no_affordable_first {k : Nat} (hk : 9 ≤ k)
    {t : Tree} (ht : gbpDemandSealFragment t) :
    ¬ ∃ c, gpwChk gpbAx .leaf t = some (gbpFirstSentence k, c) ∧ c ≤ k := by
  have go : ∀ n, ∀ t : Tree, t.size = n → gbpDemandSealFragment t →
      gpwChk gpbAx .leaf t = some (gbpFirstSentence k, t.size) → t.size ≤ k → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t he ht hc hsize
      obtain ⟨d, hs, jN, T, a, hpath, hseal, hpaid, hT, hB, hK, hnon⟩ :=
        gbpAffordable_first_seal_checked hk hc hsize
      have hnode := gbpDemandSealFragment_ctx ht hpath
      obtain ⟨hbody, hguard⟩ := gbpDemandSealFragment_body hnode
      rcases hguard with ⟨i, hi⟩ | hclosed
      · exact hnon i hi
      · obtain ⟨w, copied, discarded, hsteps, hbalance, hw, hsmall⟩ :=
          gbpDemandPaidClosed_extract hclosed hT
        have hwF := gbpDemandSealFragment_steps hsteps hbody
        have hs : w.size < n := by
          simp only [gpwPSeal, Tree.size] at hpaid
          omega
        exact ih w.size hs w rfl hwF hw (by omega)
  rintro ⟨c, hc, hb⟩
  have he := gpwR_size (gpwChk_iff.1 hc) rfl
  exact go t.size t rfl ht (by simpa only [he] using hc) (by omega)

theorem gbpDemandSealFragment_symbolic_witness (B : Nat) (hB : 5 ≤ B) :
    ∃ t, let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      gbpDemandSealFragment t ∧ gpwChk gpbAx .leaf t = some
        (gpwEv gpwSearchT (.fork gpbAx (.fork (gpwN B) φ)) Tree.tt, t.size) ∧
      t.size ≤ 2 * (gpwN B).size + 1041 := by
  obtain ⟨t, ht, hc, hs⟩ := gbpTrivialSeals_search_witness B hB
  exact ⟨t, gbpTrivialSealProof_demand ht, hc, hs⟩

/-- A nontrivial seal admitted by the new fragment but forbidden by the
old one. Its PHyp is checked, yet K computation erases it and returns
the same fixed closed K theorem. This is relevance, not no-occurrence. -/
theorem gbpDemandSealFragment_discarded_hyp_witness :
    ∃ T j node,
      let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      T ≠ gbpHypZero ∧ gbpCtxAt 5 gbpHypZero T ∧
      GpwChkR gpbAx (gbpOneHyp 5 φ) T φ j ∧
      gbpDemandKClosed T ∧ node = gpwPSeal (gbpOneHyp 5 φ) (gpwN j) T ∧
      gbpDemandSealFragment node ∧
      gpwChk gpbAx .leaf node = some (gpwImp (gpwBx 5 φ) (gpwBx j φ), node.size) ∧
      ¬ gbpTrivialSealProof node := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let p := gpwPK .leaf .leaf
  let T := gpwPMP (gpwPMP (gpwPK φ φ) p) gbpHypZero
  let j := φ.size + φ.size + 23
  let hs := gbpOneHyp 5 φ
  let node := gpwPSeal hs (gpwN j) T
  have hT : GpwChkR gpbAx hs T φ j := by
    have h := GpwChkR.mp (GpwChkR.mp (GpwChkR.k hs φ φ) (GpwChkR.k hs .leaf .leaf))
      (gbpHypZero_nominal 5 φ)
    exact h
  have hclosed : gbpDemandKClosed T := by
    refine ⟨p, (gpwPK φ φ).size + 5 + (gbpHypZero.size + 5), .one (.k φ φ p gbpHypZero), ?_⟩
    intro i d hpath
    dsimp only [p] at hpath
    cases hpath
  have hF : gbpDemandSealFragment node := .seal hs (gpwN j)
    (.mp (.mp (.k φ φ) (.k .leaf .leaf)) (.hyp (Tree.num 0))) (Or.inr (gbpDemandKClosed_paid hclosed))
  have hcheck := gbpClosed_checked (GpwChkR.tmpl (ctx := .leaf) (kN := gpwN j) hT
    (by rw [gpwVal_N]; exact Nat.le_refl _))
  refine ⟨T, j, node, ?_, .right (.refl _), hT, hclosed, rfl, hF, ?_, ?_⟩
  · intro h
    have he := congrArg (fun t => t.size) h
    simp only [T, gbpPMP_size, gbpHypZero_size] at he
    have hp := gpwSize_pos p
    omega
  · simpa only [node, hs, gpwChain, gbpOneHyp, gpwEntK, gpwEntS, gpwBx] using hcheck
  · intro hold
    obtain ⟨i, hi⟩ := gbpTrivialSealProof_body hold
    have htag := congrArg (fun t => gfbFst t) hi
    simp only [T, gpwPMP, gpwPHyp, gfbFst] at htag
    cases htag

theorem gbpIProof_demand_fragment (A : Tree) : gbpDemandSealFragment (gbpIProof A) :=
  .mp (.mp (.s _ _ _) (.k _ _)) (.k _ _)

/-- Positive copying really occurs in a permitted seal body. This uses
the original S/I computation, then K discards an actually checked PHyp.
The copied mass is paid by the literal removed proof nodes. -/
theorem gbpDemandSealFragment_paid_S_witness :
    ∃ T j node copied discarded,
      let φ := gpwImp .leaf (gpwImp .leaf .leaf)
      GpwChkR gpbAx (gbpOneHyp 5 φ) T φ j ∧
      gbpCtxAt 5 gbpHypZero T ∧
      gbpDemandSteps T (gpwPK .leaf .leaf) copied discarded ∧
      0 < copied ∧ copied ≤ discarded ∧
      node = gpwPSeal (gbpOneHyp 5 φ) (gpwN j) T ∧
      gbpDemandSealFragment node ∧
      gpwChk gpbAx .leaf node = some (gpwImp (gpwBx 5 φ) (gpwBx j φ), node.size) := by
  let φ := gpwImp .leaf (gpwImp .leaf .leaf)
  let p := gpwPK .leaf .leaf
  let q := gpwPMP (gbpIProof φ) p
  let T := gpwPMP (gpwPMP (gpwPK φ φ) q) gbpHypZero
  let j := (gpwPK φ φ).size + (gbpIProof φ).size + 25
  let hs := gbpOneHyp 5 φ
  let node := gpwPSeal hs (gpwN j) T
  have hp : GpwChkR gpbAx hs p φ 5 := .k hs .leaf .leaf
  have hI : GpwChkR gpbAx hs (gbpIProof φ) (gpwImp φ φ) (gbpIProof φ).size := by
    let cert (ctx : Tree) := GpwChkR.mp
      (GpwChkR.mp (GpwChkR.s (Ax := gpbAx) ctx φ (gpwImp φ φ) φ)
        (GpwChkR.k ctx φ (gpwImp φ φ))) (GpwChkR.k ctx φ φ)
    exact (gpwR_size (cert .leaf) rfl) ▸ cert hs
  have hT : GpwChkR gpbAx hs T φ j := by
    have h := GpwChkR.mp (GpwChkR.mp (GpwChkR.k hs φ φ) (GpwChkR.mp hI hp))
      (gbpHypZero_nominal 5 φ)
    have he : φ.size + φ.size + 3 + ((gbpIProof φ).size + 5 + 5) + 5 + 5 + 5 = j := by
      simp only [j, gpwPK, Tree.size]
      omega
    exact he ▸ h
  let copied := p.size + 5
  let discarded := ((gpwPK φ φ).size + 5 + (gbpHypZero.size + 5)) +
    (((gpwPS φ (gpwImp φ φ) φ).size + 5) +
      ((gpwPK φ (gpwImp φ φ)).size + 5 + (gpwPMP (gpwPK φ φ) p).size + 5))
  have hsteps : gbpDemandSteps T p copied discarded := by
    have hk : gbpDemandStep T q 0 ((gpwPK φ φ).size + 5 + (gbpHypZero.size + 5)) :=
      .k φ φ q gbpHypZero
    have hs : gbpDemandStep q
        (gpwPMP (gpwPMP (gpwPK φ (gpwImp φ φ)) p) (gpwPMP (gpwPK φ φ) p))
        copied ((gpwPS φ (gpwImp φ φ) φ).size + 5) :=
      .s φ (gpwImp φ φ) φ (gpwPK φ (gpwImp φ φ)) (gpwPK φ φ) p
    have hk' := gbpDemandStep.k φ (gpwImp φ φ) p (gpwPMP (gpwPK φ φ) p)
    simpa only [copied, discarded, Nat.zero_add, Nat.add_zero, Nat.add_assoc] using
      gbpDemandSteps.trans (.one hk) (.trans (.one hs) (.one hk'))
  have hpaid : copied ≤ discarded := by
    have hm := gbpDemandSteps_mass hsteps
    have hsize : p.size ≤ T.size := by simp only [T, q, gbpPMP_size]; omega
    omega
  have hclosed : gbpDemandPaidClosed T := by
    refine ⟨p, copied, discarded, hsteps, hpaid, ?_⟩
    intro i d hpath
    dsimp only [p] at hpath
    cases hpath
  have hF : gbpDemandSealFragment node := .seal hs (gpwN j)
    (.mp (.mp (.k φ φ) (.mp (gbpIProof_demand_fragment φ) (.k .leaf .leaf)))
      (.hyp (Tree.num 0))) (Or.inr hclosed)
  have hcheck := gbpClosed_checked (GpwChkR.tmpl (ctx := .leaf) (kN := gpwN j) hT
    (by rw [gpwVal_N]; exact Nat.le_refl _))
  exact ⟨T, j, node, copied, discarded, hT, .right (.refl _), hsteps,
    by dsimp [copied]; omega, hpaid, rfl, hF, by
      simpa only [node, hs, gpwChain, gbpOneHyp, gpwEntK, gpwEntS, gpwBx] using hcheck⟩

end Gat
end TreeCalculus
