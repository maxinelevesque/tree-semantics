/-
N3 push, cost: the exact recurrence of the actual tree-coded translator and
an input-size lower bound. Imports only accepted modules.

`r15NetTranslateF` (GatNetwork15Relay) is the first-order body compiled into
`r15NetTranslate`. Its weighted run (`gcRunC`, GatCostSim) is assembled here
from the accepted constructor weights and five sub-calls of `guProg`:

* `gtChkF` on the serialized source triple (position 5),
* `guCheckF` on the serialized morphism with its presentations and
  obligations (45),
* `guRegF` on the serialized regularity input (47),
* `guJF` on the serialized judgement translation input (41),
* `guDF` on the serialized derivation translation input (75).

`n3pTranslate_recurrence`: for ANY weighted traces of those five sub-calls,
the translator's weight is exactly

  w_chk + w_morph + w_reg + w_J + w_D
    + Q(gtPres P) + 2·Q(guEncM P Q F ds) + Q(guEncR P ds) + Q(guMorph F) + 2215,

where `Q = r15NetQuoteW` is the accepted cost of constructing an embedded
literal (the source presentation, the morphism package — quoted twice — the
regularity package and the morphism image table are literals of the compiled
body). The EvalC count of `r15NetTranslate` is that plus 18, and by
determinism it is the only count.

**Input-size lower bound (`n3pTranslate_lower`).** `Q(t)` is between the
node count of `t` and 17 times it (`n3pQuoteW_bounds`), so every accepted
translation costs at least
`nodes(gtPres P) + 2·nodes(guEncM P Q F ds) + nodes(guEncR P ds) + nodes(guMorph F) + 2233`
EvalC steps. This is a genuine input-dependent cost: the embedded serialized
presentations, morphism and obligations are re-constructed on every run.

**Upper bound, reduced.** Each sub-call weight is at most `2817 ×` its
first-order step count (when its body's variable indices are ≤ 200; checked
for all of `guProg` in GatDescentPushCost). A closed bound of those five step
counts in serialized size is NOT proved here; the recurrence states exactly
what remains. No host operation is charged zero: every term above is a
constructor weight of the accepted simulation.

Run this diagnostic separately from the library.
-/
import TreeCalculus.GatNetwork15Relay

set_option autoImplicit false

namespace TreeCalculus.Gat

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-! ## Literal construction costs versus tree size -/

def n3pTNodes : Tree → Nat
  | .leaf => 1
  | .stem t => n3pTNodes t + 1
  | .fork a b => n3pTNodes a + n3pTNodes b + 1

theorem n3pQuoteW_bounds : ∀ t : Tree, n3pTNodes t ≤ r15NetQuoteW t ∧ r15NetQuoteW t ≤ 17 * n3pTNodes t
  | .leaf => by simp only [n3pTNodes, r15NetQuoteW] <;> omega
  | .stem t => by
    have ih := n3pQuoteW_bounds t
    simp only [n3pTNodes, r15NetQuoteW] <;> omega
  | .fork a b => by
    have ha := n3pQuoteW_bounds a
    have hb := n3pQuoteW_bounds b
    simp only [n3pTNodes, r15NetQuoteW] <;> omega

/-! ## The exact recurrence -/

/-- Literal-construction part of the translator's weight. -/
def n3pTranslateQuote (P Q : Pres) (F : GmMorph) (ds : List Deriv) : Nat :=
  r15NetQuoteW (gtPres P) + 2 * r15NetQuoteW (guEncM P Q F ds) + r15NetQuoteW (guEncR P ds) +
    r15NetQuoteW (guMorph F)

/-- **Exact recurrence of the translator's weighted run**, from any weighted
runs of its five sub-calls. -/
theorem n3pTranslate_recurrence (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) {k1 w1 k2 w2 k3 w3 k4 w4 k5 w5 : Nat}
    (h1 : Tree.gcRunC (r15NetTransferProg P Q F ds) [gtEnc P J d] gtChkF Tree.tt k1 w1)
    (h2 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncM P Q F ds] guCheckF Tree.tt k2 w2)
    (h3 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncR P ds] guRegF Tree.tt k3 w3)
    (h4 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncJ F J] guJF (gtJ (gmJ F J)) k4 w4)
    (h5 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guArgD P Q F ds J (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds J d)) k5 w5) :
    ∃ k w, Tree.gcRunC (r15NetTransferProg P Q F ds) [r15NetProofPair J d]
        (r15NetTranslateF P Q F ds) (r15NetProofPair (gmJ F J) (gmD P Q F ds J d)) k w ∧
      w = w1 + w2 + w3 + w4 + w5 + n3pTranslateQuote P Q F ds + 2215 := by
  obtain ⟨_, hq1⟩ := r15NetQuote_run (r15NetTransferProg P Q F ds)
    [gtDeriv d, gtJ J, r15NetProofPair J d] (gtPres P)
  obtain ⟨_, hq2⟩ := r15NetQuote_run (r15NetTransferProg P Q F ds)
    [Tree.leaf, gtDeriv d, gtJ J, r15NetProofPair J d] (guEncM P Q F ds)
  obtain ⟨_, hq3⟩ := r15NetQuote_run (r15NetTransferProg P Q F ds)
    [Tree.leaf, Tree.leaf, gtDeriv d, gtJ J, r15NetProofPair J d] (guEncR P ds)
  obtain ⟨_, hq4⟩ := r15NetQuote_run (r15NetTransferProg P Q F ds)
    [Tree.leaf, Tree.leaf, Tree.leaf, gtDeriv d, gtJ J, r15NetProofPair J d] (guMorph F)
  obtain ⟨_, hq5⟩ := r15NetQuote_run (r15NetTransferProg P Q F ds)
    [Tree.leaf, Tree.leaf, Tree.leaf, gtDeriv d, gtJ J, r15NetProofPair J d] (guEncM P Q F ds)
  have hsrc := Tree.gcRunC.call (f := 5)
    (Tree.gcRunC.fork hq1 (Tree.gcRunC.fork (Tree.gcRunC.var (i := 1) rfl) (Tree.gcRunC.var (i := 0) rfl))) rfl h1
  have hmor := Tree.gcRunC.call (f := 45) hq2 rfl h2
  have hreg := Tree.gcRunC.call (f := 47) hq3 rfl h3
  have hJ := Tree.gcRunC.call (f := 41) (Tree.gcRunC.fork hq4 (Tree.gcRunC.var (i := 4) rfl)) rfl h4
  have hD := Tree.gcRunC.call (f := 75)
    (Tree.gcRunC.fork hq5 (Tree.gcRunC.fork (Tree.gcRunC.var (i := 4) rfl) (Tree.gcRunC.var (i := 3) rfl))) rfl h5
  have htr := Tree.gcRunC.caseFork (e0 := .leaf) (e1 := .leaf)
    (Tree.gcRunC.var (P := r15NetTransferProg P Q F ds) (env := [r15NetProofPair J d]) (i := 0)
      (t := Tree.fork (gtJ J) (gtDeriv d)) rfl)
    (Tree.gcRunC.caseStem (e0 := .leaf) (e2 := .leaf) hsrc
      (Tree.gcRunC.caseStem (e0 := .leaf) (e2 := .leaf) hmor
        (Tree.gcRunC.caseStem (e0 := .leaf) (e2 := .leaf) hreg (Tree.gcRunC.fork hJ hD))))
  refine ⟨_, _, htr, ?_⟩
  unfold n3pTranslateQuote
  omega

/-- The EvalC count of the compiled translator follows the recurrence, and
is the only count on that input. -/
theorem n3pTranslate_evalC_recurrence (P Q : Pres) (F : GmMorph) (ds : List Deriv)
    (J : Judgement) (d : Deriv) {k1 w1 k2 w2 k3 w3 k4 w4 k5 w5 : Nat}
    (h1 : Tree.gcRunC (r15NetTransferProg P Q F ds) [gtEnc P J d] gtChkF Tree.tt k1 w1)
    (h2 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncM P Q F ds] guCheckF Tree.tt k2 w2)
    (h3 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncR P ds] guRegF Tree.tt k3 w3)
    (h4 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncJ F J] guJF (gtJ (gmJ F J)) k4 w4)
    (h5 : Tree.gcRunC (r15NetTransferProg P Q F ds) [guArgD P Q F ds J (gtDeriv d)] guDF
      (gtDeriv (gmD P Q F ds J d)) k5 w5) :
    Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
        (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))
        (w1 + w2 + w3 + w4 + w5 + n3pTranslateQuote P Q F ds + 2233) ∧
      ∀ r m, Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d) r m →
        m = w1 + w2 + w3 + w4 + w5 + n3pTranslateQuote P Q F ds + 2233 := by
  obtain ⟨k, w, htr, hw⟩ := n3pTranslate_recurrence P Q F ds J d h1 h2 h3 h4 h5
  have he := r15NetTranslate_cost P Q F ds J d htr
  rw [hw] at he
  have he' : Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d)
      (r15NetProofPair (gmJ F J) (gmD P Q F ds J d))
      (w1 + w2 + w3 + w4 + w5 + n3pTranslateQuote P Q F ds + 2233) :=
    he.cast (by omega)
  exact ⟨he', fun r m hm => (hm.det he').2⟩

/-- The five sub-calls really have weighted runs on every accepted input, so
the recurrence applies to every accepted translation. -/
theorem n3pTranslate_components (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) :
    ∃ k1 w1 k2 w2 k3 w3 k4 w4 k5 w5,
      Tree.gcRunC (r15NetTransferProg P Q F ds) [gtEnc P J d] gtChkF Tree.tt k1 w1 ∧
      Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncM P Q F ds] guCheckF Tree.tt k2 w2 ∧
      Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncR P ds] guRegF Tree.tt k3 w3 ∧
      Tree.gcRunC (r15NetTransferProg P Q F ds) [guEncJ F J] guJF (gtJ (gmJ F J)) k4 w4 ∧
      Tree.gcRunC (r15NetTransferProg P Q F ds) [guArgD P Q F ds J (gtDeriv d)] guDF
        (gtDeriv (gmD P Q F ds J d)) k5 w5 := by
  have hs := r15NetTransfer_lift P Q F ds (guChk_run P J d)
  rw [hc] at hs
  have hm := r15NetTransfer_lift P Q F ds (guCheck_run P Q F ds)
  rw [hF] at hm
  have hr := r15NetTransfer_lift P Q F ds (guReg_run P ds)
  rw [hR] at hr
  have hj := r15NetTransfer_lift P Q F ds (guJ_run F J)
  have hd := r15NetTransfer_lift P Q F ds (guD_run P Q F ds d J)
  obtain ⟨k1, w1, c1⟩ := Tree.gcRunC_of_run hs
  obtain ⟨k2, w2, c2⟩ := Tree.gcRunC_of_run hm
  obtain ⟨k3, w3, c3⟩ := Tree.gcRunC_of_run hr
  obtain ⟨k4, w4, c4⟩ := Tree.gcRunC_of_run hj
  obtain ⟨k5, w5, c5⟩ := Tree.gcRunC_of_run hd
  exact ⟨k1, w1, k2, w2, k3, w3, k4, w4, k5, w5, c1, c2, c3, c4, c5⟩

/-- **Input-size lower bound** for every accepted translation: the compiled
translator reconstructs the serialized source presentation, morphism package
(twice), regularity package and image table on every run. -/
theorem n3pTranslate_lower (P Q : Pres) (F : GmMorph) (ds : List Deriv) (J : Judgement)
    (d : Deriv) (hc : check P J d = true) (hF : gmCheck P Q F ds = true)
    (hR : gmRegular P ds = true) {r : Tree} {m : Nat}
    (hm : Tree.EvalC (r15NetTranslate P Q F ds) (r15NetProofPair J d) r m) :
    n3pTNodes (gtPres P) + 2 * n3pTNodes (guEncM P Q F ds) + n3pTNodes (guEncR P ds) +
      n3pTNodes (guMorph F) + 2233 ≤ m := by
  obtain ⟨k1, w1, k2, w2, k3, w3, k4, w4, k5, w5, c1, c2, c3, c4, c5⟩ :=
    n3pTranslate_components P Q F ds J d hc hF hR
  have hrec := (n3pTranslate_evalC_recurrence P Q F ds J d c1 c2 c3 c4 c5).2 r m hm
  have b1 := n3pQuoteW_bounds (gtPres P)
  have b2 := n3pQuoteW_bounds (guEncM P Q F ds)
  have b3 := n3pQuoteW_bounds (guEncR P ds)
  have b4 := n3pQuoteW_bounds (guMorph F)
  unfold n3pTranslateQuote at hrec
  omega

/-- Literal-construction part of the translator, bounded above by 17 times
the serialized node count. -/
theorem n3pTranslateQuote_upper (P Q : Pres) (F : GmMorph) (ds : List Deriv) :
    n3pTranslateQuote P Q F ds ≤
      17 * (n3pTNodes (gtPres P) + 2 * n3pTNodes (guEncM P Q F ds) + n3pTNodes (guEncR P ds) +
        n3pTNodes (guMorph F)) := by
  have b1 := n3pQuoteW_bounds (gtPres P)
  have b2 := n3pQuoteW_bounds (guEncM P Q F ds)
  have b3 := n3pQuoteW_bounds (guEncR P ds)
  have b4 := n3pQuoteW_bounds (guMorph F)
  unfold n3pTranslateQuote
  omega

end TreeCalculus.Gat
