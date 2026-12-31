/-
# Original monoid syntax decodes to faithful ordered words

The term argument is the original `ginCodeTm` encoding. The suffix seed is
one when reading a flattened word, retaining its leading sentinel and its
length. The validity bound is syntactic tree height, with no word-equality
condition.

* **`gsa14WordDecG_code`**: the numeric decoder is exactly ordered-word
  prefixing on every original monoid syntax code at sufficient fuel.
* **`gsa14WordDec_code`**: the literal object decoder has that value by an
  actual derivable equation in `giPres`.
* **`gsa14WordDec_faithful`**: equality of its seed-one values is precisely
  equality of the ordered flattened words.

Not proved here. A uniform internal proof relating accepted numeric proof
codes to equal decoder values; the equations below are numeral schemas.
-/
import TreeCalculus.GatSelfAcceptWordDecodeCompute

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Every original grammar term decodes to its ordered action on the suffix. -/
theorem gsa14WordDecG_code : ∀ a : gsa14MonT, ∀ n z : Nat, gsa14MonTHt a < n →
    gsa14WordDecG n (ginPair (ginCodeTm (gsa14MonTerm a)) z) = gsa14WordAct (gsa14MonWord a) z
  | _, 0, _, h => by omega
  | .x, n + 1, z, _ => by
    simp [gsa14WordDecG, gsa14WordStepA, gsa14MonTerm, gsa14MonWord, gsa14WordAct,
      gskAlgOf, gskNice_l, gskNice_r]
  | .y, n + 1, z, _ => by
    simp [gsa14WordDecG, gsa14WordStepA, gsa14MonTerm, gsa14MonWord, gsa14WordAct,
      gskAlgOf, gskNice_l, gskNice_r]
  | .unit, n + 1, z, _ => by
    simp [gsa14WordDecG, gsa14WordStepA, gsa14MonTerm, gsa14MonWord, gsa14WordAct,
      Examples.Mon.e, gskAlgOf, gskNice_l, gskNice_r, gskHalf_op]
  | .mul a b, n + 1, z, h => by
    have ha : gsa14MonTHt a < n := by simp only [gsa14MonTHt] at h; omega
    have hb : gsa14MonTHt b < n := by simp only [gsa14MonTHt] at h; omega
    have ea := gsa14WordDecG_code a n
      (gsa14WordAct (gsa14MonWord b) z) ha
    have eb := gsa14WordDecG_code b n z hb
    simp [gsa14WordDecG, gsa14WordStepA, gsa14MonTerm, Examples.Mon.mul,
      gskCodeTm_op, gskCodeL_cons, gskCodeL_nil, gskAlgOf, gskNice_odd, gskNice_half,
      gskHalf_op, gskNice_l, gskNice_r, gskNice_hd, gskNice_tl, eb, ea,
      gsa14MonWord, gsa14WordAct_append]

/-- The actual internal decoder computes this value on the very same syntax code. -/
theorem gsa14WordDec_code {g : Tm} (hg : GinT g Con) (a : gsa14MonT) (n z : Nat)
    (h : gsa14MonTHt a < n) :
    GinE (gsa14WordDecI g (giNum g n) (giNum g (ginCodeTm (gsa14MonTerm a))) (giNum g z))
      (giNum g (gsa14WordAct (gsa14MonWord a) z)) (TmS g (giNatTy g)) := by
  have hn := ginT_num hg n
  have ht := ginT_num hg (ginCodeTm (gsa14MonTerm a))
  have hz := ginT_num hg z
  have e := gsa14WordDecCompute hg hg (gsa14IdSub_typed hg) hn ht hz
    (gsa14TmId hg (ginT_nat hg) hn) (gsa14TmId hg (ginT_nat hg) ht) (gsa14TmId hg (ginT_nat hg) hz)
  rw [gsa14WordDecG_code a n z h] at e
  exact (gsa14TmId hg (ginT_nat hg) (gsa14WordDec_typed hg hn ht hz)).symm.trans e

/-- Faithfulness connects the concrete numeric decoder to ordered words. -/
theorem gsa14WordDec_faithful (a b : gsa14MonT) (n m : Nat)
    (ha : gsa14MonTHt a < n) (hb : gsa14MonTHt b < m) :
    gsa14WordDecG n (ginPair (ginCodeTm (gsa14MonTerm a)) 1) =
      gsa14WordDecG m (ginPair (ginCodeTm (gsa14MonTerm b)) 1) ↔ gsa14MonWord a = gsa14MonWord b := by
  rw [gsa14WordDecG_code a n 1 ha, gsa14WordDecG_code b m 1 hb]
  exact gsa14WordAct_faithful _ _

end Gat
end TreeCalculus
