/-
# The numeric term recognizer accepts original monoid syntax codes

The syntactic bound is the expression-tree height. No equality of flattened
words is included in the validity condition.

* **`gsa14MonTOKG_code`**: every two-generator grammar term's original
  `ginCodeTm` code is recognized at every greater numeral fuel.
* **`gsa14MonTOK_accept`**: the actual internal numeric recognizer accepts
  that original syntax code by derivable Boolean computation.

Not proved here. Recognition completeness on arbitrary numeric inputs, the
internal flattening decoder, or uniform internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptMonSyntaxCompute
import TreeCalculus.GatSelfAcceptMonCode
import TreeCalculus.GatSelfAcceptMonoFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14MonTHt : gsa14MonT → Nat
  | .x => 0
  | .y => 0
  | .unit => 0
  | .mul a b => max (gsa14MonTHt a) (gsa14MonTHt b) + 1

/-- Syntactic completeness at a tree-height bound, using the original code layout. -/
theorem gsa14MonTOKG_code : ∀ a : gsa14MonT, ∀ n : Nat, gsa14MonTHt a < n →
    gsa14MonTOKG n (ginCodeTm (gsa14MonTerm a)) = true
  | _, 0, h => by omega
  | .x, _ + 1, _ => rfl
  | .y, _ + 1, _ => rfl
  | .unit, _ + 1, _ => rfl
  | .mul a b, n + 1, h => by
    have ha : gsa14MonTHt a < n := by simp only [gsa14MonTHt] at h; omega
    have hb : gsa14MonTHt b < n := by simp only [gsa14MonTHt] at h; omega
    have ea := gsa14MonTOKG_code a n ha
    have eb := gsa14MonTOKG_code b n hb
    simp [gsa14MonTOKG, gsa14MonTStepA, gsa14MonTerm, Examples.Mon.mul,
      gskCodeTm_op, gskCodeL_cons, gskCodeL_nil, gskAlgOf, gskAnd, gskNand,
      gskNice_odd, gskNice_half, gskHalf_op, gskNice_l, gskNice_r,
      gskNice_isZ, gskNice_hd, gskNice_tl, ea, eb]

/-- Actual object acceptance of a numeral original syntax code, with no word assumption. -/
theorem gsa14MonTOK_accept (a : gsa14MonT) (n : Nat) (h : gsa14MonTHt a < n) :
    GinE (gsa14MonTOKI Examples.TT.emp (giNum Examples.TT.emp n)
      (giNum Examples.TT.emp (ginCodeTm (gsa14MonTerm a)))) (ginTt Examples.TT.emp)
      (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hg := ginT_emp
  have hn := ginT_num hg n
  have ht := ginT_num hg (ginCodeTm (gsa14MonTerm a))
  have e := gsa14MonTOKCompute hg hg (gsa14IdSub_typed hg) hn ht
    (gsa14TmId hg (ginT_nat hg) hn) (gsa14TmId hg (ginT_nat hg) ht)
  rw [gsa14MonTOKG_code a n h] at e
  exact (gsa14TmId hg (ginT_bool hg) (gsa14MonTOK_typed hg hn ht)).symm.trans e

end Gat
end TreeCalculus
