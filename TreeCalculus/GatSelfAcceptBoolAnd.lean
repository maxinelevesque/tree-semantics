/-
# Actual conjunction monotonicity functions

The function below extracts both input truths, applies the supplied internal
implication functions, and introduces the resulting conjunction truth.

* **`gsa14MonoAnd_typed`** constructs one actual implication function between
  the two conjunctions from actual functions between their operands.

Not proved here. Uniform internal checker monotonicity or internal fragment
soundness.
-/
import TreeCalculus.GatSelfAcceptBoolMono

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The explicit positive conjunction proof function. -/
def gsa14MonoAnd (g a b c d f h : Tm) : Tm :=
  let A := gsa14Truth g (gskAnd (gskAlgT g) a b)
  let E := ext g A
  let aw := gseWkB g A a
  let bw := gseWkB g A b
  let cw := gseWkB g A c
  let dw := gseWkB g A d
  let U := gsa14Truth E (gskAnd (gskAlgT E) aw bw)
  let V := gsa14Truth E (gskAnd (gskAlgT E) cw dw)
  let fw := gseWk g A (gsa14MonoF g a c) f
  let hw := gseWk g A (gsa14MonoF g b d) h
  let al := gseAplA E U (gsa14Truth E aw) (gsa14AndLeft E aw bw) (qS g A)
  let br := gseAplA E U (gsa14Truth E bw) (gsa14AndRight E aw bw) (qS g A)
  let ac := gseAplA E (gsa14Truth E aw) (gsa14Truth E cw) fw al
  let bd := gseAplA E (gsa14Truth E bw) (gsa14Truth E dw) hw br
  let ci := gseAplA E (gsa14Truth E cw) (gseArr E (gsa14Truth E dw) V)
    (gsa14AndIntro E cw dw) ac
  gseLamA g A (gsa14Truth g (gskAnd (gskAlgT g) c d))
    (gseAplA E (gsa14Truth E dw) V ci bd)

/-- This is a single typed internal function, with arbitrary open operands. -/
theorem gsa14MonoAnd_typed {g a b c d f h : Tm} (hg : GinT g Con)
    (ha : GinT a (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g)))
    (hc : GinT c (TmS g (ginBo g))) (hd : GinT d (TmS g (ginBo g)))
    (hf : GinT f (TmS g (gsa14MonoF g a c))) (hh : GinT h (TmS g (gsa14MonoF g b d))) :
    GinT (gsa14MonoAnd g a b c d f h)
      (TmS g (gsa14MonoF g (gskAnd (gskAlgT g) a b) (gskAnd (gskAlgT g) c d))) := by
  let A := gsa14Truth g (gskAnd (gskAlgT g) a b)
  let E := ext g A
  have hAB := gskT_ifB hg ha hb (ginT_false hg)
  have hCD := gskT_ifB hg hc hd (ginT_false hg)
  have hA := gsa14Truth_typed hg hAB
  have hD := gsa14Truth_typed hg hCD
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have hAw := gseT_wkB hg hA ha
  have hBw := gseT_wkB hg hA hb
  have hCw := gseT_wkB hg hA hc
  have hDw := gseT_wkB hg hA hd
  have hU := gsa14Truth_typed hE (gskT_ifB hE hAw hBw (ginT_false hE))
  have hV := gsa14Truth_typed hE (gskT_ifB hE hCw hDw (ginT_false hE))
  have hTA := gsa14Truth_typed hE hAw
  have hTB := gsa14Truth_typed hE hBw
  have hTC := gsa14Truth_typed hE hCw
  have hTD := gsa14Truth_typed hE hDw
  have eU := (gsa14Truth_sub hE hg hp hAB).trans (gsa14Truth_cong hE (gsa14And_sub hE hg hp ha hb))
  have hInput := ginConv hE (ginT_q hg hA) eU
  have hfw := ginConv hE (gseT_wk hg hA (gsa14MonoF_typed hg ha hc) hf)
    (gsa14MonoF_sub hE hg hp ha hc)
  have hhw := ginConv hE (gseT_wk hg hA (gsa14MonoF_typed hg hb hd) hh)
    (gsa14MonoF_sub hE hg hp hb hd)
  have hal := gseT_aplA hE hU hTA (gsa14AndLeft_typed hE hAw hBw) hInput
  have hbr := gseT_aplA hE hU hTB (gsa14AndRight_typed hE hAw hBw) hInput
  have hac := gseT_aplA hE hTA hTC hfw hal
  have hbd := gseT_aplA hE hTB hTD hhw hbr
  have hci := gseT_aplA hE hTC (gseT_arr hE hTD hV) (gsa14AndIntro_typed hE hCw hDw) hac
  have hout := gseT_aplA hE hTD hV hci hbd
  have eV := (gsa14Truth_sub hE hg hp hCD).trans (gsa14Truth_cong hE (gsa14And_sub hE hg hp hc hd))
  exact gseT_lamA hg hA hD (ginConv hE hout eV.symm)

/-- A concrete internal implication witness carries its actual proof term. -/
structure gsa14MonoWitness (g a b : Tm) where
  left : GinT a (TmS g (ginBo g))
  right : GinT b (TmS g (ginBo g))
  term : Tm
  typed : GinT term (TmS g (gsa14MonoF g a b))

/-- The identity implication, with an explicit lambda term. -/
def gsa14MonoSame {g a : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g))) :
    gsa14MonoWitness g a a :=
  ⟨ha, ha, gseLamA g (gsa14Truth g a) (gsa14Truth g a) (qS g (gsa14Truth g a)),
    gseT_lamA hg (gsa14Truth_typed hg ha) (gsa14Truth_typed hg ha) (ginT_q hg (gsa14Truth_typed hg ha))⟩

/-- Conjunction combines two actual implication witnesses. -/
def gsa14MonoAndW {g a b c d : Tm} (hg : GinT g Con)
    (w1 : gsa14MonoWitness g a c) (w2 : gsa14MonoWitness g b d) :
    gsa14MonoWitness g (gskAnd (gskAlgT g) a b) (gskAnd (gskAlgT g) c d) :=
  ⟨gskT_ifB hg w1.left w2.left (ginT_false hg), gskT_ifB hg w1.right w2.right (ginT_false hg),
    gsa14MonoAnd g a b c d w1.term w2.term, gsa14MonoAnd_typed hg w1.left w2.left w1.right w2.right w1.typed w2.typed⟩

/-- A shared guard combines two actual implication witnesses. -/
def gsa14MonoIfW {g q a b c d : Tm} (hg : GinT g Con) (hq : GinT q (TmS g (ginBo g)))
    (w1 : gsa14MonoWitness g a c) (w2 : gsa14MonoWitness g b d) :
    gsa14MonoWitness g (gskIfB g q a b) (gskIfB g q c d) :=
  ⟨gskT_ifB hg hq w1.left w2.left, gskT_ifB hg hq w1.right w2.right,
    gsa14MonoIf g q a b c d w1.term w2.term,
    gsa14MonoIf_typed hg hq w1.left w2.left w1.right w2.right w1.typed w2.typed⟩

end Gat
end TreeCalculus
