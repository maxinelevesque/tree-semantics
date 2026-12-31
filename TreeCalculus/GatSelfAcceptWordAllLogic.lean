/-
# Actual proof operations on universal decoder actions

Weakening, original-code congruence, symmetry and transitivity retain actual
object lambda, application and identity-elimination terms. Every equality
is universal over suffixes inside the theory.

* **`gsa14WordEqCode`**: an actual identity of original numeric term codes
  gives an actual universal equality of decoder actions.
* **`gsa14WordEqSymm`**, **`gsa14WordEqTrans`**: actual universal action
  proof constructors for the corresponding certificate rules.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordAll
import TreeCalculus.GatSelfAcceptWordProof

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g A m a b c z f h : Tm}

def gsa14NatEqPairFirst (hg : GinT g Con) (hz : GinT z (TmS g (giNatTy g)))
    (w : gsa14NatEq g a b) : gsa14NatEq g (gskPairI g a z) (gskPairI g b z) := by
  have hE := ginT_NE hg
  have hzW := gseT_WN hg hz
  have hq := ginT_qN hg
  have hBody := gskT_pair hE hq hzW
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OPair hg hE (ginT_sgN hg hx) hq hzW
      (ginS_qN hg hx) (gseS_wkSgN hg (ginT_nat hg) hz hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg hBody w)
    (gskT_pair hg w.left hz) (gskT_pair hg w.right hz) (eAt w.left) (eAt w.right)

def gsa14WordDecFirst (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) (w : gsa14NatEq g a b) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) :=
  gsa14NatEqAp hg (gsa14WordFun_typed hg hm) (gsa14NatEqPairFirst hg hz w)

def gsa14WordDecSecond (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (w : gsa14NatEq g b c) :
    gsa14NatEq g (gsa14WordDecI g m a b) (gsa14WordDecI g m a c) :=
  gsa14NatEqAp hg (gsa14WordFun_typed hg hm) (gsa14NatEqPairSecond hg ha w)

theorem gsa14WordEqWk (hg : GinT g Con) (hA : GinT A (Ty g))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hf : GinT f (TmS g (gsa14WordEq g m a b))) :
    GinT (gseWk g A (gsa14WordEq g m a b) f)
      (TmS (ext g A) (gsa14WordEq (ext g A) (gseWkN g A m) (gseWkN g A a) (gseWkN g A b))) :=
  ginConv (ginT_ext hg hA) (gseT_wk hg hA (gsa14WordEq_fam.ty hg hm ha hb) hf)
    (gsa14WordEq_fam.sub (ginT_ext hg hA) hg (ginT_p hg hA) hm ha hb)

def gsa14WordEqCode (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (w : gsa14NatEq g a b) : {t : Tm // GinT t (TmS g (gsa14WordEq g m a b))} :=
  gsa14WordEqIntro hg hm w.left w.right
    (gsa14WordDecFirst (ginT_NE hg) (gseT_WN hg hm) (ginT_qN hg)
      (gsa14NatEqSub (ginT_NE hg) hg (ginT_p hg (ginT_nat hg)) w))

def gsa14WordEqRefl (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) : {t : Tm // GinT t (TmS g (gsa14WordEq g m a a))} :=
  gsa14WordEqCode hg hm (gsa14NatEqRefl hg ha)

def gsa14WordEqSymm (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hf : GinT f (TmS g (gsa14WordEq g m a b))) :
    {t : Tm // GinT t (TmS g (gsa14WordEq g m b a))} :=
  gsa14WordEqIntro hg hm hb ha (gsa14NatEqSymm (ginT_NE hg)
    (gsa14WordEqAp (ginT_NE hg) (gseT_WN hg hm) (gseT_WN hg ha) (gseT_WN hg hb)
      (gsa14WordEqWk hg (ginT_nat hg) hm ha hb hf) (ginT_qN hg)))

def gsa14WordEqTrans (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g))) (hc : GinT c (TmS g (giNatTy g)))
    (hf : GinT f (TmS g (gsa14WordEq g m a b))) (hh : GinT h (TmS g (gsa14WordEq g m b c))) :
    {t : Tm // GinT t (TmS g (gsa14WordEq g m a c))} :=
  gsa14WordEqIntro hg hm ha hc (gsa14NatEqTrans (ginT_NE hg)
    (gsa14WordEqAp (ginT_NE hg) (gseT_WN hg hm) (gseT_WN hg ha) (gseT_WN hg hb)
      (gsa14WordEqWk hg (ginT_nat hg) hm ha hb hf) (ginT_qN hg))
    (gsa14WordEqAp (ginT_NE hg) (gseT_WN hg hm) (gseT_WN hg hb) (gseT_WN hg hc)
      (gsa14WordEqWk hg (ginT_nat hg) hm hb hc hh) (ginT_qN hg)))

end
end Gat
end TreeCalculus
