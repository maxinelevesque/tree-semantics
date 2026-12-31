/-
# Open primitive substitution with arbitrary derivable target values

These composition rules preserve arbitrary open terms. They supply the
primitive cases of the substitution relation for the whole checker.

* **`gsa14OIfN`**, **`gsa14OPair`**, **`gsa14OHalf`** combine actual
  substitution equations with derivable open input equations.

Not proved here. Whole checker naturality, uniform internal monotonicity,
or internal monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptOpenApp

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s a b c a' b' c' : Tm}

theorem gsa14OSucc (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (giSucc d a)) (giSucc g a') (TmS g (giNatTy g)) :=
  (ginSuccSub hg hd ha hs).trans (ginCongSucc hg ea)

theorem gsa14OHalf (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskHalfI d a)) (gskHalfI g a') (TmS g (giNatTy g)) :=
  (gsa14HalfSub hg hd hs ha).trans (gsa14HalfCong hg (gslT_subN hg hd hs ha) ea)

theorem gsa14OL (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskLI d a)) (gskLI g a') (TmS g (giNatTy g)) :=
  (gsa14LSub hg hd hs ha).trans (gseCongFst hg (gseCongUnpair hg (gslT_subN hg hd hs ha) ea))

theorem gsa14OR (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskRI d a)) (gskRI g a') (TmS g (giNatTy g)) :=
  (gsa14RSub hg hd hs ha).trans (gseCongSnd hg (ginT_unpair hg (gslT_subN hg hd hs ha)) (gseCongUnpair hg (gslT_subN hg hd hs ha) ea))

theorem gsa14OHd (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginHdI d a)) (ginHdI g a') (TmS g (giNatTy g)) :=
  (gsiHdSub hg hd hs ha).trans (gsiCongHd hg (gslT_subN hg hd hs ha) ea)

theorem gsa14OTl (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginTlI d a)) (ginTlI g a') (TmS g (giNatTy g)) :=
  (gsiTlSub hg hd hs ha).trans (gsiCongTl hg (gslT_subN hg hd hs ha) ea)

theorem gsa14ODbl (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginDblI d a)) (ginDblI g a') (TmS g (giNatTy g)) :=
  (ginS_dblSub hg hd hs ha).trans (ginCongDbl hg (gslT_subN hg hd hs ha) ea)

theorem gsa14OIsZ (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (giIsZeroI d a)) (giIsZeroI g a') (TmS g (ginBo g)) :=
  (gslS_isZeroSub hg hd hs ha).trans (gslCongIsZero hg (gslT_subN hg hd hs ha) ea)

theorem gsa14OOdd (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (ginOddI d a)) (ginOddI g a') (TmS g (ginBo g)) :=
  (ginS_oddSub hg hd hs ha).trans (ginCongOdd hg (gslT_subN hg hd hs ha) ea)

theorem gsa14OPair (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskPairI d a b)) (gskPairI g a' b') (TmS g (giNatTy g)) :=
  (gsePairSub hg hd hs ha hb).trans (gseCongPair hg (gslT_subN hg hd hs ha) (gslT_subN hg hd hs hb) ea eb)

theorem gsa14ODrop (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginDropI d a b)) (ginDropI g a' b') (TmS g (giNatTy g)) :=
  (gsiDropSub hg hd hs ha hb).trans (gsiCongDrop hg (gslT_subN hg hd hs hb) ea eb)

theorem gsa14OEq (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (ginEqI d a b)) (ginEqI g a' b') (TmS g (ginBo g)) :=
  (gslEqSub hg hd hs ha hb).trans (gslCongEq hg (gslT_subN hg hd hs ha) (gslT_subN hg hd hs hb) ea eb)

theorem gsa14ONth (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (ginNthI d a b)) (ginNthI g a' b') (TmS g (giNatTy g)) :=
  gsa14OHd hg hd hs (ginT_drop hd ha hb) (gsa14ODrop hg hd hs ha hb ea eb)

theorem gsa14OIfN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (hc : GinT c (TmS d (ginBo d)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g))) (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g)))
    (ec : GinE (gsa14SB g d s c) c' (TmS g (ginBo g))) :
    GinE (gsa14SN g d s (gskIfN d c a b)) (gskIfN g c' a' b') (TmS g (giNatTy g)) :=
  (gseS_ifSubN hg hd hs ha hb hc).trans
    (gseCongIfC giNatTy ginT_nat ginNatSub hg ea eb ec (gslT_subB hg hd hs hc))

end
end Gat
end TreeCalculus
