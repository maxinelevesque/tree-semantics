/-
# Open substitution in the decoder's multiplication action

The action runs the same recursive decoder on the right syntax child and
then the left child. Both original child codes and the suffix remain open.

* **`gsa14WordMulActSub`**: the literal multiplication action respects
  arbitrary derivably equal open function, code and suffix arguments.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordTransport

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14WordMulAct (g f a b z : Tm) : Tm :=
  gskApN g f (gskPairI g a (gskApN g f (gskPairI g b z)))

section
variable {g d s f a b z f' a' b' z' : Tm}

theorem gsa14WordMulAct_typed (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hz : GinT z (TmS g (giNatTy g))) :
    GinT (gsa14WordMulAct g f a b z) (TmS g (giNatTy g)) :=
  gskT_apN hg hf (gskT_pair hg ha (gskT_apN hg hf (gskT_pair hg hb hz)))

/-- An actual substitution equation, with no numeral assumptions. -/
theorem gsa14WordMulActSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (ha : GinT a (TmS d (giNatTy d)))
    (hb : GinT b (TmS d (giNatTy d))) (hz : GinT z (TmS d (giNatTy d)))
    (ef : GinE (gsa14NSub g d s f) f' (TmS g (gskNN g)))
    (ea : GinE (gsa14SN g d s a) a' (TmS g (giNatTy g)))
    (eb : GinE (gsa14SN g d s b) b' (TmS g (giNatTy g)))
    (ez : GinE (gsa14SN g d s z) z' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14WordMulAct d f a b z)) (gsa14WordMulAct g f' a' b' z')
      (TmS g (giNatTy g)) := by
  have hp0 := gskT_pair hd hb hz
  have hr := gskT_apN hd hf hp0
  have ep0 := gsa14OPair hg hd hs hb hz eb ez
  have er := (gsa14NAplSub hg hd hs hf hp0).trans
    (gsa14NAplCong hg ef ep0 (gslT_subN hg hd hs hp0))
  have hp1 := gskT_pair hd ha hr
  have ep1 := gsa14OPair hg hd hs ha hr ea er
  exact (gsa14NAplSub hg hd hs hf hp1).trans
    (gsa14NAplCong hg ef ep1 (gslT_subN hg hd hs hp1))

end
end Gat
end TreeCalculus
