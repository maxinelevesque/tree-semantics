/-
# Open lifting laws for the coded-list recursions

The laws below keep the presentation, list parameter, and recursive function
open. They concern the actual three lifted CwF substitutions of the literal
`ℕ → ℕ` iterator body.

* **`gsa14OpenUp`**, **`gsa14OpenLv`**, **`gsa14OpenRv`** identify the three
  components under those lifts, by derivable equations in `giPres`.

Not proved here. The assembled open append/substitution/checker laws, the
uniform internal monotonicity term, or monoid-fragment soundness.
-/
import TreeCalculus.GatSelfAcceptFull

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Lift along the iterator predecessor, recursive function, and body argument. -/
def gsa14NLLN (g d s : Tm) : Tm :=
  gslLN (gskH g) (gskH d) (gsa14NLL g d s)

set_option maxHeartbeats 2000000 in
theorem gsa14OpenUp_c : check giPres
    (ginStepJ ginSubN
      (gsa14SN (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskUp (v 1) (v 3)))
      (gskUp (v 0) (gsa14SN (v 0) (v 1) (v 2) (v 3)))
      (TmS (gskK (v 0)) (giNatTy (gskK (v 0)))))
    (ginStepD ginSubN
      (gsa14SN (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskUp (v 1) (v 3)))
      (gskUp (v 0) (gsa14SN (v 0) (v 1) (v 2) (v 3)))
      (TmS (gskK (v 0)) (giNatTy (gskK (v 0))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem gsa14OpenLv_c : check giPres
    (ginStepJ ginSubCtx
      (gsa14SN (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskLv (v 1)))
      (gskLv (v 0)) (TmS (gskK (v 0)) (giNatTy (gskK (v 0)))))
    (ginStepD ginSubCtx
      (gsa14SN (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskLv (v 1)))
      (gskLv (v 0)) (TmS (gskK (v 0)) (giNatTy (gskK (v 0))))) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem gsa14OpenRv_c : check giPres
    (ginStepJ ginSubCtx
      (gsa14NSub (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskRv (v 1)))
      (gskRv (v 0)) (TmS (gskK (v 0)) (gskNN (gskK (v 0)))))
    (ginStepD ginSubCtx
      (gsa14NSub (gskK (v 0)) (gskK (v 1)) (gsa14NLLN (v 0) (v 1) (v 2)) (gskRv (v 1)))
      (gskRv (v 0)) (TmS (gskK (v 0)) (gskNN (gskK (v 0))))) = true := by decide +kernel

section
variable {g d s a : Tm}

theorem gsa14NLLNT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gsa14NLLN g d s) (Sub (gskK g) (gskK d)) :=
  gslT_LN (gskT_H hg) (gskT_H hd) (gsa14NLLT hg hd hs)

theorem gsa14OpenUp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) :
    GinE (gsa14SN (gskK g) (gskK d) (gsa14NLLN g d s) (gskUp d a))
      (gskUp g (gsa14SN g d s a)) (TmS (gskK g) (giNatTy (gskK g))) :=
  ginStepInst gsa14OpenUp_c [g, d, s, a]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons ha (.argsNil .teleNil)))))

theorem gsa14OpenLv (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14SN (gskK g) (gskK d) (gsa14NLLN g d s) (gskLv d))
      (gskLv g) (TmS (gskK g) (giNatTy (gskK g))) :=
  ginStepInst gsa14OpenLv_c [g, d, s]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gsa14OpenRv (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (gsa14NSub (gskK g) (gskK d) (gsa14NLLN g d s) (gskRv d))
      (gskRv g) (TmS (gskK g) (gskNN (gskK g))) :=
  ginStepInst gsa14OpenRv_c [g, d, s]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

end
end Gat
end TreeCalculus
