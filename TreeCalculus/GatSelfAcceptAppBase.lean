/-
# Literal substitutions in natural-valued recursive step bodies

The previous function, carried parameter, and lambda input are computed
under the actual successor-step and beta substitutions. The small equations
are checked over variables once, then instantiated at typed inputs.

* **`gsa14NBaseCompute`**: the actual zero-valued base lambda computes zero
  under every typed substitution and on every numeral-valued input term.

Not proved here. The append or code-substitution primitive computation.
-/
import TreeCalculus.GatSelfAcceptIter
import TreeCalculus.GatSelfAcceptCompute

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The actual substitution into the body of a recursive step's lambda. -/
def gsa14NBodyAt (g d s m f u : Tm) : Tm :=
  compS g (giNE g) (gskK d) (giSgN g u)
    (gslLN g (gskH d) (gsa14NAtStep g d s m f))

def gsa14NBodyCtx : Ctx :=
  [Con, Con, Sub (v 0) (v 1), TmS (v 1) (giNatTy (v 1)),
    TmS (v 0) (giNatTy (v 0)), TmS (v 0) (gskNN (v 0)), TmS (v 0) (giNatTy (v 0))]

set_option maxHeartbeats 0 in
theorem gsa14NUpAt_c : gseOK gsa14NBodyCtx
    (gsa14SN (v 0) (gskK (v 1)) (gsa14NBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (gskUp (v 1) (v 3)))
    (gsa14SN (v 0) (v 1) (v 2) (v 3)) (TmS (v 0) (giNatTy (v 0))) := by
  unfold gseOK
  decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NRvAt_c : gseOK gsa14NBodyCtx
    (gsa14NSub (v 0) (gskK (v 1)) (gsa14NBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (gskRv (v 1)))
    (v 5) (TmS (v 0) (gskNN (v 0))) := by
  unfold gseOK
  decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NLvAt_c : gseOK gsa14NBodyCtx
    (gsa14SN (v 0) (gskK (v 1)) (gsa14NBodyAt (v 0) (v 1) (v 2) (v 4) (v 5) (v 6)) (gskLv (v 1)))
    (v 6) (TmS (v 0) (giNatTy (v 0))) := by
  unfold gseOK
  decide +kernel

section
variable {g d s m f u a l : Tm} {A L : Nat}

theorem gsa14NAtStepT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (gskNN g))) :
    GinT (gsa14NAtStep g d s m f) (Sub g (gskH d)) :=
  ginT_comp hg (gskT_H hg) (gskT_H hd)
    (ginT_pair hg (ginT_NE hg) (gskT_NN (ginT_NE hg)) (ginT_sgN hg hm)
      (ginConv hg hf (gskNNSub hg (ginT_NE hg) (ginT_sgN hg hm)).symm))
    (gsa14NLLT hg hd hs)

theorem gsa14NBodyAtT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (gskNN g)))
    (hu : GinT u (TmS g (giNatTy g))) : GinT (gsa14NBodyAt g d s m f u) (Sub g (gskK d)) :=
  ginT_comp hg (ginT_NE hg) (gskT_K hd) (ginT_sgN hg hu)
    (gslT_LN hg (gskT_H hd) (gsa14NAtStepT hg hd hs hm hf))

/-- The real base lambda computes zero under every typed substitution. -/
theorem gsa14NBaseCompute (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    gsa14NRun g (gsa14NSub g d s (gskBaseN d)) (fun _ => 0) := by
  intro u i hu _
  have hκ := ginT_comp hg (ginT_NE hg) (ginT_NE hd) (ginT_sgN hg hu) (gslT_LN hg hd hs)
  exact (gsa14NSubLamApp hg hd hs (ginT_zero (ginT_NE hd)) hu).trans
    (ginZeroSub hg (ginT_NE hd) hκ)

end
end Gat
end TreeCalculus
