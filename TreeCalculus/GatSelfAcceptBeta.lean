/-
# The literal three-argument checker wrapper: all beta applications

This calculation is generic in its Boolean body. It reduces the exact
three closed lambda applications and every binder substitution, without
expanding the checker step.

* **`gsa14Close3`**: three applications of the literal three-lambda closure
  equal substitution of all three arguments into its Boolean body.
* **`gsa14WholeBeta`**: the same object equation for the actual closed
  `gskChkF`, retaining its exact internal body under the three substitutions.

Not proved here. Natural substitution of the whole checker body, or positive
acceptance. The empty positive closed result is in `GatSelfAcceptClosed`.
-/
import TreeCalculus.GatSelfAcceptBase
import TreeCalculus.GatSelfKernelTyped

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Three applications with the closed-type annotations of the actual checker. -/
def gsa14Apply3 (f n p x : Tm) : Tm :=
  giAp2 (Examples.TT.aplTm Examples.TT.emp giN0 ginNNB2 f n) p x

/-- Closure of an arbitrary Boolean body in the three-natural context. -/
def gsa14Closure3 (t : Tm) : Tm :=
  Examples.TT.lamTm Examples.TT.emp giN0 ginNNB2
    (Examples.TT.lamTm giG1 giN1 ginNNB3
      (Examples.TT.lamTm giG2 ginN2 (ginBo ginG3) t))

/-- The actual simultaneous substitution of the three closed arguments. -/
def gsa14Args3 (n p x : Tm) : Tm :=
  pair Examples.TT.emp giG2 ginN2
    (pair Examples.TT.emp giG1 giN1 (giSgN Examples.TT.emp n) p) x

/-- The generic beta calculation is checked only over a variable body. -/
def gsa14CloseCtx : Ctx :=
  [TmS ginG3 (ginBo ginG3), TmS Examples.TT.emp giN0,
    TmS Examples.TT.emp giN0, TmS Examples.TT.emp giN0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem gsa14Close3_c : gseOK gsa14CloseCtx
    (gsa14Apply3 (gsa14Closure3 (v 0)) (v 1) (v 2) (v 3))
    (gsa14SB Examples.TT.emp ginG3 (gsa14Args3 (v 1) (v 2) (v 3)) (v 0))
    (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  unfold gseOK
  decide +kernel

/-- Three literal beta applications, including all annotations and substitutions. -/
theorem gsa14Close3 {t n p x : Tm} (ht : GinT t (TmS ginG3 (ginBo ginG3)))
    (hn : GinT n (TmS Examples.TT.emp giN0)) (hp : GinT p (TmS Examples.TT.emp giN0))
    (hx : GinT x (TmS Examples.TT.emp giN0)) :
    GinE (gsa14Apply3 (gsa14Closure3 t) n p x)
      (gsa14SB Examples.TT.emp ginG3 (gsa14Args3 n p x) t)
      (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  ginStepInst gsa14Close3_c [t, n, p, x]
    (.argsCons ht (.argsCons hn (.argsCons hp (.argsCons hx (.argsNil .teleNil)))))

/-- The outer applications of the actual closed checker, without a model. -/
theorem gsa14WholeBeta {n p x : Tm}
    (hn : GinT n (TmS Examples.TT.emp giN0)) (hp : GinT p (TmS Examples.TT.emp giN0))
    (hx : GinT x (TmS Examples.TT.emp giN0)) :
    GinE (gsa14Apply3 gskChkF n p x)
      (gsa14SB Examples.TT.emp ginG3 (gsa14Args3 n p x)
        (gskApB ginG3 (gskChkI ginG3 ginV3a ginV3b) ginV3c))
      (TmS Examples.TT.emp (ginBo Examples.TT.emp)) :=
  gsa14Close3 (gskT_apB ginT_G3 (gskT_chk ginT_G3 ginT_V3a ginT_V3b) ginT_V3c) hn hp hx

end Gat
end TreeCalculus
