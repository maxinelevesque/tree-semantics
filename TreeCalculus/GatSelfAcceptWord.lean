/-
# Actual internal word-composition equations

Ordered words act by prefixing binary digits to a suffix. Their internal
representation is a natural-number endomap: unit is the identity and product
is composition. All equations here are derivable in `giPres`, including for
arbitrary open function parameters.

* **`gsa14WordMulAp`**: literal composition application computes by beta.
* **`gsa14WordUnitL`**, **`gsa14WordUnitR`**, **`gsa14WordAssoc`**: the actual
  unit and associativity equations hold at every open suffix.

Not proved here. The numeric monoid-syntax decoder, its certificate link, or
uniform internal fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordCode
import TreeCalculus.GatSelfAcceptMonoFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The empty ordered word acts as identity. -/
def gsa14WordUnit (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) (qS g (giNatTy g))
/-- The two generator actions prefix zero and one binary digits. -/
def gsa14WordX (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g)) (ginDblI (giNE g) (qS g (giNatTy g)))
def gsa14WordY (g : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g))
    (giSucc (giNE g) (ginDblI (giNE g) (qS g (giNatTy g))))

/-- Concatenation is literal function composition. -/
def gsa14WordMul (g f h : Tm) : Tm :=
  Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g))
    (gskApN (giNE g) (gsa14NSub (giNE g) g (pS g (giNatTy g)) f)
      (gskApN (giNE g) (gsa14NSub (giNE g) g (pS g (giNatTy g)) h) (qS g (giNatTy g))))

section
variable {g f h k x : Tm}

theorem gsa14WordUnit_typed (hg : GinT g Con) : GinT (gsa14WordUnit g) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (ginT_qN hg)

theorem gsa14WordX_typed (hg : GinT g Con) : GinT (gsa14WordX g) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (ginT_dbl (ginT_NE hg) (ginT_qN hg))

theorem gsa14WordY_typed (hg : GinT g Con) : GinT (gsa14WordY g) (TmS g (gskNN g)) :=
  ginT_lam hg (ginT_nat hg) (ginT_nat (ginT_NE hg))
    (ginT_succ (ginT_NE hg) (ginT_dbl (ginT_NE hg) (ginT_qN hg)))

theorem gsa14WordMul_typed (hg : GinT g Con)
    (hf : GinT f (TmS g (gskNN g))) (hh : GinT h (TmS g (gskNN g))) :
    GinT (gsa14WordMul g f h) (TmS g (gskNN g)) := by
  have hE := ginT_NE hg
  have hp := ginT_p hg (ginT_nat hg)
  have hfw := gsa14NSubT hE hg hp hf
  have hhw := gsa14NSubT hE hg hp hh
  exact ginT_lam hg (ginT_nat hg) (ginT_nat hE) (gskT_apN hE hfw (gskT_apN hE hhw (ginT_qN hg)))

theorem gsa14WordUnitAp (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordUnit g) x) x (TmS g (giNatTy g)) :=
  (ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_nat (ginT_NE hg)) (ginT_qN hg) hx)
    (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hx))).trans (ginS_qN hg hx)

end

set_option maxHeartbeats 200000 in
theorem gsa14WordSgP_c : gseOK [Con, TmS (v 0) (giNatTy (v 0))]
    (compS (v 0) (giNE (v 0)) (v 0) (giSgN (v 0) (v 1)) (pS (v 0) (giNatTy (v 0))))
    (idS (v 0)) (Sub (v 0) (v 0)) := by
  unfold gseOK
  decide +kernel

section
variable {g f h k x : Tm}

theorem gsa14WordWeakCancel (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gsa14NSub g (giNE g) (giSgN g x) (gsa14NSub (giNE g) g (pS g (giNatTy g)) f))
      f (TmS g (gskNN g)) := by
  have hE := ginT_NE hg
  have hsg := ginT_sgN hg hx
  have hp := ginT_p hg (ginT_nat hg)
  have hc := ginT_comp hg hE hg hsg hp
  have ec := ginStepInst gsa14WordSgP_c [g, x]
    (.argsCons hg (.argsCons hx (.argsNil .teleNil)))
  have es : GinE
      (gsa14NSub g g (compS g (giNE g) g (giSgN g x) (pS g (giNatTy g))) f)
      (gsa14NSub g g (idS g) f) (TmS g (gskNN g)) :=
    ginConvEq hg
      (Derivable.opCong (f := 12) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)])
        (B := TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4)))
        (σ := [g, g, gskNN g, f, compS g (giNE g) g (giSgN g x) (pS g (giNatTy g))])
        (τ := [g, g, gskNN g, f, idS g]) rfl
        (.argsEqCons (.refl hg) (.argsEqCons (.refl hg) (.argsEqCons (.refl (gskT_NN hg))
          (.argsEqCons (.refl hf) (.argsEqCons ec (.argsEqNil .teleNil)))))))
      (gskNNSub hg hg hc)
  exact (gsa14NComp2 hg hE hg hsg hp hf).trans (es.trans (gsa14TmId hg (gskT_NN hg) hf))

/-- Actual beta/substitution computation for arbitrary internal function arguments. -/
theorem gsa14WordMulAp (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hh : GinT h (TmS g (gskNN g))) (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordMul g f h) x) (gskApN g f (gskApN g h x)) (TmS g (giNatTy g)) := by
  have hE := ginT_NE hg
  have hp := ginT_p hg (ginT_nat hg)
  have hsg := ginT_sgN hg hx
  have hfw := gsa14NSubT hE hg hp hf
  have hhw := gsa14NSubT hE hg hp hh
  have hq := ginT_qN hg
  have hhq := gskT_apN hE hhw hq
  have eb := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_nat hE) (gskT_apN hE hfw hhq) hx)
    (ginNatSub hg hE hsg)
  have ei := (gsa14NAplSub hg hE hsg hhw hq).trans
    (gsa14NAplCong hg (gsa14WordWeakCancel hg hh hx) (ginS_qN hg hx)
      (ginConv hg (ginT_tmSub hg hE (ginT_nat hE) hq hsg) (ginNatSub hg hE hsg)))
  exact eb.trans ((gsa14NAplSub hg hE hsg hfw hhq).trans
    (gsa14NAplCong hg (gsa14WordWeakCancel hg hf hx) ei
      (ginConv hg (ginT_tmSub hg hE (ginT_nat hE) hhq hsg) (ginNatSub hg hE hsg))))

theorem gsa14WordUnitL (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordMul g (gsa14WordUnit g) f) x) (gskApN g f x) (TmS g (giNatTy g)) :=
  (gsa14WordMulAp hg (gsa14WordUnit_typed hg) hf hx).trans (gsa14WordUnitAp hg (gskT_apN hg hf hx))

theorem gsa14WordUnitR (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordMul g f (gsa14WordUnit g)) x) (gskApN g f x) (TmS g (giNatTy g)) :=
  (gsa14WordMulAp hg hf (gsa14WordUnit_typed hg) hx).trans
    (gsa14NAplCong hg (.refl hf) (gsa14WordUnitAp hg hx) (gskT_apN hg (gsa14WordUnit_typed hg) hx))

theorem gsa14WordAssoc (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hh : GinT h (TmS g (gskNN g))) (hk : GinT k (TmS g (gskNN g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gskApN g (gsa14WordMul g (gsa14WordMul g f h) k) x)
      (gskApN g (gsa14WordMul g f (gsa14WordMul g h k)) x) (TmS g (giNatTy g)) := by
  have hKx := gskT_apN hg hk hx
  have eL := (gsa14WordMulAp hg (gsa14WordMul_typed hg hf hh) hk hx).trans
    (gsa14WordMulAp hg hf hh hKx)
  have eR := (gsa14WordMulAp hg hf (gsa14WordMul_typed hg hh hk) hx).trans
    (gsa14NAplCong hg (.refl hf) (gsa14WordMulAp hg hh hk hx)
      (gskT_apN hg (gsa14WordMul_typed hg hh hk) hx))
  exact eL.trans eR.symm

end
end Gat
end TreeCalculus
