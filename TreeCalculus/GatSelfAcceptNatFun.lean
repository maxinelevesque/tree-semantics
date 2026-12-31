/-
# Natural-valued function recursion: reusable object substitution equations

The code-substitution and append primitives recurse into `ℕ → ℕ`. These
are the natural-valued counterparts of the Boolean function equations already
used for the whole checker. Their variable instances are checked by `check`;
all exported equations are derivations in `giPres`.

* **`gsa14NAplSub`**: substitution commutes with application at `ℕ → ℕ`.
* **`gsa14NSubLamApp`**: a substituted natural-valued lambda, applied to an
  argument, equals substitution into its body by the actual composite map.

Not proved here. Numeric computation of the coded-substitution or append
primitives, or the complete checker numeral-computation schema.
-/
import TreeCalculus.GatSelfAcceptHalf

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Lifting along `ℕ` and then the constant function type `ℕ → ℕ`. -/
def gsa14NLL (g d s : Tm) : Tm :=
  Examples.TT.liftS (giNE g) (giNE d) (gskNN (giNE d)) (gslLN g d s)

def gsa14NCtxR : Ctx := ginSubCtx ++
  [TmS (v 1) (gskNN (v 1)), TmS (gskH (v 1)) (gskNN (gskH (v 1))), TmS (v 1) (giNatTy (v 1))]
def gsa14NCtxZ : Ctx :=
  [Con, TmS (v 0) (gskNN (v 0)), TmS (gskH (v 0)) (gskNN (gskH (v 0)))]
def gsa14NCtxS : Ctx := gsa14NCtxZ ++ [TmS (v 0) (giNatTy (v 0))]
def gsa14NCtxL : Ctx := ginSubCtx ++ [TmS (giNE (v 1)) (giNatTy (giNE (v 1)))]
def gsa14NCtxC : Ctx :=
  [Con, Con, Sub (giNE (v 0)) (v 1), TmS (v 1) (giNatTy (v 1)), TmS (v 0) (giNatTy (v 0))]
def gsa14NCtx5 : Ctx := ginSubCtx ++ [TmS (v 1) (gskNN (v 1)), TmS (v 1) (giNatTy (v 1))]
def gsa14NAplLc (g d s f u : Tm) : Tm := gsa14SN g d s (gskApN d f u)
def gsa14NAplRc (g d s f u : Tm) : Tm :=
  gskApN g (tmSub g d (gskNN d) f s) (gsa14SN g d s u)

set_option maxHeartbeats 0 in
theorem gsa14NLLT_c : check giPres (.tm ginSubCtx (gsa14NLL (v 0) (v 1) (v 2)) (Sub (gskH (v 0)) (gskH (v 1))))
    (ttTm giCfg ginSubCtx (gsa14NLL (v 0) (v 1) (v 2)) (Sub (gskH (v 0)) (gskH (v 1)))) = true := by
  decide +kernel

/-! ## Substitution steps -/

set_option maxHeartbeats 0 in
theorem gsa14NRecSub_c : check giPres
    (ginStepJ gsa14NCtxR
      (tmSub (v 0) (v 1) (gskNN (v 1)) (giRec (v 1) (gskNN (giNE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (giRec (v 0) (gskNN (giNE (v 0))) (tmSub (v 0) (v 1) (gskNN (v 1)) (v 3) (v 2))
        (tmSub (gskH (v 0)) (gskH (v 1)) (gskNN (gskH (v 1))) (v 4) (gsa14NLL (v 0) (v 1) (v 2)))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
      (TmS (v 0) (gskNN (v 0))))
    (ginStepD gsa14NCtxR
      (tmSub (v 0) (v 1) (gskNN (v 1)) (giRec (v 1) (gskNN (giNE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (giRec (v 0) (gskNN (giNE (v 0))) (tmSub (v 0) (v 1) (gskNN (v 1)) (v 3) (v 2))
        (tmSub (gskH (v 0)) (gskH (v 1)) (gskNN (gskH (v 1))) (v 4) (gsa14NLL (v 0) (v 1) (v 2)))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
      (TmS (v 0) (gskNN (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NRecZero_c : check giPres
    (ginStepJ gsa14NCtxZ (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (giZero (v 0))) (v 1)
      (TmS (v 0) (gskNN (v 0))))
    (ginStepD gsa14NCtxZ (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (giZero (v 0))) (v 1)
      (TmS (v 0) (gskNN (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NRecSucc_c : check giPres
    (ginStepJ gsa14NCtxS (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (giSucc (v 0) (v 3)))
      (tmSub (v 0) (gskH (v 0)) (gskNN (gskH (v 0))) (v 2)
        (pair (v 0) (giNE (v 0)) (gskNN (giNE (v 0))) (giSgN (v 0) (v 3))
          (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (v 3))))
      (TmS (v 0) (gskNN (v 0))))
    (ginStepD gsa14NCtxS (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (giSucc (v 0) (v 3)))
      (tmSub (v 0) (gskH (v 0)) (gskNN (gskH (v 0))) (v 2)
        (pair (v 0) (giNE (v 0)) (gskNN (giNE (v 0))) (giSgN (v 0) (v 3))
          (giRec (v 0) (gskNN (giNE (v 0))) (v 1) (v 2) (v 3))))
      (TmS (v 0) (gskNN (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NLamSub_c : check giPres
    (ginStepJ gsa14NCtxL
      (tmSub (v 0) (v 1) (gskNN (v 1)) (Examples.TT.lamTm (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3)) (v 2))
      (Examples.TT.lamTm (v 0) (giNatTy (v 0)) (giNatTy (giNE (v 0)))
        (tmSub (giNE (v 0)) (giNE (v 1)) (giNatTy (giNE (v 1))) (v 3) (gslLN (v 0) (v 1) (v 2))))
      (TmS (v 0) (gskNN (v 0))))
    (ginStepD gsa14NCtxL
      (tmSub (v 0) (v 1) (gskNN (v 1)) (Examples.TT.lamTm (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3)) (v 2))
      (Examples.TT.lamTm (v 0) (giNatTy (v 0)) (giNatTy (giNE (v 0)))
        (tmSub (giNE (v 0)) (giNE (v 1)) (giNatTy (giNE (v 1))) (v 3) (gslLN (v 0) (v 1) (v 2))))
      (TmS (v 0) (gskNN (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NComp_c : check giPres
    (ginStepJ gsa14NCtxC
      (tmSub (v 0) (giNE (v 0)) (giNatTy (giNE (v 0))) (tmSub (giNE (v 0)) (v 1) (giNatTy (v 1)) (v 3) (v 2))
        (giSgN (v 0) (v 4)))
      (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (compS (v 0) (giNE (v 0)) (v 1) (giSgN (v 0) (v 4)) (v 2)))
      (TmS (v 0) (giNatTy (v 0))))
    (ginStepD gsa14NCtxC
      (tmSub (v 0) (giNE (v 0)) (giNatTy (giNE (v 0))) (tmSub (giNE (v 0)) (v 1) (giNatTy (v 1)) (v 3) (v 2))
        (giSgN (v 0) (v 4)))
      (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (compS (v 0) (giNE (v 0)) (v 1) (giSgN (v 0) (v 4)) (v 2)))
      (TmS (v 0) (giNatTy (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NAplL_c : check giPres
    (ginStepJ gsa14NCtx5 (gsa14NAplLc (v 0) (v 1) (v 2) (v 3) (v 4))
      (gslAplLc (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3) (v 4) (v 2)) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD gsa14NCtx5 (gsa14NAplLc (v 0) (v 1) (v 2) (v 3) (v 4))
      (gslAplLc (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3) (v 4) (v 2)) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NAplR_c : check giPres
    (ginStepJ gsa14NCtx5 (gslAplRc (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3) (v 4) (v 2))
      (gsa14NAplRc (v 0) (v 1) (v 2) (v 3) (v 4)) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD gsa14NCtx5 (gslAplRc (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 3) (v 4) (v 2))
      (gsa14NAplRc (v 0) (v 1) (v 2) (v 3) (v 4)) (TmS (v 0) (giNatTy (v 0)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem gsa14NAplTy_c : check giPres
    (ginStepJ gsa14NCtx5 (gslAplTy (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 4) (v 2)) (giNatTy (v 0))
      (Ty (v 0)))
    (ginStepD gsa14NCtx5 (gslAplTy (v 0) (v 1) (giNatTy (v 1)) (giNatTy (giNE (v 1))) (v 4) (v 2)) (giNatTy (v 0))
      (Ty (v 0))) = true := by decide +kernel

section
variable {g d s f u t cz cs n X Z : Tm}

theorem gsa14NLLT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gsa14NLL g d s) (Sub (gskH g) (gskH d)) :=
  gslTyInst gsa14NLLT_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gsa14NRecSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT cz (TmS d (gskNN d))) (hcs : GinT cs (TmS (gskH d) (gskNN (gskH d))))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (gskNN d) (giRec d (gskNN (giNE d)) cz cs n) s)
      (giRec g (gskNN (giNE g)) (tmSub g d (gskNN d) cz s)
        (tmSub (gskH g) (gskH d) (gskNN (gskH d)) cs (gsa14NLL g d s)) (tmSub g d (giNatTy d) n s))
      (TmS g (gskNN g)) :=
  gslInstE gsa14NRecSub_c [g, d, s, cz, cs, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hz (.argsCons hcs (.argsCons hn
      (.argsNil .teleNil)))))))

theorem gsa14NRecZero (hg : GinT g Con) (hz : GinT cz (TmS g (gskNN g)))
    (hcs : GinT cs (TmS (gskH g) (gskNN (gskH g)))) :
    GinE (giRec g (gskNN (giNE g)) cz cs (giZero g)) cz (TmS g (gskNN g)) :=
  gslInstE gsa14NRecZero_c [g, cz, cs] (.argsCons hg (.argsCons hz (.argsCons hcs (.argsNil .teleNil))))

theorem gsa14NRecSucc (hg : GinT g Con) (hz : GinT cz (TmS g (gskNN g)))
    (hcs : GinT cs (TmS (gskH g) (gskNN (gskH g)))) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giRec g (gskNN (giNE g)) cz cs (giSucc g n))
      (tmSub g (gskH g) (gskNN (gskH g)) cs
        (pair g (giNE g) (gskNN (giNE g)) (giSgN g n) (giRec g (gskNN (giNE g)) cz cs n)))
      (TmS g (gskNN g)) :=
  gslInstE gsa14NRecSucc_c [g, cz, cs, n]
    (.argsCons hg (.argsCons hz (.argsCons hcs (.argsCons hn (.argsNil .teleNil)))))

theorem gsa14NLamSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS (giNE d) (giNatTy (giNE d)))) :
    GinE (tmSub g d (gskNN d) (Examples.TT.lamTm d (giNatTy d) (giNatTy (giNE d)) t) s)
      (Examples.TT.lamTm g (giNatTy g) (giNatTy (giNE g))
        (tmSub (giNE g) (giNE d) (giNatTy (giNE d)) t (gslLN g d s)))
      (TmS g (gskNN g)) :=
  gslInstE gsa14NLamSub_c [g, d, s, t]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons ht (.argsNil .teleNil)))))

theorem gsa14NComp (hX : GinT X Con) (hZ : GinT Z Con) (hs : GinT s (Sub (giNE X) Z))
    (ht : GinT t (TmS Z (giNatTy Z))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (tmSub X (giNE X) (giNatTy (giNE X)) (tmSub (giNE X) Z (giNatTy Z) t s) (giSgN X u))
      (tmSub X Z (giNatTy Z) t (compS X (giNE X) Z (giSgN X u) s)) (TmS X (giNatTy X)) :=
  gslInstE gsa14NComp_c [X, Z, s, t, u]
    (.argsCons hX (.argsCons hZ (.argsCons hs (.argsCons ht (.argsCons hu (.argsNil .teleNil))))))

theorem gsa14NAplL (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gsa14NAplLc g d s f u) (gslAplLc g d (giNatTy d) (giNatTy (giNE d)) f u s) (TmS g (giNatTy g)) :=
  gslInstE gsa14NAplL_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem gsa14NAplR (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslAplRc g d (giNatTy d) (giNatTy (giNE d)) f u s) (gsa14NAplRc g d s f u) (TmS g (giNatTy g)) :=
  gslInstE gsa14NAplR_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem gsa14NAplTy (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslAplTy g d (giNatTy d) (giNatTy (giNE d)) u s) (giNatTy g) (Ty g) :=
  gslInstE gsa14NAplTy_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

/-- Application at the actual closed natural-valued function type. -/
theorem gsa14NAplSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (gskNN d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gsa14SN g d s (gskApN d f u))
      (gskApN g (tmSub g d (gskNN d) f s) (gsa14SN g d s u)) (TmS g (giNatTy g)) :=
  (gsa14NAplL hg hd hs hf hu).trans
    ((ginConvEq hg (gslAplSub hg hd (ginT_nat hd) (ginT_nat (ginT_NE hd)) hf hu hs)
      (gsa14NAplTy hg hd hs hf hu)).trans (gsa14NAplR hg hd hs hf hu))

/-- Congruence of application at the fixed natural-valued function type. -/
theorem gsa14NAplCong {f' u' : Tm} (hg : GinT g Con)
    (ef : GinE f f' (TmS g (gskNN g))) (eu : GinE u u' (TmS g (giNatTy g)))
    (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApN g f u) (gskApN g f' u') (TmS g (giNatTy g)) :=
  ginConvEq hg
    (Derivable.opCong (f := 37)
      (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
      (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4))))
      (σ := [g, giNatTy g, giNatTy (giNE g), f, u]) (τ := [g, giNatTy g, giNatTy (giNE g), f', u']) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_nat (ginT_NE hg)))
        (.argsEqCons ef (.argsEqCons eu (.argsEqNil .teleNil)))))))
    (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hu))

/-- Beta for a substituted literal natural-valued lambda. -/
theorem gsa14NSubLamApp (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS (giNE d) (giNatTy (giNE d)))) (hu : GinT u (TmS g (giNatTy g))) :
    GinE (gskApN g (tmSub g d (gskNN d)
      (Examples.TT.lamTm d (giNatTy d) (giNatTy (giNE d)) t) s) u)
      (gsa14SN g (giNE d) (compS g (giNE g) (giNE d) (giSgN g u) (gslLN g d s)) t)
      (TmS g (giNatTy g)) := by
  have hgN := ginT_NE hg
  have hdN := ginT_NE hd
  have hρ := gslT_LN hg hd hs
  have ht' := gslT_subN hgN hdN hρ ht
  have e1 := gsa14NAplCong hg (gsa14NLamSub hg hd hs ht) (.refl hu) hu
  have e2 := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_nat hgN) ht' hu)
    (ginNatSub hg hgN (ginT_sgN hg hu))
  exact e1.trans (e2.trans (gsa14NComp hg hdN hρ ht hu))

end
end Gat
end TreeCalculus
