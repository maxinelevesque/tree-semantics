/-
# Object computation through the empty branch of the literal checker

All equalities in this module are derivations of `giPres`. Substitution is
pushed only through the reached conditional; unused branches retain their
actual syntax and their typing derivations.

* **`gsa14StepEmptySub`**: after any typed substitution sending the problem
  code to zero, the complete 21-way checker step is derivably true.

Not proved here. Positive-fuel closed checker acceptance, a general numeral
computation schema, uniform internal fuel monotonicity, or fragment soundness.
-/
import TreeCalculus.GatSelfKernelInt2
import TreeCalculus.GatSelfKernelInt2Branch
import TreeCalculus.GatSelfAcceptBase

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The dispatch suffix after tag zero, retaining all twenty other branches. -/
def gsa14DispatchTail (G : GskAlg) (p : G.N) (r : G.N → G.B) (jt jp dt dp : G.N) : G.B :=
  G.ite (G.eq dt (G.num 1)) (gskB1 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 2)) (gskB2 G p r jt jp dp) <| G.ite (G.eq dt (G.num 3)) (gskB3 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 4)) (gskB4 G p r jt jp dp) <| G.ite (G.eq dt (G.num 5)) (gskB5 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 6)) (gskB6 G r jt jp dp) <| G.ite (G.eq dt (G.num 7)) (gskB7 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 8)) (gskB8 G r jt jp dp) <| G.ite (G.eq dt (G.num 9)) (gskB9 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 10)) (gskB10 G p r jt jp dp) <| G.ite (G.eq dt (G.num 11)) (gskB11 G p r jt jp dp) <|
  G.ite (G.eq dt (G.num 12)) (gskB12 G r jt jp dp) <| G.ite (G.eq dt (G.num 13)) (gskB13 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 14)) (gskB14 G r jt jp dp) <| G.ite (G.eq dt (G.num 15)) (gskB15 G p r jt jp dp) <|
  G.ite (G.eq dt (G.num 16)) (gskB16 G p r jt jp dp) <| G.ite (G.eq dt (G.num 17)) (gskB17 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 18)) (gskB18 G r jt jp dp) <| G.ite (G.eq dt (G.num 19)) (gskB19 G r jt jp dp) <|
  G.ite (G.eq dt (G.num 20)) (gskB20 G r jt jp dp) G.ff

section
variable {g d s a p x jt jp dt dp ct cf b : Tm} {r : Tm → Tm}

/-- The untouched suffix is typed by the same primitive algebra relation. -/
theorem gsa14TailT (hd : GinT d Con) (hp : GinT p (TmS d (giNatTy d)))
    (hr : ∀ {a}, GinT a (TmS d (giNatTy d)) → GinT (r a) (TmS d (ginBo d)))
    (hjt : GinT jt (TmS d (giNatTy d))) (hjp : GinT jp (TmS d (giNatTy d)))
    (hdt : GinT dt (TmS d (giNatTy d))) (hdp : GinT dp (TmS d (giNatTy d))) :
    GinT (gsa14DispatchTail (gskAlgT d) p r jt jp dt dp) (TmS d (ginBo d)) := by
  simp only [gsa14DispatchTail, gskB1, gskB2, gskB3, gskB4, gskB5, gskB6,
    gskB7, gskB8, gskB9, gskB10, gskB11, gskB12, gskB13, gskB14, gskB15,
    gskB16, gskB17, gskB18, gskB19, gskB20, gskAnd, gskNand, gskF2, gskT2,
    gskF3, gskT3, gskF4, gskT4, gskJTele, gskJSort, gskJTm, gskJTmEq,
    gskJSortEq, gskJArgs, gskJArgsEq]
  repeat' (first
    | assumption
    | apply gskT_ifB hd | apply ginT_eq hd | apply ginT_isZero hd
    | apply gskT_L hd | apply gskT_R hd | apply gskT_pair hd
    | apply ginT_hd hd | apply ginT_tl hd | apply ginT_drop hd | apply ginT_nth hd
    | apply ginT_odd hd | apply gskT_half hd | apply ginT_num hd
    | apply gskT_subS hd | apply gskT_subT hd | apply gskT_app hd | apply gskT_subLc hd
    | exact ginT_false hd | apply hr | apply ginT_pred hd | apply ginT_succ hd
    | exact ginT_zero hd | apply ginT_dbl hd | apply ginT_add hd)

/-- Substitution commutes with either projection of numeric unpairing. -/
theorem gsa14LSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) :
    GinE (gsa14SN g d s (gskLI d a)) (gskLI g (gsa14SN g d s a)) (TmS g (giNatTy g)) :=
  (gseFstSubST hg hd hs (ginT_unpair hd ha)).trans
    (gseCongFst hg (gseUnpairSub hg hd hs ha))

theorem gsa14RSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) :
    GinE (gsa14SN g d s (gskRI d a)) (gskRI g (gsa14SN g d s a)) (TmS g (giNatTy g)) :=
  (gseSndSubST hg hd hs (ginT_unpair hd ha)).trans
    (gseCongSnd hg (ginConv hg (ginT_tmSub hg hd (ginT_ST hd) (ginT_unpair hd ha) hs)
      (ginSTSub hg hd hs)) (gseUnpairSub hg hd hs ha))

theorem gsa14LZero (hg : GinT g Con) :
    GinE (gskLI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
  (gseCongFst hg (gseUnpairZ hg)).trans (gseS_fstPrST hg (ginT_zero hg) (ginT_zero hg))

theorem gsa14RZero (hg : GinT g Con) :
    GinE (gskRI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
  (gseCongSnd hg (ginT_unpair hg (ginT_zero hg)) (gseUnpairZ hg)).trans
    (gseS_sndPrST hg (ginT_zero hg) (ginT_zero hg))

theorem gsa14LSubZero (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (e : GinE (gsa14SN g d s a) (giZero g) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskLI d a)) (giZero g) (TmS g (giNatTy g)) :=
  (gsa14LSub hg hd hs ha).trans
    ((gseCongFst hg (gseCongUnpair hg (gslT_subN hg hd hs ha) e)).trans (gsa14LZero hg))

theorem gsa14RSubZero (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (e : GinE (gsa14SN g d s a) (giZero g) (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gskRI d a)) (giZero g) (TmS g (giNatTy g)) :=
  (gsa14RSub hg hd hs ha).trans
    ((gseCongSnd hg (ginT_unpair hg (gslT_subN hg hd hs ha))
      (gseCongUnpair hg (gslT_subN hg hd hs ha) e)).trans (gsa14RZero hg))

/-- A reached true conditional can discard its typed unused branch. -/
theorem gsa14IfSubTrue (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hct : GinT ct (TmS d (ginBo d))) (hcf : GinT cf (TmS d (ginBo d)))
    (hb : GinT b (TmS d (ginBo d))) (eb : GinE (gsa14SB g d s b) (ginTt g) (TmS g (ginBo g))) :
    GinE (gsa14SB g d s (gskIfB d b ct cf)) (gsa14SB g d s ct) (TmS g (ginBo g)) :=
  (gslS_ifSub hg hd hs hct hcf hb).trans
    ((gslCongIf hg (.refl (gslT_subB hg hd hs hct)) (.refl (gslT_subB hg hd hs hcf)) eb
      (gslT_subB hg hd hs hb)).trans
      (gseS_ifTrueB hg (gslT_subB hg hd hs hct) (gslT_subB hg hd hs hcf)))

theorem gsa14EqSubZero (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (ea : GinE (gsa14SN g d s a) (giZero g) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (ginEqI d a (giZero d))) (ginTt g) (TmS g (ginBo g)) :=
  (gslEqSub hg hd hs ha (ginT_zero hd)).trans
    ((gslCongEq hg (gslT_subN hg hd hs ha) (gslT_subN hg hd hs (ginT_zero hd)) ea
      (ginZeroSub hg hd hs)).trans (gslEqZero hg))

/-- The complete step accepts problem zero even under a nontrivial substitution. -/
theorem gsa14StepEmptySub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (giNatTy d)))
    (hr : ∀ {a}, GinT a (TmS d (giNatTy d)) → GinT (r a) (TmS d (ginBo d)))
    (hx : GinT x (TmS d (giNatTy d)))
    (ex : GinE (gsa14SN g d s x) (giZero g) (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gskStepA (gskAlgT d) p r x)) (ginTt g) (TmS g (ginBo g)) := by
  have hL := gskT_L hd hx
  have hR := gskT_R hd hx
  have hLL := gskT_L hd hL
  have hRL := gskT_R hd hL
  have hLR := gskT_L hd hR
  have hRR := gskT_R hd hR
  have eL := gsa14LSubZero hg hd hs hx ex
  have eR := gsa14RSubZero hg hd hs hx ex
  have eLL := gsa14LSubZero hg hd hs hL eL
  have eRL := gsa14RSubZero hg hd hs hL eL
  have eLR := gsa14LSubZero hg hd hs hR eR
  have hZ := ginT_isZero hd (gskT_R hd hRL)
  have hE := ginT_eq hd hLL (ginT_zero hd)
  have hB : GinT (gskB0 (gskAlgT d) (gskLI d (gskLI d x)) (gskRI d (gskLI d x)))
      (TmS d (ginBo d)) := gskT_ifB hd hE hZ (ginT_false hd)
  have eD := gsa14IfSubTrue hg hd hs hB (gsa14TailT hd hp hr hLL hRL hLR hRR)
    (ginT_eq hd hLR (ginT_zero hd)) (gsa14EqSubZero hg hd hs hLR eLR)
  have eB := gsa14IfSubTrue hg hd hs hZ (ginT_false hd) hE (gsa14EqSubZero hg hd hs hLL eLL)
  have eZ := (gslS_isZeroSub hg hd hs (gskT_R hd hRL)).trans
    ((gslCongIsZero hg (gslT_subN hg hd hs (gskT_R hd hRL))
      (gsa14RSubZero hg hd hs hRL eRL)).trans (gslS_isZeroZero hg))
  exact eD.trans (eB.trans eZ)

end

end Gat
end TreeCalculus
