/-
# Actual proof functions from syntax guards to natural-number identities

These constructors expose the proof terms used when a syntax recognizer's
Boolean guards imply equality of two numeric word actions. Their domain is
an actual Boolean identity type, and their codomain is an actual natural
identity type.

* **`gsa14NatImpIntro`**, **`gsa14NatImpApply`** introduce and apply actual
  proof functions with arbitrary open Boolean and numeric parameters.
* **`gsa14NatImpFalse`** eliminates an impossible syntax guard with `J`.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordId

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14NatImpF (g p a b : Tm) : Tm := gseArr g (gsa14Truth g p) (gseIdN g a b)

section
variable {g d s p a b p' a' b' : Tm}

theorem gsa14NatImpF_typed (hg : GinT g Con) (hp : GinT p (TmS g (ginBo g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g))) :
    GinT (gsa14NatImpF g p a b) (Ty g) :=
  gseT_arr hg (gsa14Truth_typed hg hp) (ginT_id hg (ginT_nat hg) ha hb)

theorem gsa14NatImpF_sub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (ginBo d))) (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d))) :
    GinE (tySub g d (gsa14NatImpF d p a b) s)
      (gsa14NatImpF g (gsa14SB g d s p) (gsa14SN g d s a) (gsa14SN g d s b)) (Ty g) :=
  (gseS_arrSub hg hd hs (gsa14Truth_typed hd hp) (ginT_id hd (ginT_nat hd) ha hb)).trans
    (gseCongArr hg (gsa14Truth_sub hg hd hs hp) (ginS_idSubN hg hd hs ha hb))

theorem gsa14NatImpF_cong (hg : GinT g Con) (ep : GinE p p' (TmS g (ginBo g)))
    (ea : GinE a a' (TmS g (giNatTy g))) (eb : GinE b b' (TmS g (giNatTy g))) :
    GinE (gsa14NatImpF g p a b) (gsa14NatImpF g p' a' b') (Ty g) :=
  gseCongArr hg (gsa14Truth_cong hg ep) (ginCongId hg (ginT_nat hg) ea eb)

end

/-- A concrete syntax-guard implication, retaining its actual proof term. -/
structure gsa14NatImp (g p a b : Tm) where
  guard : GinT p (TmS g (ginBo g))
  left : GinT a (TmS g (giNatTy g))
  right : GinT b (TmS g (giNatTy g))
  term : Tm
  typed : GinT term (TmS g (gsa14NatImpF g p a b))

section
variable {g p a b e : Tm}

def gsa14NatImpConvert {p' a' b' : Tm} (hg : GinT g Con) (w : gsa14NatImp g p a b)
    (hp' : GinT p' (TmS g (ginBo g))) (ha' : GinT a' (TmS g (giNatTy g)))
    (hb' : GinT b' (TmS g (giNatTy g))) (ep : GinE p p' (TmS g (ginBo g)))
    (ea : GinE a a' (TmS g (giNatTy g))) (eb : GinE b b' (TmS g (giNatTy g))) :
    gsa14NatImp g p' a' b' :=
  ⟨hp', ha', hb', w.term, ginConv hg w.typed (gsa14NatImpF_cong hg ep ea eb)⟩

def gsa14NatImpSub {d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (w : gsa14NatImp d p a b) :
    gsa14NatImp g (gsa14SB g d s p) (gsa14SN g d s a) (gsa14SN g d s b) :=
  ⟨gslT_subB hg hd hs w.guard, gslT_subN hg hd hs w.left, gslT_subN hg hd hs w.right,
    tmSub g d (gsa14NatImpF d p a b) w.term s,
    ginConv hg (ginT_tmSub hg hd (gsa14NatImpF_typed hd w.guard w.left w.right) w.typed hs)
      (gsa14NatImpF_sub hg hd hs w.guard w.left w.right)⟩

/-- Introduce a proof function by an actual lambda over the guard's truth. -/
def gsa14NatImpIntro (hg : GinT g Con) (hp : GinT p (TmS g (ginBo g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (w : gsa14NatEq (ext g (gsa14Truth g p))
      (gseWkN g (gsa14Truth g p) a) (gseWkN g (gsa14Truth g p) b)) : gsa14NatImp g p a b := by
  have hP := gsa14Truth_typed hg hp
  have hE := ginT_ext hg hP
  have hpS := ginT_p hg hP
  have hI := ginT_id hg (ginT_nat hg) ha hb
  exact ⟨hp, ha, hb, gseLamA g (gsa14Truth g p) (gseIdN g a b) w.term,
    gseT_lamA hg hP hI (ginConv hE w.typed (ginS_idSubN hE hg hpS ha hb).symm)⟩

/-- Apply the actual proof function to an actual proof of its syntax guard. -/
def gsa14NatImpApply (hg : GinT g Con) (w : gsa14NatImp g p a b)
    (he : GinT e (TmS g (gsa14Truth g p))) : gsa14NatEq g a b :=
  ⟨w.left, w.right, gseAplA g (gsa14Truth g p) (gseIdN g a b) w.term e,
    gseT_aplA hg (gsa14Truth_typed hg w.guard) (ginT_id hg (ginT_nat hg) w.left w.right) w.typed he⟩

def gsa14NatImpRefl (hg : GinT g Con) (hp : GinT p (TmS g (ginBo g)))
    (ha : GinT a (TmS g (giNatTy g))) : gsa14NatImp g p a a :=
  gsa14NatImpIntro hg hp ha ha
    (gsa14NatEqRefl (ginT_ext hg (gsa14Truth_typed hg hp)) (gseT_wkN hg (gsa14Truth_typed hg hp) ha))

/-- Eliminate a false syntax guard into the requested numeric identity. -/
def gsa14NatImpFalse (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) : gsa14NatImp g (ginFf g) a b := by
  have hp := ginT_false hg
  have hP := gsa14Truth_typed hg hp
  have hE := ginT_ext hg hP
  have haw := gseT_wkN hg hP ha
  have hbw := gseT_wkN hg hP hb
  have hH := ginConv hE (ginT_q hg hP)
    ((gsa14Truth_sub hE hg (ginT_p hg hP) hp).trans
      (gsa14Truth_cong hE (gslS_falseSub hE hg (ginT_p hg hP))))
  exact gsa14NatImpIntro hg hp ha hb ⟨haw, hbw,
    gseExN (ext g (gsa14Truth g (ginFf g))) (gseWkN g (gsa14Truth g (ginFf g)) a)
      (gseWkN g (gsa14Truth g (ginFf g)) b) (qS g (gsa14Truth g (ginFf g))),
    gseT_exN hE haw hbw hH⟩

end
end Gat
end TreeCalculus
