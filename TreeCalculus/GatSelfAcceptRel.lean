/-
# Numeric object computation as the checker's generic algebra relation

The `GskRel` instance here relates a literal term to its numeral or Boolean
value by an actual derivable equation after a typed CwF substitution. All
primitive obligations, including append and substitution on codes, are supplied
by proved computation schemas.

* **`gsa14RelCompute`**: `GskRel (gskAlgT d) (gskAlgOf gskNice) Unit` whose
  relations assert typing and derivable numeral/Boolean computation.
* **`gsa14StepCompute`**: all twenty-one branches of the actual checker step
  compute together from the primitive equations and recursive-call computation.

Not proved here. Fuel induction for the complete checker, or a uniform
internal monotonicity or soundness term.
-/
import TreeCalculus.GatSelfAcceptSubCode

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- Natural and Boolean computation relations used by the literal checker. -/
def gsa14RN (g d s t : Tm) (f : Unit → Nat) : Prop :=
  GinT t (TmS d (giNatTy d)) ∧ GinE (gsa14SN g d s t) (giNum g (f ())) (TmS g (giNatTy g))
def gsa14RB (g d s t : Tm) (f : Unit → Bool) : Prop :=
  GinT t (TmS d (ginBo d)) ∧ GinE (gsa14SB g d s t) (ginBLit g (f ())) (TmS g (ginBo g))

section
variable {g d s a b c : Tm} {i j k : Bool}

/-- Boolean conditionals compute at literal inputs, at the object level. -/
theorem gsa14CIfB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) (hc : GinT c (TmS d (ginBo d)))
    (ea : GinE (gsa14SB g d s a) (ginBLit g i) (TmS g (ginBo g)))
    (eb : GinE (gsa14SB g d s b) (ginBLit g j) (TmS g (ginBo g)))
    (ec : GinE (gsa14SB g d s c) (ginBLit g k) (TmS g (ginBo g))) :
    GinE (gsa14SB g d s (gskIfB d a b c)) (ginBLit g (cond i j k)) (TmS g (ginBo g)) := by
  have e := (gslS_ifSub hg hd hs hb hc ha).trans
    (gslCongIf hg eb ec ea (gslT_subB hg hd hs ha))
  cases i
  · exact e.trans (gslS_ifFalse hg (gseT_bLit hg j) (gseT_bLit hg k))
  · exact e.trans (gseS_ifTrueB hg (gseT_bLit hg j) (gseT_bLit hg k))

end

/-- All primitive laws instantiated with actual object computation equations. -/
def gsa14RelCompute {g d s : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GskRel (gskAlgT d) (gskAlgOf gskNice) Unit where
  RN := gsa14RN g d s
  RB := gsa14RB g d s
  eq ha hb := ⟨ginT_eq hd ha.1 hb.1, gsa14CEq hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  isZ ha := ⟨ginT_isZero hd ha.1, gsa14CIsZ hg hd hs ha.1 ha.2⟩
  l ha := ⟨gskT_L hd ha.1, gsa14CL hg hd hs ha.1 ha.2⟩
  r ha := ⟨gskT_R hd ha.1, gsa14CR hg hd hs ha.1 ha.2⟩
  pair ha hb := ⟨gskT_pair hd ha.1 hb.1, gsa14CPair hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  hd ha := ⟨ginT_hd hd ha.1, gsa14CHd hg hd hs ha.1 ha.2⟩
  tl ha := ⟨ginT_tl hd ha.1, gsa14CTl hg hd hs ha.1 ha.2⟩
  drop ha hb := ⟨ginT_drop hd ha.1 hb.1, gsa14CDrop hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  nth ha hb := ⟨ginT_nth hd ha.1 hb.1, gsa14CNth hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  odd ha := ⟨ginT_odd hd ha.1, gsa14COdd hg hd hs ha.1 ha.2⟩
  half ha := ⟨gskT_half hd ha.1, gsa14CHalf hg hd hs ha.1 ha.2⟩
  num n := ⟨ginT_num hd n, ginNumSub hg hd hs n⟩
  subS ha hb := ⟨gskT_subS hd ha.1 hb.1, gsa14SubSCompute hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  subT ha hb := ⟨gskT_subT hd ha.1 hb.1, gsa14SubTCompute hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  app ha hb := ⟨gskT_app hd ha.1 hb.1, gsa14AppCompute hg hd hs ha.1 hb.1 ha.2 hb.2⟩
  ite ha hb hc := ⟨gskT_ifB hd ha.1 hb.1 hc.1, gsa14CIfB hg hd hs ha.1 hb.1 hc.1 ha.2 hb.2 hc.2⟩
  ff := ⟨ginT_false hd, gslS_falseSub hg hd hs⟩

/-- The entire literal step computes from numeral-valued input terms. -/
theorem gsa14StepCompute {g d s p x : Tm} (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (P X : Nat) (R : Nat → Bool) (r : Tm → Tm)
    (hp : gsa14RN g d s p (fun _ => P)) (hx : gsa14RN g d s x (fun _ => X))
    (hr : ∀ {a : Tm} {fa : Unit → Nat}, gsa14RN g d s a fa →
      gsa14RB g d s (r a) (fun u => R (fa u))) :
    GinE (gsa14SB g d s (gskStepA (gskAlgT d) p r x))
      (ginBLit g (gskStepG gskNice P R X)) (TmS g (ginBo g)) :=
  (gskStepA_rel (gsa14RelCompute hg hd hs) (p := p) (x := x) (r := r)
    (fp := fun _ => P) (fx := fun _ => X) (fr := fun _ => R) hp hr hx).2

end Gat
end TreeCalculus
