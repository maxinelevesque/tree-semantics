/-
# Actual primitive naturality of the restricted original-code parser views

Unit and binary views inspect only parity, original operation indices and
list arity. Child selectors inspect the original argument-code layout.

* **`gsa14FragUnitSub`**, **`gsa14FragBinarySub`**: actual open substitution
  equations for the syntactic views.
* **`gsa14FragLeftSub`**, **`gsa14FragRightSub`**: actual open substitution
  equations for the two original syntax-code child selectors.

Not proved here. Numeric fragment certificate soundness or arbitrary-code
grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragSyntax

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

theorem gsa14FragUnit_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {t : G.N} {ft : X → C.N} (ht : R.RN t ft) :
    R.RB (gsa14FragUnit G t) (fun x => gsa14FragUnit C (ft x)) := by
  simp only [gsa14FragUnit, gsa14FragArgs, gsa14FragAnds, gskAnd]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.l
    | apply R.r | apply R.half | apply R.isZ | apply R.num | exact R.ff)

theorem gsa14FragBinary_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {t : G.N} {ft : X → C.N} (ht : R.RN t ft) :
    R.RB (gsa14FragBinary G t) (fun x => gsa14FragBinary C (ft x)) := by
  simp only [gsa14FragBinary, gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.l
    | apply R.r | apply R.half | apply R.isZ | apply R.tl | apply R.num | exact R.ff)

theorem gsa14FragLeft_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {t : G.N} {ft : X → C.N} (ht : R.RN t ft) :
    R.RN (gsa14FragLeft G t) (fun x => gsa14FragLeft C (ft x)) := R.hd (R.r (R.half ht))
theorem gsa14FragRight_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {t : G.N} {ft : X → C.N} (ht : R.RN t ft) :
    R.RN (gsa14FragRight G t) (fun x => gsa14FragRight C (ft x)) := R.hd (R.tl (R.r (R.half ht)))

section
variable {g d s t t' : Tm}

theorem gsa14FragUnit_typed (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gsa14FragUnit (gskAlgT g) t) (TmS g (ginBo g)) :=
  gsa14FragUnit_rel (gskRelT g hg) (ft := fun _ => (gskAlgOf gskNice).num 0) ht
theorem gsa14FragBinary_typed (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gsa14FragBinary (gskAlgT g) t) (TmS g (ginBo g)) :=
  gsa14FragBinary_rel (gskRelT g hg) (ft := fun _ => (gskAlgOf gskNice).num 0) ht
theorem gsa14FragLeft_typed (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gsa14FragLeft (gskAlgT g) t) (TmS g (giNatTy g)) :=
  ginT_hd hg (gskT_R hg (gskT_half hg ht))
theorem gsa14FragRight_typed (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gsa14FragRight (gskAlgT g) t) (TmS g (giNatTy g)) :=
  ginT_hd hg (ginT_tl hg (gskT_R hg (gskT_half hg ht)))

theorem gsa14FragUnitSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (giNatTy d))) (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14FragUnit (gskAlgT d) t)) (gsa14FragUnit (gskAlgT g) t') (TmS g (ginBo g)) :=
  (gsa14FragUnit_rel (gsa14RelOpen hg hd hs) (ft := fun _ => t') ⟨ht, et⟩).2
theorem gsa14FragBinarySub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (giNatTy d))) (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SB g d s (gsa14FragBinary (gskAlgT d) t)) (gsa14FragBinary (gskAlgT g) t') (TmS g (ginBo g)) :=
  (gsa14FragBinary_rel (gsa14RelOpen hg hd hs) (ft := fun _ => t') ⟨ht, et⟩).2
theorem gsa14FragLeftSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (giNatTy d))) (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14FragLeft (gskAlgT d) t)) (gsa14FragLeft (gskAlgT g) t') (TmS g (giNatTy g)) :=
  (gsa14FragLeft_rel (gsa14RelOpen hg hd hs) (ft := fun _ => t') ⟨ht, et⟩).2
theorem gsa14FragRightSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS d (giNatTy d))) (et : GinE (gsa14SN g d s t) t' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14FragRight (gskAlgT d) t)) (gsa14FragRight (gskAlgT g) t') (TmS g (giNatTy g)) :=
  (gsa14FragRight_rel (gsa14RelOpen hg hd hs) (ft := fun _ => t') ⟨ht, et⟩).2

end
end Gat
end TreeCalculus
