/-
# Actual original-judgement field substitution

The two endpoint selectors read the original numeric `tmEq` judgement
inside the original problem pair. Their naturality is proved through the
same primitive source relation as the full checker.

* **`gsa14FragEqLeftSub`**, **`gsa14FragEqRightSub`**: actual open
  substitution equations of the original judgement's endpoint selectors.

Not proved here. A judgemental Cantor-pair projection equation, uniform
numeric fragment certificate soundness, or arbitrary-code inversion.
-/
import TreeCalculus.GatSelfAcceptFragOpen

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14FragEqLeft (G : GskAlg) (x : G.N) : G.N := gskF2 G (G.r (G.l x))
def gsa14FragEqRight (G : GskAlg) (x : G.N) : G.N := gskF3 G (G.r (G.l x))

theorem gsa14FragEqLeft_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {x : G.N} {fx : X → C.N} (hx : R.RN x fx) :
    R.RN (gsa14FragEqLeft G x) (fun u => gsa14FragEqLeft C (fx u)) := R.l (R.r (R.r (R.l hx)))
theorem gsa14FragEqRight_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {x : G.N} {fx : X → C.N} (hx : R.RN x fx) :
    R.RN (gsa14FragEqRight G x) (fun u => gsa14FragEqRight C (fx u)) := R.l (R.r (R.r (R.r (R.l hx))))

section
variable {g d s x x' : Tm}

theorem gsa14FragEqLeft_typed (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinT (gsa14FragEqLeft (gskAlgT g) x) (TmS g (giNatTy g)) :=
  gskT_L hg (gskT_R hg (gskT_R hg (gskT_L hg hx)))
theorem gsa14FragEqRight_typed (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinT (gsa14FragEqRight (gskAlgT g) x) (TmS g (giNatTy g)) :=
  gskT_L hg (gskT_R hg (gskT_R hg (gskT_R hg (gskT_L hg hx))))

theorem gsa14FragEqLeftSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14FragEqLeft (gskAlgT d) x))
      (gsa14FragEqLeft (gskAlgT g) x') (TmS g (giNatTy g)) :=
  (gsa14FragEqLeft_rel (gsa14RelOpen hg hd hs) (fx := fun _ => x') ⟨hx, ex⟩).2

theorem gsa14FragEqRightSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (ex : GinE (gsa14SN g d s x) x' (TmS g (giNatTy g))) :
    GinE (gsa14SN g d s (gsa14FragEqRight (gskAlgT d) x))
      (gsa14FragEqRight (gskAlgT g) x') (TmS g (giNatTy g)) :=
  (gsa14FragEqRight_rel (gsa14RelOpen hg hd hs) (fx := fun _ => x') ⟨hx, ex⟩).2

end
end Gat
end TreeCalculus
