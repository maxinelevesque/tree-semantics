/-
# Actual primitive relation and typing of the finite equation dispatch

Recursive proof recognition and fixed-budget term recognition are explicit
parameters of the source relation. No property of an interpretation is
used to justify source congruence.

* **`gsa14FragRule_rel`**, **`gsa14FragRule_typed`**: actual primitive
  relation preservation and typing of the five-tag equation dispatch.

Not proved here. The completed uniform numeric certificate induction or
arbitrary-code grammar inversion.
-/
import TreeCalculus.GatSelfAcceptFragRuleSub

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

theorem gsa14FragRule_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {termOK r : G.N → G.B} {ft fr : X → C.N → C.B} {a b dt dp : G.N} {fa fb fdt fdp : X → C.N}
    (ht : ∀ {x fx}, R.RN x fx → R.RB (termOK x) (fun u => ft u (fx u)))
    (hr : ∀ {x fx}, R.RN x fx → R.RB (r x) (fun u => fr u (fx u)))
    (ha : R.RN a fa) (hb : R.RN b fb) (hdt : R.RN dt fdt) (hdp : R.RN dp fdp) :
    R.RB (gsa14FragRule G termOK r a b dt dp)
      (fun u => gsa14FragRule C (ft u) (fr u) (fa u) (fb u) (fdt u) (fdp u)) := by
  simp only [gsa14FragRule, gsa14FragMul, gsa14FragAx, gsa14FragAssoc,
    gsa14FragUnitL, gsa14FragUnitR, gsa14FragBinary, gsa14FragUnit,
    gsa14FragLeft, gsa14FragRight, gsa14FragArgs, gsa14FragProblem, gskJTmEq,
    gsa14FragAnds, gskAnd, gskNand, gskF2, gskT2]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.half | apply R.pair
    | apply R.l | apply R.r | apply R.hd | apply R.tl | apply R.isZ | apply R.num | exact R.ff | apply ht | apply hr)

theorem gsa14FragRule_typed {g n m a b dt dp : Tm} (hg : GinT g Con)
    (hn : GinT n (TmS g (giNatTy g))) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hdt : GinT dt (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g))) :
    GinT (gsa14FragRule (gskAlgT g) (gsa14MonTOKI g m) (gsa14FragValidI g n m) a b dt dp) (TmS g (ginBo g)) :=
  gsa14FragRule_rel (gskRelT g hg) (ft := fun _ _ => false) (fr := fun _ _ => false)
    (fa := fun _ => (gskAlgOf gskNice).num 0) (fb := fun _ => (gskAlgOf gskNice).num 0)
    (fdt := fun _ => (gskAlgOf gskNice).num 0) (fdp := fun _ => (gskAlgOf gskNice).num 0)
    (fun hx => gsa14MonTOK_typed hg hm hx) (fun hx => gsa14FragValid_typed hg hn hm hx) ha hb hdt hdp

end Gat
end TreeCalculus
