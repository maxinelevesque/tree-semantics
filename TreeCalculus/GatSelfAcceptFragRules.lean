/-
# Actual substitution relations for the restricted original rule views

These finite source relations retain the original pair/list layout and
transport recursive proof recognition and term recognition explicitly.

* **`gsa14FragUnitL_rel`**, **`gsa14FragUnitR_rel`**,
  **`gsa14FragAssoc_rel`**, **`gsa14FragMul_rel`**: original numeric rule
  views preserve the actual primitive relation.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragViews

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

theorem gsa14FragUnitL_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {a b σ : G.N} {fa fb fσ : X → C.N} (ha : R.RN a fa) (hb : R.RN b fb) (hσ : R.RN σ fσ) :
    R.RB (gsa14FragUnitL G a b σ) (fun u => gsa14FragUnitL C (fa u) (fb u) (fσ u)) := by
  simp only [gsa14FragUnitL, gsa14FragUnit, gsa14FragBinary, gsa14FragLeft, gsa14FragRight,
    gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.half
    | apply R.l | apply R.r | apply R.hd | apply R.tl | apply R.isZ | apply R.num | exact R.ff)

theorem gsa14FragUnitR_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {a b σ : G.N} {fa fb fσ : X → C.N} (ha : R.RN a fa) (hb : R.RN b fb) (hσ : R.RN σ fσ) :
    R.RB (gsa14FragUnitR G a b σ) (fun u => gsa14FragUnitR C (fa u) (fb u) (fσ u)) := by
  simp only [gsa14FragUnitR, gsa14FragUnit, gsa14FragBinary, gsa14FragLeft, gsa14FragRight,
    gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.half
    | apply R.l | apply R.r | apply R.hd | apply R.tl | apply R.isZ | apply R.num | exact R.ff)

theorem gsa14FragAssoc_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {termOK : G.N → G.B} {ft : X → C.N → C.B} {a b σ : G.N} {fa fb fσ : X → C.N}
    (ht : ∀ {x fx}, R.RN x fx → R.RB (termOK x) (fun u => ft u (fx u)))
    (ha : R.RN a fa) (hb : R.RN b fb) (hσ : R.RN σ fσ) :
    R.RB (gsa14FragAssoc G termOK a b σ) (fun u => gsa14FragAssoc C (ft u) (fa u) (fb u) (fσ u)) := by
  simp only [gsa14FragAssoc, gsa14FragBinary, gsa14FragLeft, gsa14FragRight,
    gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.half
    | apply R.l | apply R.r | apply R.hd | apply R.tl | apply R.isZ | apply R.num | exact R.ff | apply ht)

theorem gsa14FragMul_rel {G C : GskAlg} {X : Type} (R : GskRel G C X)
    {r : G.N → G.B} {fr : X → C.N → C.B} {a b dp : G.N} {fa fb fd : X → C.N}
    (hr : ∀ {x fx}, R.RN x fx → R.RB (r x) (fun u => fr u (fx u)))
    (ha : R.RN a fa) (hb : R.RN b fb) (hd : R.RN dp fd) :
    R.RB (gsa14FragMul G r a b dp) (fun u => gsa14FragMul C (fr u) (fa u) (fb u) (fd u)) := by
  simp only [gsa14FragMul, gsa14FragBinary, gsa14FragProblem, gskJTmEq, gsa14FragLeft,
    gsa14FragRight, gsa14FragArgs, gsa14FragAnds, gskAnd, gskNand]
  repeat' (first
    | assumption | apply R.ite | apply R.eq | apply R.odd | apply R.half | apply R.pair
    | apply R.l | apply R.r | apply R.hd | apply R.tl | apply R.isZ | apply R.num | exact R.ff | apply hr)

end Gat
end TreeCalculus
