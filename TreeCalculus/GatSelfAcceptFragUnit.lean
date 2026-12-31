/-
# Actual fixed-budget actions of original numeric unit axioms

Only the original syntactic unit-axiom views and the outer term recognizer
are premises. Equalities of original child codes are reflected internally
and mapped by the actual decoder with `J`.

* **`gsa14FragUnitLAction`**, **`gsa14FragUnitRAction`**: actual decoder
  action identities for the original monoid axiom indices three and four.

Not proved here. The numeric certificate induction or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptWordAction
import TreeCalculus.GatSelfAcceptWordAllLogic

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g m a b σ z : Tm}

def gsa14FragUnitLGuards (g a b σ : Tm) : List Tm :=
  [gsa14FragBinary (gskAlgT g) a, gsa14FragUnit (gskAlgT g) (gsa14FragLeft (gskAlgT g) a),
    ginEqI g (gsa14FragRight (gskAlgT g) a) b, ginEqI g (ginHdI g σ) b, giIsZeroI g (ginTlI g σ),
    gskNand (gskAlgT g) (giIsZeroI g σ) (ginEqI g (giNum g 0) (giNum g 0))]

theorem gsa14FragUnitLGuards_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hσ : GinT σ (TmS g (giNatTy g))) :
    ∀ q, q ∈ gsa14FragUnitLGuards g a b σ → GinT q (TmS g (ginBo g)) := by
  intro q hq
  simp only [gsa14FragUnitLGuards] at hq
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg ha
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragUnit_typed hg (gsa14FragLeft_typed hg ha)
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (gsa14FragRight_typed hg ha) hb
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (ginT_hd hg hσ) hb
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_isZero hg (ginT_tl hg hσ)
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gskT_ifB hg (ginT_isZero hg hσ) (ginT_false hg) (ginT_eq hg (ginT_num hg 0) (ginT_num hg 0))
  exact False.elim (List.not_mem_nil hq)

def gsa14FragUnitRGuards (g a b σ : Tm) : List Tm :=
  [gsa14FragBinary (gskAlgT g) a, gsa14FragUnit (gskAlgT g) (gsa14FragRight (gskAlgT g) a),
    ginEqI g (gsa14FragLeft (gskAlgT g) a) b, ginEqI g (ginHdI g σ) b, giIsZeroI g (ginTlI g σ),
    gskNand (gskAlgT g) (giIsZeroI g σ) (ginEqI g (giNum g 0) (giNum g 0))]

theorem gsa14FragUnitRGuards_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hσ : GinT σ (TmS g (giNatTy g))) :
    ∀ q, q ∈ gsa14FragUnitRGuards g a b σ → GinT q (TmS g (ginBo g)) := by
  intro q hq
  simp only [gsa14FragUnitRGuards] at hq
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragBinary_typed hg ha
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gsa14FragUnit_typed hg (gsa14FragRight_typed hg ha)
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (gsa14FragLeft_typed hg ha) hb
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_eq hg (ginT_hd hg hσ) hb
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact ginT_isZero hg (ginT_tl hg hσ)
  rcases List.mem_cons.mp hq with h | hq
  · subst q; exact gskT_ifB hg (ginT_isZero hg hσ) (ginT_false hg) (ginT_eq hg (ginT_num hg 0) (ginT_num hg 0))
  exact False.elim (List.not_mem_nil hq)

def gsa14FragUnitLAction (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pT : gsa14BoolProof g (gsa14MonTOKI g m a))
    (pV : gsa14BoolProof g (gsa14FragUnitL (gskAlgT g) a b σ)) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hL := gsa14FragLeft_typed hg ha
  have hR := gsa14FragRight_typed hg ha
  let pBin := gsa14FragAndsNth hg (gsa14FragUnitLGuards g a b σ) (gsa14FragUnitLGuards_typed hg ha hb hσ) 0 pV
  let pUnit := gsa14FragAndsNth hg (gsa14FragUnitLGuards g a b σ) (gsa14FragUnitLGuards_typed hg ha hb hσ) 1 pV
  let pEq := gsa14FragAndsNth hg (gsa14FragUnitLGuards g a b σ) (gsa14FragUnitLGuards_typed hg ha hb hσ) 2 pV
  let eCode := gsa14NatEqReflect hg hR hb pEq.typed
  let eBin := gsa14WordBinaryAction hg hm ha hz pT pBin
  let eUnit := gsa14WordUnitAction hg hm hL (gsa14WordDec_typed hg hm hR hz) pUnit
  exact gsa14NatEqTrans hg eBin (gsa14NatEqTrans hg eUnit (gsa14WordDecFirst hg hm hz eCode))

def gsa14FragUnitRAction (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (pT : gsa14BoolProof g (gsa14MonTOKI g m a))
    (pV : gsa14BoolProof g (gsa14FragUnitR (gskAlgT g) a b σ)) :
    gsa14NatEq g (gsa14WordDecI g m a z) (gsa14WordDecI g m b z) := by
  have hL := gsa14FragLeft_typed hg ha
  have hR := gsa14FragRight_typed hg ha
  let pBin := gsa14FragAndsNth hg (gsa14FragUnitRGuards g a b σ) (gsa14FragUnitRGuards_typed hg ha hb hσ) 0 pV
  let pUnit := gsa14FragAndsNth hg (gsa14FragUnitRGuards g a b σ) (gsa14FragUnitRGuards_typed hg ha hb hσ) 1 pV
  let pEq := gsa14FragAndsNth hg (gsa14FragUnitRGuards g a b σ) (gsa14FragUnitRGuards_typed hg ha hb hσ) 2 pV
  let eCode := gsa14NatEqReflect hg hL hb pEq.typed
  let eBin := gsa14WordBinaryAction hg hm ha hz pT pBin
  let eUnit := gsa14WordUnitAction hg hm hR hz pUnit
  let eSuffix := gsa14WordDecSecond hg hm hL eUnit
  exact gsa14NatEqTrans hg eBin (gsa14NatEqTrans hg eSuffix (gsa14WordDecFirst hg hm hz eCode))

end
end Gat
end TreeCalculus
