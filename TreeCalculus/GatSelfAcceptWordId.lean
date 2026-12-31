/-
# Actual identity proof terms for the numeric word argument

The records below retain an explicit term and its derivation, rather than
merely asserting an equality in an interpretation. Application congruence
is built with the actual identity eliminator `J`.

* **`gsa14NatEqAp`**: an actual identity proof can be mapped by an arbitrary
  open internal natural-number endomap.
* **`gsa14NatEqPairL`**, **`gsa14NatEqPairR`**: the two projections of the
  actual Cantor pair have internal identity proofs, with no judgemental
  projection equation assumed.

Not proved here. Uniform internal decoder stability or numeric fragment
soundness; these identity combinators are prerequisites for those terms.
-/
import TreeCalculus.GatSelfAcceptWord
import TreeCalculus.GatSelfDecPair

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- An explicit internal identity proof, with its actual term and typing. -/
structure gsa14NatEq (g a b : Tm) where
  left : GinT a (TmS g (giNatTy g))
  right : GinT b (TmS g (giNatTy g))
  term : Tm
  typed : GinT term (TmS g (gseIdN g a b))

section
variable {g a b c f x : Tm}

def gsa14NatEqRefl (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) : gsa14NatEq g a a :=
  ⟨ha, ha, giRefl g (giNatTy g) a, ginT_refl hg (ginT_nat hg) ha⟩

def gsa14NatEqOf (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (e : GinE a b (TmS g (giNatTy g))) : gsa14NatEq g a b :=
  ⟨ha, hb, giRefl g (giNatTy g) a,
    ginConv hg (ginT_refl hg (ginT_nat hg) ha) (ginCongId hg (ginT_nat hg) (.refl ha) e)⟩

def gsa14NatEqTrans (hg : GinT g Con) (e : gsa14NatEq g a b) (h : gsa14NatEq g b c) : gsa14NatEq g a c :=
  ⟨e.left, h.right, gseTrnN g a b c e.term h.term,
    gseT_trnN hg e.left e.right h.right e.typed h.typed⟩

def gsa14NatEqSymm (hg : GinT g Con) (e : gsa14NatEq g a b) : gsa14NatEq g b a := by
  have hq := ginT_qN hg
  have h0 := ginConv hg (ginT_refl hg (ginT_nat hg) e.left)
    (ginCongId hg (ginT_nat hg) (ginS_qN hg e.left).symm (.refl e.left))
  exact ⟨e.right, e.left, gseTrL g (giNatTy g) a a (qS g (giNatTy g))
    (giRefl g (giNatTy g) a) b e.term,
    ginConv hg (gseT_trL hg (ginT_nat hg) e.left e.left hq h0 e.right e.typed)
      (ginCongId hg (ginT_nat hg) (ginS_qN hg e.right) (.refl e.left))⟩

/-- The body of an arbitrary open endomap, with its original function weakened. -/
def gsa14NatApBody (g f : Tm) : Tm :=
  gskApN (giNE g) (gsa14NSub (giNE g) g (pS g (giNatTy g)) f) (qS g (giNatTy g))

theorem gsa14NatApBody_typed (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g))) :
    GinT (gsa14NatApBody g f) (TmS (giNE g) (giNatTy (giNE g))) :=
  gskT_apN (ginT_NE hg) (gsa14NSubT (ginT_NE hg) hg (ginT_p hg (ginT_nat hg)) hf) (ginT_qN hg)

theorem gsa14NatApBodyAt (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (hx : GinT x (TmS g (giNatTy g))) :
    GinE (gseAtN g (giNatTy g) (gsa14NatApBody g f) x) (gskApN g f x) (TmS g (giNatTy g)) := by
  have hE := ginT_NE hg
  have hsg := ginT_sgN hg hx
  have hfw := gsa14NSubT hE hg (ginT_p hg (ginT_nat hg)) hf
  have hqs := gslT_subN hg hE hsg (ginT_qN hg)
  exact (gsa14NAplSub hg hE hsg hfw (ginT_qN hg)).trans
    (gsa14NAplCong hg (gsa14WordWeakCancel hg hf hx) (ginS_qN hg hx) hqs)

/-- Map an actual identity proof by an arbitrary actual internal endomap. -/
def gsa14NatEqAp (hg : GinT g Con) (hf : GinT f (TmS g (gskNN g)))
    (e : gsa14NatEq g a b) : gsa14NatEq g (gskApN g f a) (gskApN g f b) := by
  have ha := gskT_apN hg hf e.left
  have hb := gskT_apN hg hf e.right
  have h0 := ginConv hg (ginT_refl hg (ginT_nat hg) ha)
    (ginCongId hg (ginT_nat hg) (.refl ha) (gsa14NatApBodyAt hg hf e.left).symm)
  exact ⟨ha, hb, gseTrN g (giNatTy g) a (gskApN g f a) (gsa14NatApBody g f)
    (giRefl g (giNatTy g) (gskApN g f a)) b e.term,
    ginConv hg (gseT_trN hg (ginT_nat hg) e.left ha (gsa14NatApBody_typed hg hf) h0 e.right e.typed)
      (ginCongId hg (ginT_nat hg) (.refl ha) (gsa14NatApBodyAt hg hf e.right))⟩

/-- Numeric equality-test truth yields an actual internal identity proof. -/
def gsa14NatEqReflect (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) {e : Tm} (he : GinT e (TmS g (gseEqT g a b))) :
    gsa14NatEq g a b :=
  ⟨ha, hb, gseDecAp g a b e, gseT_decAp hg ha hb he⟩

/-- The first Cantor projection is propositionally, rather than judgementally, the first input. -/
def gsa14NatEqPairL (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) : gsa14NatEq g (gskLI g (gskPairI g a b)) a :=
  ⟨gskT_L hg (gskT_pair hg ha hb), ha, gsiUPFstBody g a b, gsiT_UPFstBody hg ha hb⟩

def gsa14NatEqPairR (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) : gsa14NatEq g (gskRI g (gskPairI g a b)) b :=
  ⟨gskT_R hg (gskT_pair hg ha hb), hb, gsiUPSndBody g a b, gsiT_UPSndBody hg ha hb⟩

end
end Gat
end TreeCalculus
