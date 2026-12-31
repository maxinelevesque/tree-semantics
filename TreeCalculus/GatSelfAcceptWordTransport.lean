/-
# Internal identity transport for recognized numeric syntax

These constructions use actual `J` terms to move a syntax-recognition proof
along the propositional identity of a Cantor projection. Numeric equality
does not become a judgemental source equation.

* **`gsa14MonTOKEq`**: an actual natural identity maps to an actual Boolean
  identity between the literal recognizer applications.
* **`gsa14MonPairTruth`**: a recognized original code is recognized after
  insertion and first projection of its actual suffix pair.
* **`gsa14NatEqPairSecond`**: actual numeric pairing preserves an internal
  identity in its suffix component.

Not proved here. Internal decoder stability or numeric fragment soundness.
-/
import TreeCalculus.GatSelfAcceptWordStableFam

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

structure gsa14BoolEq (g a b : Tm) where
  left : GinT a (TmS g (ginBo g))
  right : GinT b (TmS g (ginBo g))
  term : Tm
  typed : GinT term (TmS g (giIdTy g (ginBo g) a b))

structure gsa14BoolProof (g p : Tm) where
  guard : GinT p (TmS g (ginBo g))
  term : Tm
  typed : GinT term (TmS g (gsa14Truth g p))

section
variable {g a b c t : Tm}

def gsa14NatEqConvert {a' b' : Tm} (hg : GinT g Con) (w : gsa14NatEq g a b)
    (ha' : GinT a' (TmS g (giNatTy g))) (hb' : GinT b' (TmS g (giNatTy g)))
    (ea : GinE a a' (TmS g (giNatTy g))) (eb : GinE b b' (TmS g (giNatTy g))) : gsa14NatEq g a' b' :=
  ⟨ha', hb', w.term, ginConv hg w.typed (ginCongId hg (ginT_nat hg) ea eb)⟩

/-- Map an identity by an arbitrary actual natural-valued binder body. -/
def gsa14NatEqMapBody (hg : GinT g Con) (ht : GinT t (TmS (giNE g) (giNatTy (giNE g))))
    (w : gsa14NatEq g a b) : gsa14NatEq g (gseAtN g (giNatTy g) t a) (gseAtN g (giNatTy g) t b) := by
  have ha := gseT_atN hg (ginT_nat hg) ht w.left
  have hb := gseT_atN hg (ginT_nat hg) ht w.right
  exact ⟨ha, hb, gseTrN g (giNatTy g) a (gseAtN g (giNatTy g) t a) t
    (giRefl g (giNatTy g) (gseAtN g (giNatTy g) t a)) b w.term,
    gseT_trN hg (ginT_nat hg) w.left ha ht (ginT_refl hg (ginT_nat hg) ha) w.right w.typed⟩

def gsa14BoolEqConvert {a' b' : Tm} (hg : GinT g Con) (w : gsa14BoolEq g a b)
    (ha' : GinT a' (TmS g (ginBo g))) (hb' : GinT b' (TmS g (ginBo g)))
    (ea : GinE a a' (TmS g (ginBo g))) (eb : GinE b b' (TmS g (ginBo g))) : gsa14BoolEq g a' b' :=
  ⟨ha', hb', w.term, ginConv hg w.typed (ginCongId hg (ginT_bool hg) ea eb)⟩

/-- Map an identity by an arbitrary actual Boolean-valued binder body. -/
def gsa14BoolEqMapBody (hg : GinT g Con) (ht : GinT t (TmS (giNE g) (ginBo (giNE g))))
    (w : gsa14NatEq g a b) : gsa14BoolEq g (gseAtB g (giNatTy g) t a) (gseAtB g (giNatTy g) t b) := by
  have ha := gseT_atB hg (ginT_nat hg) ht w.left
  have hb := gseT_atB hg (ginT_nat hg) ht w.right
  exact ⟨ha, hb, gsiTrB2 g (giNatTy g) a (gseAtB g (giNatTy g) t a) t
    (giRefl g (ginBo g) (gseAtB g (giNatTy g) t a)) b w.term,
    gsiT_trB2 hg (ginT_nat hg) w.left ha ht (ginT_refl hg (ginT_bool hg) ha) w.right w.typed⟩

def gsa14BoolTruthAlong (hg : GinT g Con) (w : gsa14BoolEq g a b) (p : gsa14BoolProof g a) :
    gsa14BoolProof g b := by
  have hB := ginT_bool hg
  have hq := ginT_qB hg
  have h0 := ginConv hg p.typed (ginCongId hg hB (gseS_qB hg w.left).symm (.refl (ginT_true hg)))
  exact ⟨w.right, gseTrB g (ginBo g) a (qS g (ginBo g)) true p.term b w.term,
    ginConv hg (gseT_trB hg hB w.left hq true h0 w.right w.typed)
      (ginCongId hg hB (gseS_qB hg w.right) (.refl (ginT_true hg)))⟩

/-- The actual recognizer maps an actual identity of original codes. -/
def gsa14MonTOKEq {n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (w : gsa14NatEq g a b) : gsa14BoolEq g (gsa14MonTOKI g n a) (gsa14MonTOKI g n b) := by
  have hE := ginT_NE hg
  have hnW := gseT_WN hg hn
  have hq := ginT_qN hg
  have ht := gsa14MonTOK_typed hE hnW hq
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14MonTOKSub hg hE (ginT_sgN hg hx) hnW hq
      (gseS_wkSgN hg (ginT_nat hg) hn hx) (ginS_qN hg hx)
  exact gsa14BoolEqConvert hg (gsa14BoolEqMapBody hg ht w)
    (gsa14MonTOK_typed hg hn w.left) (gsa14MonTOK_typed hg hn w.right) (eAt w.left) (eAt w.right)

/-- Insert a suffix pair without assuming a judgemental Cantor projection law. -/
def gsa14MonPairTruth {n z : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hz : GinT z (TmS g (giNatTy g)))
    (p : gsa14BoolProof g (gsa14MonTOKI g n a)) :
    gsa14BoolProof g (gsa14MonTOKI g n (gskLI g (gskPairI g a z))) :=
  gsa14BoolTruthAlong hg (gsa14MonTOKEq hg hn (gsa14NatEqSymm hg (gsa14NatEqPairL hg ha hz))) p

/-- The actual numeric pair maps a suffix identity, by `J`. -/
def gsa14NatEqPairSecond (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g)))
    (w : gsa14NatEq g a b) : gsa14NatEq g (gskPairI g c a) (gskPairI g c b) := by
  have hE := ginT_NE hg
  have hcW := gseT_WN hg hc
  have hq := ginT_qN hg
  have ht := gskT_pair hE hcW hq
  have eAt {x : Tm} (hx : GinT x (TmS g (giNatTy g))) :=
    gsa14OPair hg hE (ginT_sgN hg hx) hcW hq
      (gseS_wkSgN hg (ginT_nat hg) hc hx) (ginS_qN hg hx)
  exact gsa14NatEqConvert hg (gsa14NatEqMapBody hg ht w)
    (gskT_pair hg hc w.left) (gskT_pair hg hc w.right) (eAt w.left) (eAt w.right)

end
end Gat
end TreeCalculus
