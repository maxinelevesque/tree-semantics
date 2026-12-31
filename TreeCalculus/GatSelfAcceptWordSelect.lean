/-
# Actual identity transport selects numeric decoder branches

An identity of an open Boolean guard with a literal Boolean selects the
corresponding natural branch, by the actual identity eliminator. No such
propositional premise is promoted to a judgemental equation.

* **`gsa14BoolEqSymm`**: an actual symmetric Boolean identity proof.
* **`gsa14NatSelect`**: an actual Boolean identity selects the corresponding
  branch of the literal natural-valued conditional.

Not proved here. Numeric fragment soundness or arbitrary-code grammar
inversion. These are branch-selection proof terms for the local monoid laws.
-/
import TreeCalculus.GatSelfAcceptWordZero

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

def gsa14LeftBoolM (g A x c t : Tm) : Tm :=
  giIdTy (giJE g A x) (ginBo (giJE g A x)) (gseJWB g A x t)
    (gseWkB (ext g A) (giIdM g A x) (gseWkB g A c))
def gsa14LeftBoolTr (g A x c t d y e : Tm) : Tm := giJ g A x (gsa14LeftBoolM g A x c t) d y e

section
variable {g A x c t d y e a b : Tm}

theorem gsa14LeftBoolM_at (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (hc : GinT c (TmS g (ginBo g))) (ht : GinT t (TmS (ext g A) (ginBo (ext g A))))
    (hy : GinT y (TmS g A)) (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tySub g (giJE g A x) (gsa14LeftBoolM g A x c t) (giJS g A x y e))
      (giIdTy g (ginBo g) (gseAtB g A t y) c) (Ty g) := by
  have hE := ginT_ext hg hA
  have hI := gseT_IdM hg hA hx
  exact (gseS_idSubBB hg (ginT_ext hE hI) (gseT_JS hg hA hx hy he)
    (gseT_wkB hE hI ht) (gseT_wkB hE hI (gseT_wkB hg hA hc))).trans
      (ginCongId hg (ginT_bool hg) (gseS_jBodyB hg hA hx ht hy he) (gsiS_jConstB hg hA hx hc hy he))

theorem gsa14LeftBoolTr_typed (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (hc : GinT c (TmS g (ginBo g))) (ht : GinT t (TmS (ext g A) (ginBo (ext g A))))
    (hd : GinT d (TmS g (giIdTy g (ginBo g) (gseAtB g A t x) c)))
    (hy : GinT y (TmS g A)) (he : GinT e (TmS g (giIdTy g A x y))) :
    GinT (gsa14LeftBoolTr g A x c t d y e) (TmS g (giIdTy g (ginBo g) (gseAtB g A t y) c)) := by
  have hE := ginT_ext hg hA
  have hI := gseT_IdM hg hA hx
  have hJ := ginT_ext hE hI
  have hM : GinT (gsa14LeftBoolM g A x c t) (Ty (giJE g A x)) :=
    ginT_id hJ (ginT_bool hJ) (gseT_wkB hE hI ht) (gseT_wkB hE hI (gseT_wkB hg hA hc))
  exact ginConv hg
    (ginT_J hg hA hx hM
      (ginConv hg hd (gsa14LeftBoolM_at hg hA hx hc ht hx (ginT_refl hg hA hx)).symm) hy he)
    (gsa14LeftBoolM_at hg hA hx hc ht hy he)

/-- Symmetry at the actual Boolean identity type. -/
def gsa14BoolEqSymm (hg : GinT g Con) (w : gsa14BoolEq g a b) : gsa14BoolEq g b a := by
  have hB := ginT_bool hg
  have hq := ginT_qB hg
  have h0 := ginConv hg (ginT_refl hg hB w.left)
    (ginCongId hg hB (gseS_qB hg w.left).symm (.refl w.left))
  exact ⟨w.right, w.left,
    gsa14LeftBoolTr g (ginBo g) a a (qS g (ginBo g)) (giRefl g (ginBo g) a) b w.term,
    ginConv hg (gsa14LeftBoolTr_typed hg hB w.left w.left hq h0 w.right w.typed)
      (ginCongId hg hB (gseS_qB hg w.right) (.refl w.left))⟩

def gsa14NatIfBody (g a b : Tm) : Tm :=
  gskIfN (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkN g (ginBo g) a) (gseWkN g (ginBo g) b)

theorem gsa14NatIfBody_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) :
    GinT (gsa14NatIfBody g a b) (TmS (Examples.TT.boolE g) (giNatTy (Examples.TT.boolE g))) :=
  gskT_ifN (ginT_ext hg (ginT_bool hg)) (ginT_qB hg)
    (gseT_wkN hg (ginT_bool hg) ha) (gseT_wkN hg (ginT_bool hg) hb)

theorem gsa14NatIfBody_at {q : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hq : GinT q (TmS g (ginBo g))) :
    GinE (gseAtN g (ginBo g) (gsa14NatIfBody g a b) q) (gskIfN g q a b) (TmS g (giNatTy g)) :=
  gsa14OIfN hg (ginT_ext hg (ginT_bool hg)) (ginT_sg hg (ginT_bool hg) hq)
    (gseT_wkN hg (ginT_bool hg) ha) (gseT_wkN hg (ginT_bool hg) hb) (ginT_qB hg)
    (gseS_wkSgN hg (ginT_bool hg) ha hq) (gseS_wkSgN hg (ginT_bool hg) hb hq) (gseS_qB hg hq)

/-- Select the literal branch using an actual identity of the open guard. -/
def gsa14NatSelect {q : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (v : Bool) (w : gsa14BoolEq g q (ginBLit g v)) :
    gsa14NatEq g (gskIfN g q a b) (cond v a b) := by
  have hB := ginT_bool hg
  have hV := gseT_bLit hg v
  have hT := gsa14NatIfBody_typed hg ha hb
  have hC : GinT (cond v a b) (TmS g (giNatTy g)) := by cases v <;> assumption
  have eV : GinE (gseAtN g (ginBo g) (gsa14NatIfBody g a b) (ginBLit g v)) (cond v a b)
      (TmS g (giNatTy g)) := by
    have e0 := gsa14NatIfBody_at hg ha hb hV
    cases v
    · exact e0.trans (gseS_ifFalseN hg ha hb)
    · exact e0.trans (gseS_ifTrueN hg ha hb)
  have h0 := ginConv hg (ginT_refl hg (ginT_nat hg) hC)
    (ginCongId hg (ginT_nat hg) eV.symm (.refl hC))
  have eS := gsa14BoolEqSymm hg w
  exact ⟨gskT_ifN hg w.left ha hb, hC,
    gseTrL g (ginBo g) (ginBLit g v) (cond v a b) (gsa14NatIfBody g a b)
      (giRefl g (giNatTy g) (cond v a b)) q eS.term,
    ginConv hg (gseT_trL hg hB hV hC hT h0 w.left eS.typed)
      (ginCongId hg (ginT_nat hg) (gsa14NatIfBody_at hg ha hb w.left) (.refl hC))⟩

def gsa14BoolIfBody (g a b : Tm) : Tm :=
  gskIfB (Examples.TT.boolE g) (qS g (ginBo g)) (gseWkB g (ginBo g) a) (gseWkB g (ginBo g) b)

theorem gsa14BoolIfBody_typed (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14BoolIfBody g a b) (TmS (Examples.TT.boolE g) (ginBo (Examples.TT.boolE g))) :=
  gskT_ifB (ginT_ext hg (ginT_bool hg)) (ginT_qB hg)
    (gseT_wkB hg (ginT_bool hg) ha) (gseT_wkB hg (ginT_bool hg) hb)

theorem gsa14BoolIfBody_at {q : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (hq : GinT q (TmS g (ginBo g))) :
    GinE (gseAtB g (ginBo g) (gsa14BoolIfBody g a b) q) (gskIfB g q a b) (TmS g (ginBo g)) := by
  have hB := ginT_bool hg
  have hE := ginT_ext hg hB
  have hs := ginT_sg hg hB hq
  exact (gslS_ifSub hg hE hs (gseT_wkB hg hB ha) (gseT_wkB hg hB hb) (ginT_qB hg)).trans
    (gslCongIf hg (gseS_wkSgB hg hB ha hq) (gseS_wkSgB hg hB hb hq)
      (gseS_qB hg hq) (gslT_subB hg hE hs (ginT_qB hg)))

def gsa14BoolSelect {q : Tm} (hg : GinT g Con) (ha : GinT a (TmS g (ginBo g)))
    (hb : GinT b (TmS g (ginBo g))) (v : Bool) (w : gsa14BoolEq g q (ginBLit g v)) :
    gsa14BoolEq g (gskIfB g q a b) (cond v a b) := by
  have hB := ginT_bool hg
  have hV := gseT_bLit hg v
  have hT := gsa14BoolIfBody_typed hg ha hb
  have hC : GinT (cond v a b) (TmS g (ginBo g)) := by cases v <;> assumption
  have eV : GinE (gseAtB g (ginBo g) (gsa14BoolIfBody g a b) (ginBLit g v)) (cond v a b)
      (TmS g (ginBo g)) := by
    have e0 := gsa14BoolIfBody_at hg ha hb hV
    cases v
    · exact e0.trans (gslS_ifFalse hg ha hb)
    · exact e0.trans (gseS_ifTrueB hg ha hb)
  have h0 := ginConv hg (ginT_refl hg hB hC) (ginCongId hg hB eV.symm (.refl hC))
  have eS := gsa14BoolEqSymm hg w
  exact ⟨gskT_ifB hg w.left ha hb, hC,
    gsa14LeftBoolTr g (ginBo g) (ginBLit g v) (cond v a b) (gsa14BoolIfBody g a b)
      (giRefl g (ginBo g) (cond v a b)) q eS.term,
    ginConv hg (gsa14LeftBoolTr_typed hg hB hV hC hT h0 w.left eS.typed)
      (ginCongId hg hB (gsa14BoolIfBody_at hg ha hb w.left) (.refl hC))⟩

def gsa14BoolProofConvert {a' : Tm} (hg : GinT g Con) (p : gsa14BoolProof g a)
    (ha' : GinT a' (TmS g (ginBo g))) (ea : GinE a a' (TmS g (ginBo g))) : gsa14BoolProof g a' :=
  ⟨ha', p.term, ginConv hg p.typed (gsa14Truth_cong hg ea)⟩

end
end Gat
end TreeCalculus
