/-
# Actual open naturality of original numeric certificate rule guards

The separate global syntax budget is transported unchanged through every
recursive rule premise. Each equation is a source derivation in `giPres`.

* **`gsa14FragUnitLSub`**, **`gsa14FragUnitRSub`**,
  **`gsa14FragAssocSub`**, **`gsa14FragMulSub`**: actual substitution
  equations of the original rule guards used by certificate induction.

Not proved here. Uniform numeric certificate soundness or arbitrary-code
syntax inversion.
-/
import TreeCalculus.GatSelfAcceptFragRules
import TreeCalculus.GatSelfAcceptFragOpen

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n m a b σ dp : Tm}

theorem gsa14FragUnitL_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hσ : GinT σ (TmS g (giNatTy g))) :
    GinT (gsa14FragUnitL (gskAlgT g) a b σ) (TmS g (ginBo g)) :=
  gsa14FragUnitL_rel (gskRelT g hg) (fa := fun _ => (gskAlgOf gskNice).num 0)
    (fb := fun _ => (gskAlgOf gskNice).num 0) (fσ := fun _ => (gskAlgOf gskNice).num 0) ha hb hσ

theorem gsa14FragUnitLSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (hσ : GinT σ (TmS d (giNatTy d))) :
    GinE (gsa14SB g d s (gsa14FragUnitL (gskAlgT d) a b σ))
      (gsa14FragUnitL (gskAlgT g) (gsa14SN g d s a) (gsa14SN g d s b) (gsa14SN g d s σ)) (TmS g (ginBo g)) :=
  (gsa14FragUnitL_rel (gsa14RelOpen hg hd hs)
    (fa := fun _ => gsa14SN g d s a) (fb := fun _ => gsa14SN g d s b) (fσ := fun _ => gsa14SN g d s σ)
    ⟨ha, .refl (gslT_subN hg hd hs ha)⟩ ⟨hb, .refl (gslT_subN hg hd hs hb)⟩
    ⟨hσ, .refl (gslT_subN hg hd hs hσ)⟩).2

theorem gsa14FragUnitR_typed (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hσ : GinT σ (TmS g (giNatTy g))) :
    GinT (gsa14FragUnitR (gskAlgT g) a b σ) (TmS g (ginBo g)) :=
  gsa14FragUnitR_rel (gskRelT g hg) (fa := fun _ => (gskAlgOf gskNice).num 0)
    (fb := fun _ => (gskAlgOf gskNice).num 0) (fσ := fun _ => (gskAlgOf gskNice).num 0) ha hb hσ

theorem gsa14FragUnitRSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (hσ : GinT σ (TmS d (giNatTy d))) :
    GinE (gsa14SB g d s (gsa14FragUnitR (gskAlgT d) a b σ))
      (gsa14FragUnitR (gskAlgT g) (gsa14SN g d s a) (gsa14SN g d s b) (gsa14SN g d s σ)) (TmS g (ginBo g)) :=
  (gsa14FragUnitR_rel (gsa14RelOpen hg hd hs)
    (fa := fun _ => gsa14SN g d s a) (fb := fun _ => gsa14SN g d s b) (fσ := fun _ => gsa14SN g d s σ)
    ⟨ha, .refl (gslT_subN hg hd hs ha)⟩ ⟨hb, .refl (gslT_subN hg hd hs hb)⟩
    ⟨hσ, .refl (gslT_subN hg hd hs hσ)⟩).2

theorem gsa14FragAssoc_typed (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (hσ : GinT σ (TmS g (giNatTy g))) :
    GinT (gsa14FragAssoc (gskAlgT g) (gsa14MonTOKI g m) a b σ) (TmS g (ginBo g)) :=
  gsa14FragAssoc_rel (gskRelT g hg) (ft := fun _ _ => false)
    (fa := fun _ => (gskAlgOf gskNice).num 0) (fb := fun _ => (gskAlgOf gskNice).num 0)
    (fσ := fun _ => (gskAlgOf gskNice).num 0)
    (fun hx => gsa14MonTOK_typed hg hm hx) ha hb hσ

theorem gsa14FragAssocSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d)))
    (hb : GinT b (TmS d (giNatTy d))) (hσ : GinT σ (TmS d (giNatTy d))) :
    GinE (gsa14SB g d s (gsa14FragAssoc (gskAlgT d) (gsa14MonTOKI d m) a b σ))
      (gsa14FragAssoc (gskAlgT g) (gsa14MonTOKI g (gsa14SN g d s m))
        (gsa14SN g d s a) (gsa14SN g d s b) (gsa14SN g d s σ)) (TmS g (ginBo g)) :=
  (gsa14FragAssoc_rel (gsa14RelOpen hg hd hs) (ft := fun _ => gsa14MonTOKI g (gsa14SN g d s m))
    (fa := fun _ => gsa14SN g d s a) (fb := fun _ => gsa14SN g d s b) (fσ := fun _ => gsa14SN g d s σ)
    (fun hx => ⟨gsa14MonTOK_typed hd hm hx.1,
      gsa14MonTOKSub hg hd hs hm hx.1 (.refl (gslT_subN hg hd hs hm)) hx.2⟩)
    ⟨ha, .refl (gslT_subN hg hd hs ha)⟩ ⟨hb, .refl (gslT_subN hg hd hs hb)⟩
    ⟨hσ, .refl (gslT_subN hg hd hs hσ)⟩).2

theorem gsa14FragMul_typed (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (hm : GinT m (TmS g (giNatTy g))) (ha : GinT a (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (giNatTy g))) (hdp : GinT dp (TmS g (giNatTy g))) :
    GinT (gsa14FragMul (gskAlgT g) (gsa14FragValidI g n m) a b dp) (TmS g (ginBo g)) :=
  gsa14FragMul_rel (gskRelT g hg) (fr := fun _ _ => false)
    (fa := fun _ => (gskAlgOf gskNice).num 0) (fb := fun _ => (gskAlgOf gskNice).num 0)
    (fd := fun _ => (gskAlgOf gskNice).num 0)
    (fun hx => gsa14FragValid_typed hg hn hm hx) ha hb hdp

theorem gsa14FragMulSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) (hm : GinT m (TmS d (giNatTy d)))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d)))
    (hdp : GinT dp (TmS d (giNatTy d))) :
    GinE (gsa14SB g d s (gsa14FragMul (gskAlgT d) (gsa14FragValidI d n m) a b dp))
      (gsa14FragMul (gskAlgT g) (gsa14FragValidI g (gsa14SN g d s n) (gsa14SN g d s m))
        (gsa14SN g d s a) (gsa14SN g d s b) (gsa14SN g d s dp)) (TmS g (ginBo g)) :=
  (gsa14FragMul_rel (gsa14RelOpen hg hd hs)
    (fr := fun _ => gsa14FragValidI g (gsa14SN g d s n) (gsa14SN g d s m))
    (fa := fun _ => gsa14SN g d s a) (fb := fun _ => gsa14SN g d s b) (fd := fun _ => gsa14SN g d s dp)
    (fun hx => ⟨gsa14FragValid_typed hd hn hm hx.1,
      gsa14FragValidSub hg hd hs hn hm hx.1 (.refl (gslT_subN hg hd hs hn))
        (.refl (gslT_subN hg hd hs hm)) hx.2⟩)
    ⟨ha, .refl (gslT_subN hg hd hs ha)⟩ ⟨hb, .refl (gslT_subN hg hd hs hb)⟩
    ⟨hdp, .refl (gslT_subN hg hd hs hdp)⟩).2

end
end Gat
end TreeCalculus
