/-
# Actual base proof for the checker monotonicity induction

The zero checker is false. Its truth hypothesis is eliminated by the actual
Boolean `J` ex-falso term, uniformly for the successor checker value.

* **`gsa14MonoFalse_typed`** gives an actual function from `Id Bool false true`
  to truth of an arbitrary open Boolean.
* **`gsa14MonoBase`** carries an actual term of the full `Π p x` induction
  motive at zero fuel.

Not proved here. The successor induction proof or the final uniform
monotonicity/fragment-soundness terms.
-/
import TreeCalculus.GatSelfAcceptSucc

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The explicit false-acceptance implication proof function. -/
def gsa14MonoFalse (g b : Tm) : Tm :=
  let A := gsa14Truth g (ginFf g)
  let E := ext g A
  gseLamA g A (gsa14Truth g b) (gsa14ExB E (gseWkB g A b) (ginTt E) (qS g A))

theorem gsa14MonoFalse_typed {g b : Tm} (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g))) :
    GinT (gsa14MonoFalse g b) (TmS g (gsa14MonoF g (ginFf g) b)) := by
  have hA := gsa14Truth_typed hg (ginT_false hg)
  have hE := ginT_ext hg hA
  have hp := ginT_p hg hA
  have eH := (gsa14Truth_sub hE hg hp (ginT_false hg)).trans
    (gsa14Truth_cong hE (gslS_falseSub hE hg hp))
  have hH := ginConv hE (ginT_q hg hA) eH
  have hx := gsa14ExB_typed hE (gseT_wkB hg hA hb) (ginT_true hE) hH
  exact gseT_lamA hg hA (gsa14Truth_typed hg hb) (ginConv hE hx (gsa14Truth_sub hE hg hp hb).symm)

/-- Two explicit natural binders introduce the actual open-checker motive. -/
def gsa14MonoAllIntro {g n : Tm} (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (body : {t : Tm // GinT t (TmS (giNE (giNE g))
      (gsa14MonoChk (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))))}) :
    {t : Tm // GinT t (TmS g (gsa14MonoAll g n))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hn1 := gseT_WN hg hn
  have hn2 := gseT_WN h1 hn1
  have hp1 := ginT_qN hg
  have hp2 := gseT_WN h1 hp1
  have hx2 := ginT_qN h1
  have hB := gsa14MonoChk_fam.ty h2 hn2 hp2 hx2
  refine ⟨Examples.TT.lamTm g (giNatTy g)
    (gsiPi3 gsa14MonoChk (giNE g) (gseWN g n) (qS g (giNatTy g)))
    (Examples.TT.lamTm (giNE g) (giNatTy (giNE g))
      (gsa14MonoChk (giNE (giNE g)) (gseWN (giNE g) (gseWN g n))
        (gseWN (giNE g) (qS g (giNatTy g))) (qS (giNE g) (giNatTy (giNE g)))) body.val), ?_⟩
  exact ginT_lam hg (ginT_nat hg) (ginT_pi h1 (ginT_nat h1) hB)
    (ginT_lam h1 (ginT_nat h1) hB body.property)

/-- Actual base proof data for the dependent natural-number eliminator. -/
def gsa14MonoBase {g : Tm} (hg : GinT g Con) :
    {t : Tm // GinT t (TmS g (gsa14MonoAll g (giZero g)))} := by
  have h1 := ginT_NE hg
  have h2 := ginT_NE h1
  have hn1 := gseT_WN hg (ginT_zero hg)
  have hn2 := gseT_WN h1 hn1
  have hp1 := ginT_qN hg
  have hp2 := gseT_WN h1 hp1
  have hx2 := ginT_qN h1
  have hA := gskT_apB h2 (gskT_chk h2 hn2 hp2) hx2
  have hB := gskT_apB h2 (gskT_chk h2 (ginT_succ h2 hn2) hp2) hx2
  have eN := gseWkZero h1 (ginT_nat h1) (gseWkZero hg (ginT_nat hg) (.refl (ginT_zero hg)))
  have eA := (gsa14ChkApCong h2 hn2 hp2 hx2 eN (.refl hp2) (.refl hx2)).trans
    (gsk2_chkZeroAp h2 hp2 hx2)
  have hf := ginConv h2 (gsa14MonoFalse_typed h2 hB)
    (gsa14MonoF_cong h2 eA (.refl hB)).symm
  exact gsa14MonoAllIntro hg (ginT_zero hg) ⟨_, hf⟩

end Gat
end TreeCalculus
