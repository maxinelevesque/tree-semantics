/-
# The defining equations of the code equality, and a second internal theorem

With the substitution laws of `GatSelfSub`, the code equality `eq` of
`GatSelfCheckSyn` satisfies its two defining equations *judgementally*, for
all terms (not only numerals) in every context:

* `eq 0 b = isZero b` (`gslEqZL`),
* `eq (succ a) (succ b) = eq a b` (`gslEqSS`),

which are what an internal checker needs to compute with `eq` on open terms.
(The remaining case `eq (succ a) 0 = false` holds the same way, by `isZero 0`;
it is not stated here.) As a second theorem proved inside `giPres` by
induction, `eq` separates a number from its successor:

  **`◇ ⊢ λ n. natrec M' (refl false) h n : Π (n : ℕ). Id Bool (eq n (succ n)) false`**
  (`gslNeq_typed`)

with `M' = Id Bool (eq q (succ q)) false`; the base is `eq 0 1 = isZero 1 = false`
and the step is again the hypothesis itself, converted, since
`eq (succ m) (succ (succ m)) = eq m (succ m)` judgementally.

* **`gslEqZL`**, **`gslEqSS`**    the defining equations of `eq`, judgemental
* `gslNT`, `gslNM`, `gslNE`, `gslNH`, `gslNRec`, `gslNeqPf`, `gslNeqTy`   motive, step
                                  context, induction, proof term and type
* `gslNTSub`, `gslNTCong`, `gslNQ1` … `gslNQ4`   the conversions
* **`gslNRec_typed`**, **`gslNeq_typed`**, `gslNeq_check`   the theorem over any context,
                                  closed, and a derivation accepted by `check`

Not proved here. That `eq a b = true` implies `Id ℕ a b` (the decision
property), symmetry of `eq`, and anything about unpairing, `nth` or the
variable rule inside the theory. (`GatSelfEq*` proves the decision property,
symmetry, transitivity, pairing after unpairing and the variable rule's
soundness inside the theory.)
-/
import TreeCalculus.GatSelfSubRefl

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n n' a b X G : Tm}

/-- **`eq 0 b = isZero b`**, for every `b : Tm Γ ℕ`. -/
theorem gslEqZL (hg : GinT g Con) (hb : GinT b (TmS g (giNatTy g))) :
    GinE (ginEqI g (giZero g) b) (giIsZeroI g b) (TmS g (ginBo g)) := by
  have hgN := ginT_NE hg
  have h0 := ginT_zero hg
  have hsb := ginT_sgN hg hb
  have e1 := gslCongApl hg (gslS_recZero hg (ginT_eqBase hg) (ginT_eqStep hg)) (.refl hb) hb
  have e2 := ginConvEq hg (ginS_beta hg (ginT_nat hg) (ginT_bool hgN) (ginT_isZero hgN (ginT_qN hg)) hb)
    (ginBoolSub hg hgN hsb)
  have e3 := gslS_isZeroSub hg hgN hsb (ginT_qN hg)
  have e4 := gslCongIsZero hg (gslT_subN hg hgN hsb (ginT_qN hg)) (ginS_qN hg hb)
  exact e1.trans (e2.trans (e3.trans e4))

/-- **`eq (succ a) (succ b) = eq a b`**, for all `a b : Tm Γ ℕ`. -/
theorem gslEqSS (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X))) :
    GinE (ginEqI X (giSucc X a) (giSucc X b)) (ginEqI X a b) (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hF := ginT_eqF hX ha
  have hsb := ginT_succ hX hb
  have hτ : GinT (pair X (giNE X) (ginNB (giNE X)) (giSgN X a) (ginEqFI X a)) (Sub X (ginEH X)) :=
    ginT_pair hX hXN (ginT_NB hXN) (ginT_sgN hX ha)
      (ginConv hX hF (.symm (ginNBSub hX hXN (ginT_sgN hX ha))))
  have e1 := gslCongApl hX (gslS_recSucc hX (ginT_eqBase hX) (ginT_eqStep hX) ha) (.refl hsb) hsb
  have e2 := gslStepApp hX hX hτ hsb
  have e3 := gslCongIf hX (.refl (ginT_false hX))
    (gslCongApl hX (gslS_rPair hX ha hF) (gslS_predSucc hX hb) (ginT_pred hX hsb))
    (gslS_isZeroSucc hX hb) (ginT_isZero hX hsb)
  exact e1.trans (e2.trans (e3.trans (gslS_ifFalse hX (ginT_false hX) (ginT_eq hX ha hb))))

end

/-! ## `eq n (succ n) = false`, inside the theory -/

/-- `Id Bool (eq n (succ n)) false` over `g`. -/
def gslNT (g n : Tm) : Tm := giIdTy g (ginBo g) (ginEqI g n (giSucc g n)) (ginFf g)
def gslNM (G : Tm) : Tm := gslNT (giNE G) (qS G (giNatTy G))
def gslNE (G : Tm) : Tm := ext (giNE G) (gslNM G)
def gslNH (G : Tm) : Tm := qS (giNE G) (gslNM G)
def gslNRec (G n : Tm) : Tm := giRec G (gslNM G) (giRefl G (ginBo G) (ginFf G)) (gslNH G) n
/-- **The proof term** and its type `Π (n : ℕ). Id Bool (eq n (succ n)) false`. -/
def gslNeqPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gslNM G) (gslNRec (giNE G) (qS G (giNatTy G)))
def gslNeqTy (G : Tm) : Tm := Examples.TT.piTy G (giNatTy G) (gslNM G)

section
variable {g d s n n' G : Tm}

theorem gslT_NT (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) : GinT (gslNT g n) (Ty g) :=
  ginT_id hg (ginT_bool hg) (ginT_eq hg hn (ginT_succ hg hn)) (ginT_false hg)

theorem gslNTCong (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n n' (TmS g (giNatTy g))) :
    GinE (gslNT g n) (gslNT g n') (Ty g) :=
  ginCongId hg (ginT_bool hg) (gslCongEq hg hn (ginT_succ hg hn) e (ginCongSucc hg e)) (.refl (ginT_false hg))

theorem gslNTSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tySub g d (gslNT d n) s) (gslNT g (tmSub g d (giNatTy d) n s)) (Ty g) := by
  have hns := gslT_subN hg hd hs hn
  have hsn := ginT_succ hd hn
  exact (gslS_idSubBF hg hd hs (ginT_eq hd hn hsn)).trans
    (ginCongId hg (ginT_bool hg)
      ((gslEqSub hg hd hs hn hsn).trans
        (gslCongEq hg hns (gslT_subN hg hd hs hsn) (.refl hns) (ginSuccSub hg hd hn hs)))
      (.refl (ginT_false hg)))

theorem gslT_NM (hG : GinT G Con) : GinT (gslNM G) (Ty (giNE G)) := gslT_NT (ginT_NE hG) (ginT_qN hG)

theorem gslNQ2 (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinE (giRecTyN G (gslNM G) n) (gslNT G n) (Ty G) :=
  (gslNTSub hG (ginT_NE hG) (ginT_sgN hG hn) (ginT_qN hG)).trans
    (gslNTCong hG (gslT_subN hG (ginT_NE hG) (ginT_sgN hG hn) (ginT_qN hG)) (ginS_qN hG hn))

/-- `M'[⟨0⟩] = Id Bool false false`: `eq 0 1 = isZero 1 = false`. -/
theorem gslNQ1 (hG : GinT G Con) :
    GinE (giRecTyZ G (gslNM G)) (giIdTy G (ginBo G) (ginFf G) (ginFf G)) (Ty G) := by
  have h0 := ginT_zero hG
  exact (gslNQ2 hG h0).trans (ginCongId hG (ginT_bool hG)
    ((gslEqZL hG (ginT_succ hG h0)).trans (gslS_isZeroSucc hG h0)) (.refl (ginT_false hG)))

theorem gslNQ4 (hG : GinT G Con) :
    GinE (tySub (gslNE G) (giNE G) (gslNM G) (pS (giNE G) (gslNM G)))
      (gslNT (gslNE G) (giPredV G (gslNM G))) (Ty (gslNE G)) :=
  gslNTSub (ginT_ext (ginT_NE hG) (gslT_NM hG)) (ginT_NE hG) (ginT_p (ginT_NE hG) (gslT_NM hG)) (ginT_qN hG)

theorem gslNQ3 (hG : GinT G Con) :
    GinE (giRecTyS G (gslNM G)) (gslNT (gslNE G) (giPredV G (gslNM G))) (Ty (gslNE G)) := by
  have hGN := ginT_NE hG
  have hM := gslT_NM hG
  have hE : GinT (gslNE G) Con := ginT_ext hGN hM
  have hst := ginT_stepS hG hM
  have hm := ginT_predV hG hM
  exact (gslNTSub hE hGN hst (ginT_qN hG)).trans
    ((gslNTCong hE (gslT_subN hE hGN hst (ginT_qN hG)) (ginS_qStep hG hM)).trans
      (ginCongId hE (ginT_bool hE) (gslEqSS hE hm (ginT_succ hE hm)) (.refl (ginT_false hE))))

theorem gslNRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gslNRec G n) (TmS G (gslNT G n)) := by
  have hGN := ginT_NE hG
  have hM := gslT_NM hG
  have hE : GinT (gslNE G) Con := ginT_ext hGN hM
  have hz : GinT (giRefl G (ginBo G) (ginFf G)) (TmS G (giRecTyZ G (gslNM G))) :=
    ginConv hG (ginT_refl hG (ginT_bool hG) (ginT_false hG)) (.symm (gslNQ1 hG))
  have hs : GinT (gslNH G) (TmS (gslNE G) (giRecTyS G (gslNM G))) :=
    ginConv hE (ginConv hE (ginT_q hGN hM) (gslNQ4 hG)) (.symm (gslNQ3 hG))
  exact ginConv hG (ginT_rec hG hM hz hs hn) (gslNQ2 hG hn)

theorem gslNeqPf_typedG (hG : GinT G Con) : GinT (gslNeqPf G) (TmS G (gslNeqTy G)) :=
  ginT_lam hG (ginT_nat hG) (gslT_NM hG) (gslNRec_typed (ginT_NE hG) (ginT_qN hG))

end

/-- **`◇ ⊢ λ n. natrec … : Π (n : ℕ). Id Bool (eq n (succ n)) false`.** -/
theorem gslNeq_typed :
    GinT (gslNeqPf Examples.TT.emp) (TmS Examples.TT.emp (gslNeqTy Examples.TT.emp)) :=
  gslNeqPf_typedG ginT_emp

theorem gslNeq_check :
    ∃ d, check giPres (.tm [] (gslNeqPf Examples.TT.emp) (TmS Examples.TT.emp (gslNeqTy Examples.TT.emp))) d =
      true :=
  check_complete gslNeq_typed

end Gat
end TreeCalculus
