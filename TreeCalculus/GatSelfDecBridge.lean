/-
# Decoding inside the theory: the variable rule with `ginVarF` applied

`GatSelfEqVar` and `GatSelfDecVar` state soundness and completeness of the
variable rule about the body `varOK c i a` of the closed function `ginVarF`.
Here the closed function itself, applied, is related to the body: for all
closed `c i a : ℕ`,

  **`◇ ⊢ ginVarF · c · i · a = varOK c i a : Bool`** (`gsiVarBridge`),

by three β-steps, the substitution law of `λ` at `Π ℕ (Π ℕ Bool)` (one new
step over variables, `gsiS_lamSubNB`) and at `Π ℕ Bool` (`gslS_lamSub`), the
substitution law of `varOK` (`gsiVarOKSub`, from those of `drop`, `head`, `eq`,
`isZero` and `if`), and the weakening laws of the three variables. So the
soundness and completeness theorems hold with `ginVarF` applied, for every
closed `c i a` (`gsiVarFSound`, `gsiVarFComplete`), in particular for the
quoted codes `⌜Γ⌝`, `i`, `⌜A⌝` that `ginVar_check_iff` uses
(`gsiVarFComplete_code`).

* `gsiS_lamSubNB`, `gsiCongAplNB`   `λ` at `Π ℕ (Π ℕ Bool)`: substitution and application
* `gsiCongVarOK`, **`gsiVarOKSub`**   congruence and substitution of `varOK`
* **`gsiVarBridge`**              `ginVarF · c · i · a = varOK c i a` for closed arguments
* **`gsiVarFSound`**, **`gsiVarFComplete`**, `gsiVarFComplete_code`   the two directions with
                                  `ginVarF` applied

Not proved here. The bridge is for closed arguments, one judgement per triple
(as `gseBridge` of `GatSelfEqDec` for `ginEqF2`), not one internal statement
`Π (c i a : ℕ). Id Bool (ginVarF · c · i · a) (varOK c i a)` (that needs the
weakening of the closed `ginVarF` under three binders). On quoted codes, the
hypotheses `Id ℕ (nth ⌜Γ⌝ i) ⌜A⌝` and `Id Bool (isZero (drop ⌜Γ⌝ i)) false` are
not derived here (the numerals of codes are not related to `cons`).
-/
import TreeCalculus.GatSelfDecVar
import TreeCalculus.GatSelfCheck

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `Γ Δ : Con, σ : Sub Γ Δ, t : Tm (Δ.ℕ) (Π ℕ Bool)`. -/
def gsiCtxLNB : Ctx := ginSubCtx ++ [TmS (giNE (v 1)) (ginNB (giNE (v 1)))]

theorem gsiS_lamSubNB_c : gseOK gsiCtxLNB
    (tmSub (v 0) (v 1) (Examples.TT.piTy (v 1) (giNatTy (v 1)) (ginNB (giNE (v 1))))
      (Examples.TT.lamTm (v 1) (giNatTy (v 1)) (ginNB (giNE (v 1))) (v 3)) (v 2))
    (Examples.TT.lamTm (v 0) (giNatTy (v 0)) (ginNB (giNE (v 0)))
      (tmSub (giNE (v 0)) (giNE (v 1)) (ginNB (giNE (v 1))) (v 3) (gslLN (v 0) (v 1) (v 2))))
    (TmS (v 0) (Examples.TT.piTy (v 0) (giNatTy (v 0)) (ginNB (giNE (v 0))))) := by
  unfold gseOK; decide +kernel

section
variable {g d s t f f' u c i a c' i' a' : Tm}

/-- `(λ t)[σ] = λ (t[σ↑])` at `Π ℕ (Π ℕ Bool)`. -/
theorem gsiS_lamSubNB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS (giNE d) (ginNB (giNE d)))) :
    GinE (tmSub g d (Examples.TT.piTy d (giNatTy d) (ginNB (giNE d)))
        (Examples.TT.lamTm d (giNatTy d) (ginNB (giNE d)) t) s)
      (Examples.TT.lamTm g (giNatTy g) (ginNB (giNE g))
        (tmSub (giNE g) (giNE d) (ginNB (giNE d)) t (gslLN g d s)))
      (TmS g (Examples.TT.piTy g (giNatTy g) (ginNB (giNE g)))) :=
  ginStepInst gsiS_lamSubNB_c [g, d, s, t]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons ht (.argsNil .teleNil)))))

/-- Congruence of application at `Π ℕ (Π ℕ Bool)` in the function. -/
theorem gsiCongAplNB (hg : GinT g Con)
    (ef : GinE f f' (TmS g (Examples.TT.piTy g (giNatTy g) (ginNB (giNE g)))))
    (hu : GinT u (TmS g (giNatTy g))) :
    GinE (Examples.TT.aplTm g (giNatTy g) (ginNB (giNE g)) f u)
      (Examples.TT.aplTm g (giNatTy g) (ginNB (giNE g)) f' u) (TmS g (ginNB g)) :=
  ginConvEq hg
    (Derivable.opCong (f := 37)
      (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
      (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4))))
      (σ := [g, giNatTy g, ginNB (giNE g), f, u]) (τ := [g, giNatTy g, ginNB (giNE g), f', u]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_NB (ginT_NE hg)))
        (.argsEqCons ef (.argsEqCons (.refl hu) (.argsEqNil .teleNil)))))))
    (ginNBSub hg (ginT_NE hg) (ginT_sgN hg hu))

/-- Congruence of `varOK` in its three arguments. -/
theorem gsiCongVarOK (hg : GinT g Con) (hc : GinT c (TmS g (giNatTy g))) (hi : GinT i (TmS g (giNatTy g)))
    (ha : GinT a (TmS g (giNatTy g))) (ec : GinE c c' (TmS g (giNatTy g))) (ei : GinE i i' (TmS g (giNatTy g)))
    (ea : GinE a a' (TmS g (giNatTy g))) :
    GinE (ginVarOKI g c i a) (ginVarOKI g c' i' a') (TmS g (ginBo g)) := by
  have hD := ginT_drop hg hc hi
  have eD := gsiCongDrop hg hi ec ei
  exact gslCongIf hg (.refl (ginT_false hg))
    (gslCongEq hg (ginT_nth hg hc hi) ha (gsiCongHd hg hD eD) ea)
    (gslCongIsZero hg hD eD) (ginT_isZero hg hD)

/-- **`(varOK c i a)[σ] = varOK c[σ] i[σ] a[σ]`**. -/
theorem gsiVarOKSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hc : GinT c (TmS d (giNatTy d))) (hi : GinT i (TmS d (giNatTy d))) (ha : GinT a (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginBo d) (ginVarOKI d c i a) s)
      (ginVarOKI g (tmSub g d (giNatTy d) c s) (tmSub g d (giNatTy d) i s) (tmSub g d (giNatTy d) a s))
      (TmS g (ginBo g)) := by
  have hN := ginT_nth hd hc hi
  have hD := ginT_drop hd hc hi
  have hE := ginT_eq hd hN ha
  have hZ := ginT_isZero hd hD
  have eD := gsiDropSub hg hd hs hc hi
  have eE := (gslEqSub hg hd hs hN ha).trans
    (gslCongEq hg (gslT_subN hg hd hs hN) (gslT_subN hg hd hs ha)
      ((gsiHdSub hg hd hs hD).trans (gsiCongHd hg (gslT_subN hg hd hs hD) eD)) (.refl (gslT_subN hg hd hs ha)))
  have eZ := (gslS_isZeroSub hg hd hs hD).trans (gslCongIsZero hg (gslT_subN hg hd hs hD) eD)
  exact (gslS_ifSub hg hd hs (ginT_false hd) hE hZ).trans
    (gslCongIf hg (gslS_falseSub hg hd hs) eE eZ (gslT_subB hg hd hs hZ))

end

/-! ## The bridge -/

section
variable {c i a : Tm}

/-- **`ginVarF · c · i · a = varOK c i a`** for closed `c i a : ℕ`. -/
theorem gsiVarBridge (hc : GinT c (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (hi : GinT i (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (ha : GinT a (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :
    GinE (ginAp3 ginVarF c i a) (ginVarOKI Examples.TT.emp c i a) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have h0 := ginT_emp
  have h1 := ginT_G1
  have h2 := ginT_G2
  have h3 := ginT_G3
  have hN0 := ginT_nat h0
  -- the substitutions `⟨c⟩`, `⟨c⟩↑`, `⟨c⟩↑↑`, `⟨i⟩`, `⟨i⟩↑`, `⟨a⟩`
  have hs0 := ginT_sgN h0 hc
  have hs1 := gslT_LN h0 h1 hs0
  have hs2 := gslT_LN h1 h2 hs1
  have hsw := ginT_sgN h0 hi
  have hsw1 := gslT_LN h0 h1 hsw
  have hsz := ginT_sgN h0 ha
  -- the body and the two inner abstractions
  have hbody : GinT (ginVarOKI ginG3 ginV3a ginV3b ginV3c) (TmS ginG3 (ginBo ginG3)) :=
    ginT_varOK h3 ginT_V3a ginT_V3b ginT_V3c
  have hL2 : GinT (Examples.TT.lamTm giG2 ginN2 (Examples.TT.boolTy ginG3) (ginVarOKI ginG3 ginV3a ginV3b ginV3c))
      (TmS giG2 (ginNB giG2)) := ginT_lam h2 (ginT_nat h2) (ginT_bool h3) hbody
  have hL1 := ginT_lam h1 (ginT_nat h1) (ginT_NB h2) hL2
  -- the first application: `ginVarF · c = λ i. (λ a. body)[⟨c⟩↑]`
  have eT1 := (gseS_piNSub h0 h1 hs0 (ginT_NB h2)).trans (gseCongPi h0 hN0 (ginNBSub h1 h2 hs1))
  have A1 := ginConvEq h0 (ginS_beta h0 hN0 (ginT_pi h1 (ginT_nat h1) (ginT_NB h2)) hL1 hc) eT1
  have A2 := gsiS_lamSubNB h0 h1 hs0 hL2
  have eF1 := A1.trans A2
  -- the inner abstraction under `⟨c⟩↑`
  have hL2' := ginConv h1 (ginT_tmSub h1 h2 (ginT_NB h2) hL2 hs1) (ginNBSub h1 h2 hs1)
  have A3 := gslS_lamSub h1 h2 hs1 hbody
  have hb1 := gslT_subB h2 h3 hs2 hbody
  -- the second application
  have B1 := gsiCongAplNB h0 eF1 hi
  have B2 := ginConvEq h0 (ginS_beta h0 hN0 (ginT_NB h1) hL2' hi) (ginNBSub h0 h1 hsw)
  have B3 := ginConvEq h0 (gslCongTmSub h0 h1 (ginT_NB h1) hsw A3) (ginNBSub h0 h1 hsw)
  have B4 := gslS_lamSub h0 h1 hsw hb1
  have eF2 := B1.trans (B2.trans (B3.trans B4))
  -- the third application
  have hb2 := gslT_subB h1 h2 hsw1 hb1
  have C1 := gslCongApl h0 eF2 (.refl ha) ha
  have C2 := ginConvEq h0 (ginS_beta h0 hN0 (ginT_bool h1) hb2 ha) (ginBoolSub h0 h1 hsz)
  -- the body under `⟨c⟩↑↑`: `varOK c[p][p] q[p] q`
  have hWc := gseT_WN h0 hc
  have hWWc := gseT_WN h1 hWc
  have hq0 := ginT_qN h0
  have hWq := gseT_WN h1 hq0
  have hq1 := ginT_qN h1
  have eVa : GinE (tmSub giG1 giG2 (giNatTy giG2) giVa (gslLN Examples.TT.emp giG1 (giSgN Examples.TT.emp c)))
      (gseWN Examples.TT.emp c) (TmS giG1 (giNatTy giG1)) :=
    (gseS_wkLiftN h0 h1 hs0 ginT_V1).trans (gseCongWN h0 (ginS_qN h0 hc))
  have e3a := (gseS_wkLiftN h1 h2 hs1 ginT_Va).trans (gseCongWN h1 eVa)
  have e3b := (gseS_wkLiftN h1 h2 hs1 ginT_Vb).trans (gseCongWN h1 (gslS_qLift h0 h1 hs0))
  have e3c := gslS_qLift h1 h2 hs1
  have D1 := (gsiVarOKSub h2 h3 hs2 ginT_V3a ginT_V3b ginT_V3c).trans
    (gsiCongVarOK h2 (gslT_subN h2 h3 hs2 ginT_V3a) (gslT_subN h2 h3 hs2 ginT_V3b) (gslT_subN h2 h3 hs2 ginT_V3c)
      e3a e3b e3c)
  -- under `⟨i⟩↑`: `varOK c[p] i[p]... ` and then at `⟨a⟩`
  have D2 := (ginConvEq h1 (gslCongTmSub h1 h2 (ginT_bool h2) hsw1 D1) (ginBoolSub h1 h2 hsw1)).trans
    ((gsiVarOKSub h1 h2 hsw1 hWWc hWq hq1).trans
      (gsiCongVarOK h1 (gslT_subN h1 h2 hsw1 hWWc) (gslT_subN h1 h2 hsw1 hWq) (gslT_subN h1 h2 hsw1 hq1)
        ((gseS_wkLiftN h0 h1 hsw hWc).trans (gseCongWN h0 (gseS_wkSgN h0 hN0 hc hi)))
        ((gseS_wkLiftN h0 h1 hsw hq0).trans (gseCongWN h0 (ginS_qN h0 hi)))
        (gslS_qLift h0 h1 hsw)))
  have hWi := gseT_WN h0 hi
  have D3 := (ginConvEq h0 (gslCongTmSub h0 h1 (ginT_bool h1) hsz D2) (ginBoolSub h0 h1 hsz)).trans
    ((gsiVarOKSub h0 h1 hsz hWc hWi hq0).trans
      (gsiCongVarOK h0 (gslT_subN h0 h1 hsz hWc) (gslT_subN h0 h1 hsz hWi) (gslT_subN h0 h1 hsz hq0)
        (gseS_wkSgN h0 hN0 hc ha) (gseS_wkSgN h0 hN0 hi ha) (ginS_qN h0 ha)))
  exact C1.trans (C2.trans D3)

/-- **Soundness with `ginVarF` applied**, for closed `c i a`:
`◇ ⊢ … : Id Bool (ginVarF · c · i · a) true → Id ℕ (nth c i) a`. -/
theorem gsiVarFSound (hc : GinT c (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (hi : GinT i (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (ha : GinT a (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :
    GinT (gseVarSound Examples.TT.emp c i a)
      (TmS Examples.TT.emp (gseArr Examples.TT.emp
        (giIdTy Examples.TT.emp (ginBo Examples.TT.emp) (ginAp3 ginVarF c i a) (ginTt Examples.TT.emp))
        (gseIdN Examples.TT.emp (ginNthI Examples.TT.emp c i) a))) := by
  have h0 := ginT_emp
  exact ginConv h0 (gseT_varSound h0 hc hi ha)
    (gseCongArr h0 (ginCongId h0 (ginT_bool h0) (gsiVarBridge hc hi ha).symm (.refl (ginT_true h0)))
      (.refl (gseIdN_fam.ty h0 (ginT_nth h0 hc hi) ha)))

/-- **Completeness with `ginVarF` applied**, for closed `c i a`:
`◇ ⊢ … : Id ℕ (nth c i) a → Id Bool (isZero (drop c i)) false → Id Bool (ginVarF · c · i · a) true`. -/
theorem gsiVarFComplete (hc : GinT c (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (hi : GinT i (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (ha : GinT a (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :
    GinT (gsiVCBody Examples.TT.emp c i a)
      (TmS Examples.TT.emp (gseArr Examples.TT.emp (gseIdN Examples.TT.emp (ginNthI Examples.TT.emp c i) a)
        (gseArr Examples.TT.emp
          (giIdTy Examples.TT.emp (ginBo Examples.TT.emp) (giIsZeroI Examples.TT.emp (ginDropI Examples.TT.emp c i))
            (ginFf Examples.TT.emp))
          (giIdTy Examples.TT.emp (ginBo Examples.TT.emp) (ginAp3 ginVarF c i a) (ginTt Examples.TT.emp))))) := by
  have h0 := ginT_emp
  have hB := ginT_bool h0
  exact ginConv h0 (gsiT_VCBody h0 hc hi ha)
    (gseCongArr h0 (.refl (gseIdN_fam.ty h0 (ginT_nth h0 hc hi) ha))
      (gseCongArr h0 (.refl (ginT_id h0 hB (ginT_isZero h0 (ginT_drop h0 hc hi)) (ginT_false h0)))
        (ginCongId h0 hB (gsiVarBridge hc hi ha).symm (.refl (ginT_true h0)))))

end

/-- **On quoted codes**: for every context `Γ`, index `i` and sort `A`, the
completeness theorem with `ginVarF` applied to `⌜Γ⌝`, `i`, `⌜A⌝`, the arguments
of `ginVar_check_iff`. -/
theorem gsiVarFComplete_code (Γ : Ctx) (i : Nat) (A : Srt) :
    GinT (gsiVCBody Examples.TT.emp (ginQuoteCtx Γ) (giNum Examples.TT.emp i) (ginQuoteSrt A))
      (TmS Examples.TT.emp (gseArr Examples.TT.emp
        (gseIdN Examples.TT.emp (ginNthI Examples.TT.emp (ginQuoteCtx Γ) (giNum Examples.TT.emp i)) (ginQuoteSrt A))
        (gseArr Examples.TT.emp
          (giIdTy Examples.TT.emp (ginBo Examples.TT.emp)
            (giIsZeroI Examples.TT.emp (ginDropI Examples.TT.emp (ginQuoteCtx Γ) (giNum Examples.TT.emp i)))
            (ginFf Examples.TT.emp))
          (giIdTy Examples.TT.emp (ginBo Examples.TT.emp)
            (ginAp3 ginVarF (ginQuoteCtx Γ) (giNum Examples.TT.emp i) (ginQuoteSrt A)) (ginTt Examples.TT.emp))))) :=
  gsiVarFComplete (ginT_num ginT_emp _) (ginT_num ginT_emp _) (ginT_num ginT_emp _)

end Gat
end TreeCalculus
