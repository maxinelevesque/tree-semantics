/-
# Symmetry of the internal code equality, proved inside the theory

The code equality `eq` of `GatSelfCheckSyn` (a double recursion into
`Π ℕ Bool`) is symmetric, as one derivable typing judgement of `giPres`:

  **`◇ ⊢ λ a. natrec P base step a : Π (a b : ℕ). Id Bool (eq a b) (eq b a)`**
  (`gseSym_typed`)

with the motive `P a = Π (b : ℕ). Id Bool (eq a b) (eq b a)`, a family of
Π-types over `ℕ` (natural by `gsePi_fam`). The proof is a double induction in
which every case closes by computation, so no `J` is used:

* `a = 0`: an inner `natrec` on `b`; at `b = 0` both sides are `eq 0 0`
  (`refl`), at `b = succ m` both are `false` (`eq 0 (succ m) = isZero (succ m)`
  and `eq (succ m) 0 = false`, `gseEqZS`, `gseEqS0`);
* `a = succ a'` with the hypothesis `h : Π b. Id Bool (eq a' b) (eq b a')`: an
  inner `natrec` on `b`; at `b = 0` both sides are `false`, and at
  `b = succ m` both sides compute one step, `eq (succ a') (succ m) = eq a' m`
  and `eq (succ m) (succ a') = eq m a'` (`gslEqSS`), so the case is the
  hypothesis applied, `h · m`, after weakening `h` under three binders.

The conversions are those of the natural families of `GatSelfEqLib`: the
inner motive is `Id Bool (eq (x[p]) q) (eq q (x[p]))` for the outer parameter
`x`, the outer motive `P`; `gseIndP` and `gseInd` do the bookkeeping.

* `gseSymP`, `gseSymBase`, `gseSymStep`, `gseSymRec`, `gseSymPf`, `gseSymTy`   the motive,
                                  the two cases, the induction, the proof term and its type
* `gseSymBase_typed`, `gseSymStep_typed`   the two cases
* **`gseSymRec_typed`**           `Γ ⊢ natrec … a : Π b. Id Bool (eq a b) (eq b a)` for every
                                  context `Γ` and every `a : Tm Γ ℕ`
* **`gseSym_typed`**, `gseSymTy_eq`, `gseSym_check`   the closed theorem, its type spelled out,
                                  a derivation accepted by `check`

Not proved here. Symmetry stated with the closed function `ginEqF2` in place of
the macro `eq` (`ginEqI`): the theorem is about the macro, and `gseBridge`
(`GatSelfEqDec`) relates the two for closed arguments only. As in `GatSelfSubRefl`, the theorem is internal; the Lean
lemmas that assemble its derivation are metatheory.
-/
import TreeCalculus.GatSelfEqLib

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- The motive `P a = Π (b : ℕ). Id Bool (eq a b) (eq b a)`. -/
abbrev gseSymP : Tm → Tm → Tm := gsePi gseSymF

/-! ## The base case `a = 0` -/

/-- `0[p]` over `G.ℕ`, the parameter of the inner induction. -/
def gseSymX0 (G : Tm) : Tm := gseWN G (giZero G)

/-- **The base**: `λ b. natrec (Id Bool (eq 0 q) (eq q 0)) (refl (eq 0 0)) (refl false) b`. -/
def gseSymBase (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gseSymF (giNE G) (gseSymX0 G) (qS G (giNatTy G)))
    (giRec (giNE G) (gseMP gseSymF (giNE G) (gseSymX0 G))
      (giRefl (giNE G) (ginBo (giNE G)) (ginEqI (giNE G) (giZero (giNE G)) (giZero (giNE G))))
      (giRefl (gseEP gseSymF (giNE G) (gseSymX0 G)) (ginBo (gseEP gseSymF (giNE G) (gseSymX0 G)))
        (ginFf (gseEP gseSymF (giNE G) (gseSymX0 G))))
      (qS G (giNatTy G)))

/-! ## The step `a = succ a'` -/

/-- The outer step context `G.ℕ.P`, the predecessor `a'` and the hypothesis `h`. -/
def gseSymE (G : Tm) : Tm := gseE gseSymP G
def gseSymA (G : Tm) : Tm := gsePV gseSymP G
def gseSymH (G : Tm) : Tm := qS (giNE G) (gseM gseSymP G)
/-- `G.ℕ.P.ℕ` (the `λ b`), and the parameter `(succ a')[p]` of the inner induction. -/
def gseSymY (G : Tm) : Tm := giNE (gseSymE G)
def gseSymX (G : Tm) : Tm := gseWN (gseSymE G) (giSucc (gseSymE G) (gseSymA G))
/-- The inner motive, its step context, and the predecessor `m` there. -/
def gseSymN (G : Tm) : Tm := gseMP gseSymF (gseSymY G) (gseSymX G)
def gseSymE3 (G : Tm) : Tm := gseEP gseSymF (gseSymY G) (gseSymX G)
def gseSymM (G : Tm) : Tm := gsePVP gseSymF (gseSymY G) (gseSymX G)
/-- `a'` weakened once, twice and three times. -/
def gseSymA1 (G : Tm) : Tm := gseWN (gseSymE G) (gseSymA G)
def gseSymA2 (G : Tm) : Tm := gseWN (gseSymY G) (gseSymA1 G)
def gseSymA3 (G : Tm) : Tm := gseWkN (giNE (gseSymY G)) (gseSymN G) (gseSymA2 G)
/-- `h` weakened three times, into the inner step context. -/
def gseSymH3 (G : Tm) : Tm :=
  gseWk (giNE (gseSymY G)) (gseSymN G) (gseSymP (giNE (gseSymY G)) (gseSymA2 G))
    (gseWk (gseSymY G) (giNatTy (gseSymY G)) (gseSymP (gseSymY G) (gseSymA1 G))
      (gseWk (gseSymE G) (giNatTy (gseSymE G)) (gseSymP (gseSymE G) (gseSymA G)) (gseSymH G)))

/-- **The step**: `λ b. natrec (Id Bool (eq (succ a') q) (eq q (succ a'))) (refl false) (h · m) b`. -/
def gseSymStep (G : Tm) : Tm :=
  Examples.TT.lamTm (gseSymE G) (giNatTy (gseSymE G))
    (gseSymF (gseSymY G) (gseSymX G) (qS (gseSymE G) (giNatTy (gseSymE G))))
    (giRec (gseSymY G) (gseSymN G) (giRefl (gseSymY G) (ginBo (gseSymY G)) (ginFf (gseSymY G)))
      (gseApl gseSymF (gseSymE3 G) (gseSymA3 G) (gseSymH3 G) (gseSymM G))
      (qS (gseSymE G) (giNatTy (gseSymE G))))

/-- **The induction** `natrec P base step n` over `G`. -/
def gseSymRec (G n : Tm) : Tm := giRec G (gseM gseSymP G) (gseSymBase G) (gseSymStep G) n

/-- **The proof term** and its type `Π (a b : ℕ). Id Bool (eq a b) (eq b a)` over `G`. -/
def gseSymPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gseSymP (giNE G) (qS G (giNatTy G))) (gseSymRec (giNE G) (qS G (giNatTy G)))
def gseSymTy (G : Tm) : Tm := gseAll2 gseSymF G

section
variable {G n : Tm}

theorem gseSymP_fam : GseFam gseSymP := gsePi_fam gseSymF_fam

theorem gseSymBase_typed (hG : GinT G Con) : GinT (gseSymBase G) (TmS G (gseSymP G (giZero G))) := by
  have hY := ginT_NE hG
  have hp := ginT_p hG (ginT_nat hG)
  have hx0 : GinT (gseSymX0 G) (TmS (giNE G) (giNatTy (giNE G))) := gseT_WN hG (ginT_zero hG)
  have ex0 : GinE (gseSymX0 G) (giZero (giNE G)) (TmS (giNE G) (giNatTy (giNE G))) := ginZeroSub hY hG hp
  have h0 := ginT_zero hY
  have hz : GinT (giRefl (giNE G) (ginBo (giNE G)) (ginEqI (giNE G) (giZero (giNE G)) (giZero (giNE G))))
      (TmS (giNE G) (gseSymF (giNE G) (gseSymX0 G) (giZero (giNE G)))) :=
    ginConv hY (ginT_refl hY (ginT_bool hY) (ginT_eq hY h0 h0))
      (.symm (gseSymF_fam.cong hY hx0 h0 ex0 (.refl h0)))
  have hE := gseT_EP gseSymF_fam hY hx0
  have hm := gseT_PVP gseSymF_fam hY hx0
  have hxw := gseT_XW gseSymF_fam hY hx0
  have exw : GinE (gseXW gseSymF (giNE G) (gseSymX0 G)) (giZero (gseEP gseSymF (giNE G) (gseSymX0 G)))
      (TmS (gseEP gseSymF (giNE G) (gseSymX0 G)) (giNatTy (gseEP gseSymF (giNE G) (gseSymX0 G)))) :=
    gseWkZero (ginT_NE hY) (gseT_MP gseSymF_fam hY hx0) (gseWkZero hY (ginT_nat hY) ex0)
  have hsm := ginT_succ hE hm
  have h0E := ginT_zero hE
  have hs : GinT (giRefl (gseEP gseSymF (giNE G) (gseSymX0 G)) (ginBo (gseEP gseSymF (giNE G) (gseSymX0 G)))
        (ginFf (gseEP gseSymF (giNE G) (gseSymX0 G))))
      (TmS (gseEP gseSymF (giNE G) (gseSymX0 G))
        (gseSymF (gseEP gseSymF (giNE G) (gseSymX0 G)) (gseXW gseSymF (giNE G) (gseSymX0 G))
          (giSucc (gseEP gseSymF (giNE G) (gseSymX0 G)) (gsePVP gseSymF (giNE G) (gseSymX0 G))))) :=
    ginConv hE (ginT_refl hE (ginT_bool hE) (ginT_false hE))
      (.symm ((gseSymF_fam.cong hE hxw hsm exw (.refl hsm)).trans
        (ginCongId hE (ginT_bool hE) (gseEqZS hE hm) (gseEqS0 hE hm))))
  exact ginT_lam hG (ginT_nat hG) (gseSymF_fam.ty hY hx0 (ginT_qN hG))
    (gseIndP gseSymF_fam hY hx0 hz hs (ginT_qN hG))

theorem gseSymStep_typed (hG : GinT G Con) :
    GinT (gseSymStep G) (TmS (gseSymE G) (gseSymP (gseSymE G) (giSucc (gseSymE G) (gseSymA G)))) := by
  have hE : GinT (gseSymE G) Con := gseT_E gseSymP_fam hG
  have ha : GinT (gseSymA G) (TmS (gseSymE G) (giNatTy (gseSymE G))) := gseT_PV gseSymP_fam hG
  have hh : GinT (gseSymH G) (TmS (gseSymE G) (gseSymP (gseSymE G) (gseSymA G))) := gseInd_hyp gseSymP_fam hG
  have hY : GinT (gseSymY G) Con := ginT_NE hE
  have hYN := ginT_NE hY
  have hx : GinT (gseSymX G) (TmS (gseSymY G) (giNatTy (gseSymY G))) := gseT_WN hE (ginT_succ hE ha)
  have ha1 : GinT (gseSymA1 G) (TmS (gseSymY G) (giNatTy (gseSymY G))) := gseT_WN hE ha
  have ex : GinE (gseSymX G) (giSucc (gseSymY G) (gseSymA1 G)) (TmS (gseSymY G) (giNatTy (gseSymY G))) :=
    gseWkSucc hE (ginT_nat hE) ha (.refl (ginT_succ hE ha))
  -- the inner base
  have h0 := ginT_zero hY
  have hz : GinT (giRefl (gseSymY G) (ginBo (gseSymY G)) (ginFf (gseSymY G)))
      (TmS (gseSymY G) (gseSymF (gseSymY G) (gseSymX G) (giZero (gseSymY G)))) :=
    ginConv hY (ginT_refl hY (ginT_bool hY) (ginT_false hY))
      (.symm (ginCongId hY (ginT_bool hY)
        ((gslCongEq hY hx h0 ex (.refl h0)).trans (gseEqS0 hY ha1))
        ((gslCongEq hY h0 hx (.refl h0) ex).trans (gseEqZS hY ha1))))
  -- the inner step
  have hN : GinT (gseSymN G) (Ty (giNE (gseSymY G))) := gseT_MP gseSymF_fam hY hx
  have hE3 : GinT (gseSymE3 G) Con := gseT_EP gseSymF_fam hY hx
  have hm : GinT (gseSymM G) (TmS (gseSymE3 G) (giNatTy (gseSymE3 G))) := gseT_PVP gseSymF_fam hY hx
  have ha2 : GinT (gseSymA2 G) (TmS (giNE (gseSymY G)) (giNatTy (giNE (gseSymY G)))) := gseT_WN hY ha1
  have ha3 : GinT (gseSymA3 G) (TmS (gseSymE3 G) (giNatTy (gseSymE3 G))) := gseT_wkN hYN hN ha2
  have exw : GinE (gseXW gseSymF (gseSymY G) (gseSymX G)) (giSucc (gseSymE3 G) (gseSymA3 G))
      (TmS (gseSymE3 G) (giNatTy (gseSymE3 G))) :=
    gseWkSucc hYN hN ha2 (gseWkSucc hY (ginT_nat hY) ha1 ex)
  have hh1 := gseT_wkF gseSymP_fam hE (ginT_nat hE) ha hh
  have hh2 := gseT_wkF gseSymP_fam hY (ginT_nat hY) ha1 hh1
  have hh3 : GinT (gseSymH3 G) (TmS (gseSymE3 G) (gseSymP (gseSymE3 G) (gseSymA3 G))) :=
    gseT_wkF gseSymP_fam hYN hN ha2 hh2
  have happ := gseApPi gseSymF_fam hE3 ha3 hh3 hm
  have hxw := gseT_XW gseSymF_fam hY hx
  have hsm := ginT_succ hE3 hm
  have hs : GinT (gseApl gseSymF (gseSymE3 G) (gseSymA3 G) (gseSymH3 G) (gseSymM G))
      (TmS (gseSymE3 G) (gseSymF (gseSymE3 G) (gseXW gseSymF (gseSymY G) (gseSymX G))
        (giSucc (gseSymE3 G) (gseSymM G)))) :=
    ginConv hE3 happ
      (.symm ((gseSymF_fam.cong hE3 hxw hsm exw (.refl hsm)).trans
        (ginCongId hE3 (ginT_bool hE3) (gslEqSS hE3 ha3 hm) (gslEqSS hE3 hm ha3))))
  exact ginT_lam hE (ginT_nat hE) (gseSymF_fam.ty hY hx (ginT_qN hE))
    (gseIndP gseSymF_fam hY hx hz hs (ginT_qN hE))

/-- **Symmetry, over any context**: `Γ ⊢ natrec … n : Π b. Id Bool (eq n b) (eq b n)`. -/
theorem gseSymRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gseSymRec G n) (TmS G (gseSymP G n)) :=
  gseInd gseSymP_fam hG (gseSymBase_typed hG) (gseSymStep_typed hG) hn

theorem gseSymPf_typedG (hG : GinT G Con) : GinT (gseSymPf G) (TmS G (gseSymTy G)) :=
  ginT_lam hG (ginT_nat hG) (gseSymP_fam.ty (ginT_NE hG) (ginT_qN hG))
    (gseSymRec_typed (ginT_NE hG) (ginT_qN hG))

end

/-- **Symmetry of the code equality, inside the theory**:
`◇ ⊢ λ a. natrec … : Π (a b : ℕ). Id Bool (eq a b) (eq b a)`. -/
theorem gseSym_typed :
    GinT (gseSymPf Examples.TT.emp) (TmS Examples.TT.emp (gseSymTy Examples.TT.emp)) :=
  gseSymPf_typedG ginT_emp

/-- The type, spelled out with the variables `a = q[p]`, `b = q` of `◇.ℕ.ℕ`. -/
theorem gseSymTy_eq : gseSymTy Examples.TT.emp =
    Examples.TT.piTy Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1
      (giIdTy giG2 (ginBo giG2) (ginEqI giG2 giVa giVb) (ginEqI giG2 giVb giVa))) := rfl

theorem gseSym_check :
    ∃ d, check giPres (.tm [] (gseSymPf Examples.TT.emp) (TmS Examples.TT.emp (gseSymTy Examples.TT.emp))) d =
      true :=
  check_complete gseSym_typed

end Gat
end TreeCalculus
