/-
# The internal code equality decides identity, proved inside the theory

Three closed derivable judgements of `giPres` about the code equality `eq` of
`GatSelfCheckSyn`, and a bridge to the closed function `ginEqF2`:

* **the decision property** (`gseDec_typed`):
  `◇ ⊢ λ a. natrec … : Π (a b : ℕ). Id Bool (eq a b) true → Id ℕ a b`;
* **its converse** (`gseCmp_typed`):
  `◇ ⊢ λ a b e. J … : Π (a b : ℕ). Id ℕ a b → Id Bool (eq a b) true`;
* **transitivity** (`gseTrans_typed`), in the form a checker uses:
  `◇ ⊢ … : Π (a b c : ℕ). Id Bool (eq a b) true → Id Bool (eq b c) true → Id Bool (eq a c) true`;
* **the bridge** (`gseBridge`): for all closed `a b : ℕ`, `ginEqF2 · a · b = eq a b`,
  judgementally (two β-steps and the substitution law of `eq`).

With reflexivity (`gslRefl_typed`) and symmetry (`gseSym_typed`), `eq` is,
inside the theory, the characteristic function of `Id ℕ`.

**The decision property** is a double induction with the motive
`P a = Π (b : ℕ). Id Bool (eq a b) true → Id ℕ a b` (natural by `gsePi_fam`
and `gseArrF_fam`). Its four cases:
* `(0, 0)`: `λ e. refl 0`;
* `(0, succ m)` and `(succ a', 0)`: the hypothesis computes to
  `Id Bool false true` (`eq 0 (succ m) = isZero (succ m) = false`,
  `eq (succ a') 0 = false`), and ex falso (`gseExN`, a `J` along it with
  `y ↦ if y then d else c`) gives any `Id ℕ c d`;
* `(succ a', succ m)`: the hypothesis computes to `Id Bool (eq a' m) true`;
  the induction hypothesis `h`, weakened under four binders, applied to `m` and
  to it gives `Id ℕ a' m`, and `ap succ` (a `J`, `gseTrN`) gives
  `Id ℕ (succ a') (succ m)`.
**The converse** is one `J`: along `e : Id ℕ a b`, transport reflexivity
`Id Bool (eq a a) true` (`gslRRec`) in the family `y ↦ Id Bool (eq a y) true`.
**Transitivity**: the decision property turns the two hypotheses into
`Id ℕ a b` and `Id ℕ b c`, a `J` composes them (`gseTrnN`), and the converse
turns `Id ℕ a c` back.

* `gseDecF`, `gseDecP`, `gseDecBase`, `gseDecStep`, `gseDecRec`, `gseDecPf`, `gseDecTy`
                                  the decision property
* **`gseDecRec_typed`**, **`gseDecAp`**, `gseT_decAp`   over any context: `natrec … a : P a`, and
                                  its application `Id ℕ a b` to a proof of `Id Bool (eq a b) true`
* `gseCmpF`, `gseCmpBody`, **`gseT_cmpBody`**, `gseCmpPf`   the converse
* `gseTrnN`, `gseT_trnN`          transitivity of `Id ℕ`, a `J`
* `gseTrF`, `gseTransPf`          transitivity of `eq`
* **`gseDec_typed`**, **`gseCmp_typed`**, **`gseTrans_typed`**, `gseDec_check`   the closed theorems
* **`gseBridge`**                 `ginEqF2 · a · b = eq a b`

Not proved here. Statements are about the macro `eq` applied to terms; the
bridge relates it to `ginEqF2` for closed arguments only (not under binders,
so the closed theorems are not restated with `ginEqF2` inside). Symmetry of
`Id ℕ` itself, and anything about unpairing or lookup (`GatSelfEqVar` uses
the decision property for the variable rule).
-/
import TreeCalculus.GatSelfEqLib

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `Id Bool (eq a b) true → Id ℕ a b`, and `Π b` of it. -/
abbrev gseDecF : Tm → Tm → Tm → Tm := gseArrF gseEqT gseIdN
abbrev gseDecP : Tm → Tm → Tm := gsePi gseDecF

theorem gseDecF_fam : GseFam2 gseDecF := gseArrF_fam gseEqT_fam gseIdN_fam
theorem gseDecP_fam : GseFam gseDecP := gsePi_fam gseDecF_fam

/-! ## The base case `a = 0` -/

def gseDecX0 (G : Tm) : Tm := gseWN G (giZero G)
/-- The inner base `λ e. refl 0`, over `Y = G.ℕ`. -/
def gseDecZ0 (Y x : Tm) : Tm :=
  gseLamA Y (gseEqT Y x (giZero Y)) (gseIdN Y x (giZero Y))
    (giRefl (ext Y (gseEqT Y x (giZero Y))) (giNatTy (ext Y (gseEqT Y x (giZero Y))))
      (giZero (ext Y (gseEqT Y x (giZero Y)))))
/-- The inner step `λ e. exfalso e` (case `(0, succ m)`), over `E₂ = Y.ℕ.N`. -/
def gseDecS0 (E xw m : Tm) : Tm :=
  gseLamA E (gseEqT E xw (giSucc E m)) (gseIdN E xw (giSucc E m))
    (gseExN (ext E (gseEqT E xw (giSucc E m))) (gseWkN E (gseEqT E xw (giSucc E m)) xw)
      (gseWkN E (gseEqT E xw (giSucc E m)) (giSucc E m)) (qS E (gseEqT E xw (giSucc E m))))

def gseDecBase (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gseDecF (giNE G) (gseDecX0 G) (qS G (giNatTy G)))
    (giRec (giNE G) (gseMP gseDecF (giNE G) (gseDecX0 G)) (gseDecZ0 (giNE G) (gseDecX0 G))
      (gseDecS0 (gseEP gseDecF (giNE G) (gseDecX0 G)) (gseXW gseDecF (giNE G) (gseDecX0 G))
        (gsePVP gseDecF (giNE G) (gseDecX0 G)))
      (qS G (giNatTy G)))

/-! ## The step `a = succ a'` -/

def gseDecE (G : Tm) : Tm := gseE gseDecP G
def gseDecA (G : Tm) : Tm := gsePV gseDecP G
def gseDecH (G : Tm) : Tm := qS (giNE G) (gseM gseDecP G)
def gseDecY (G : Tm) : Tm := giNE (gseDecE G)
def gseDecX (G : Tm) : Tm := gseWN (gseDecE G) (giSucc (gseDecE G) (gseDecA G))
def gseDecN (G : Tm) : Tm := gseMP gseDecF (gseDecY G) (gseDecX G)
def gseDecE3 (G : Tm) : Tm := gseEP gseDecF (gseDecY G) (gseDecX G)
def gseDecM (G : Tm) : Tm := gsePVP gseDecF (gseDecY G) (gseDecX G)
def gseDecXW (G : Tm) : Tm := gseXW gseDecF (gseDecY G) (gseDecX G)
def gseDecA1 (G : Tm) : Tm := gseWN (gseDecE G) (gseDecA G)
def gseDecA2 (G : Tm) : Tm := gseWN (gseDecY G) (gseDecA1 G)
def gseDecA3 (G : Tm) : Tm := gseWkN (giNE (gseDecY G)) (gseDecN G) (gseDecA2 G)
def gseDecH3 (G : Tm) : Tm :=
  gseWk (giNE (gseDecY G)) (gseDecN G) (gseDecP (giNE (gseDecY G)) (gseDecA2 G))
    (gseWk (gseDecY G) (giNatTy (gseDecY G)) (gseDecP (gseDecY G) (gseDecA1 G))
      (gseWk (gseDecE G) (giNatTy (gseDecE G)) (gseDecP (gseDecE G) (gseDecA G)) (gseDecH G)))

/-- The inner base `λ e. exfalso e` (case `(succ a', 0)`), over `Y`. -/
def gseDecZ1 (Y x : Tm) : Tm :=
  gseLamA Y (gseEqT Y x (giZero Y)) (gseIdN Y x (giZero Y))
    (gseExN (ext Y (gseEqT Y x (giZero Y))) (gseWkN Y (gseEqT Y x (giZero Y)) x)
      (gseWkN Y (gseEqT Y x (giZero Y)) (giZero Y)) (qS Y (gseEqT Y x (giZero Y))))

/-- The domain `Id Bool (eq (x[p][p]) (succ m)) true` of the inner step, its context `W`,
and `a'`, `m`, `h` weakened into `W`. -/
def gseDecD (G : Tm) : Tm := gseEqT (gseDecE3 G) (gseDecXW G) (giSucc (gseDecE3 G) (gseDecM G))
def gseDecW (G : Tm) : Tm := ext (gseDecE3 G) (gseDecD G)
def gseDecA4 (G : Tm) : Tm := gseWkN (gseDecE3 G) (gseDecD G) (gseDecA3 G)
def gseDecM4 (G : Tm) : Tm := gseWkN (gseDecE3 G) (gseDecD G) (gseDecM G)
def gseDecH4 (G : Tm) : Tm := gseWk (gseDecE3 G) (gseDecD G) (gseDecP (gseDecE3 G) (gseDecA3 G)) (gseDecH3 G)
/-- `h · m · e : Id ℕ a' m` in `W`. -/
def gseDecP0 (G : Tm) : Tm :=
  gseAplA (gseDecW G) (gseEqT (gseDecW G) (gseDecA4 G) (gseDecM4 G)) (gseIdN (gseDecW G) (gseDecA4 G) (gseDecM4 G))
    (gseApl gseDecF (gseDecW G) (gseDecA4 G) (gseDecH4 G) (gseDecM4 G)) (qS (gseDecE3 G) (gseDecD G))
/-- `ap succ (h · m · e) : Id ℕ (succ a') (succ m)`. -/
def gseDecAp1 (G : Tm) : Tm :=
  gseTrN (gseDecW G) (giNatTy (gseDecW G)) (gseDecA4 G)
    (gseAtN (gseDecW G) (giNatTy (gseDecW G)) (gseSq (gseDecW G)) (gseDecA4 G)) (gseSq (gseDecW G))
    (giRefl (gseDecW G) (giNatTy (gseDecW G))
      (gseAtN (gseDecW G) (giNatTy (gseDecW G)) (gseSq (gseDecW G)) (gseDecA4 G)))
    (gseDecM4 G) (gseDecP0 G)
/-- The inner step `λ e. ap succ (h · m · e)`. -/
def gseDecS1 (G : Tm) : Tm :=
  gseLamA (gseDecE3 G) (gseDecD G) (gseIdN (gseDecE3 G) (gseDecXW G) (giSucc (gseDecE3 G) (gseDecM G)))
    (gseDecAp1 G)

def gseDecStep (G : Tm) : Tm :=
  Examples.TT.lamTm (gseDecE G) (giNatTy (gseDecE G))
    (gseDecF (gseDecY G) (gseDecX G) (qS (gseDecE G) (giNatTy (gseDecE G))))
    (giRec (gseDecY G) (gseDecN G) (gseDecZ1 (gseDecY G) (gseDecX G)) (gseDecS1 G)
      (qS (gseDecE G) (giNatTy (gseDecE G))))

/-- **The induction** and the closed proof term. -/
def gseDecRec (G n : Tm) : Tm := giRec G (gseM gseDecP G) (gseDecBase G) (gseDecStep G) n
def gseDecPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gseDecP (giNE G) (qS G (giNatTy G))) (gseDecRec (giNE G) (qS G (giNatTy G)))
def gseDecTy (G : Tm) : Tm := gseAll2 gseDecF G

/-- **The decision property applied**: `Id ℕ a b` from `e : Id Bool (eq a b) true`, over `X`. -/
def gseDecAp (X a b e : Tm) : Tm :=
  gseAplA X (gseEqT X a b) (gseIdN X a b) (gseApl gseDecF X a (gseDecRec X a) b) e

section
variable {G X a b c n e e₁ e₂ : Tm}

theorem gseDecBase_typed (hG : GinT G Con) : GinT (gseDecBase G) (TmS G (gseDecP G (giZero G))) := by
  have hY := ginT_NE hG
  have hx0 : GinT (gseDecX0 G) (TmS (giNE G) (giNatTy (giNE G))) := gseT_WN hG (ginT_zero hG)
  have ex0 : GinE (gseDecX0 G) (giZero (giNE G)) (TmS (giNE G) (giNatTy (giNE G))) :=
    ginZeroSub hY hG (ginT_p hG (ginT_nat hG))
  have h0 := ginT_zero hY
  -- (0, 0): λ e. refl 0
  have hA0 := gseEqT_fam.ty hY hx0 h0
  have hW0 := ginT_ext hY hA0
  have hz : GinT (gseDecZ0 (giNE G) (gseDecX0 G)) (TmS (giNE G) (gseDecF (giNE G) (gseDecX0 G) (giZero (giNE G)))) :=
    gseT_lamA hY hA0 (gseIdN_fam.ty hY hx0 h0)
      (ginConv hW0 (ginT_refl hW0 (ginT_nat hW0) (ginT_zero hW0))
        (.symm ((gseIdN_fam.sub hW0 hY (ginT_p hY hA0) hx0 h0).trans
          (gseIdN_fam.cong hW0 (gseT_wkN hY hA0 hx0) (gseT_wkN hY hA0 h0) (gseWkZero hY hA0 ex0)
            (gseWkZero hY hA0 (.refl h0))))))
  -- (0, succ m): λ e. exfalso e
  have hE := gseT_EP gseDecF_fam hY hx0
  have hm := gseT_PVP gseDecF_fam hY hx0
  have hxw := gseT_XW gseDecF_fam hY hx0
  have exw : GinE (gseXW gseDecF (giNE G) (gseDecX0 G)) (giZero (gseEP gseDecF (giNE G) (gseDecX0 G)))
      (TmS (gseEP gseDecF (giNE G) (gseDecX0 G)) (giNatTy (gseEP gseDecF (giNE G) (gseDecX0 G)))) :=
    gseWkZero (ginT_NE hY) (gseT_MP gseDecF_fam hY hx0) (gseWkZero hY (ginT_nat hY) ex0)
  have hsm := ginT_succ hE hm
  have hA1 := gseEqT_fam.ty hE hxw hsm
  have hW := ginT_ext hE hA1
  have hp := ginT_p hE hA1
  have hxw' := gseT_wkN hE hA1 hxw
  have hsm' := gseT_wkN hE hA1 hsm
  have hm' := gseT_wkN hE hA1 hm
  have he :=
    ginConv hW (ginT_q hE hA1)
      ((gseEqT_fam.sub hW hE hp hxw hsm).trans
        (ginCongId hW (ginT_bool hW)
          ((gslCongEq hW hxw' hsm' (gseWkZero hE hA1 exw) (gseWkSucc hE hA1 hm (.refl hsm))).trans
            (gseEqZS hW hm'))
          (.refl (ginT_true hW))))
  have hs : GinT (gseDecS0 (gseEP gseDecF (giNE G) (gseDecX0 G)) (gseXW gseDecF (giNE G) (gseDecX0 G))
        (gsePVP gseDecF (giNE G) (gseDecX0 G)))
      (TmS (gseEP gseDecF (giNE G) (gseDecX0 G))
        (gseDecF (gseEP gseDecF (giNE G) (gseDecX0 G)) (gseXW gseDecF (giNE G) (gseDecX0 G))
          (giSucc (gseEP gseDecF (giNE G) (gseDecX0 G)) (gsePVP gseDecF (giNE G) (gseDecX0 G))))) :=
    gseT_lamA hE hA1 (gseIdN_fam.ty hE hxw hsm)
      (ginConv hW (gseT_exN hW hxw' hsm' he) (.symm (gseIdN_fam.sub hW hE hp hxw hsm)))
  exact ginT_lam hG (ginT_nat hG) (gseDecF_fam.ty hY hx0 (ginT_qN hG))
    (gseIndP gseDecF_fam hY hx0 hz hs (ginT_qN hG))

theorem gseDecStep_typed (hG : GinT G Con) :
    GinT (gseDecStep G) (TmS (gseDecE G) (gseDecP (gseDecE G) (giSucc (gseDecE G) (gseDecA G)))) := by
  have hE : GinT (gseDecE G) Con := gseT_E gseDecP_fam hG
  have ha : GinT (gseDecA G) (TmS (gseDecE G) (giNatTy (gseDecE G))) := gseT_PV gseDecP_fam hG
  have hh : GinT (gseDecH G) (TmS (gseDecE G) (gseDecP (gseDecE G) (gseDecA G))) := gseInd_hyp gseDecP_fam hG
  have hY : GinT (gseDecY G) Con := ginT_NE hE
  have hYN := ginT_NE hY
  have hx : GinT (gseDecX G) (TmS (gseDecY G) (giNatTy (gseDecY G))) := gseT_WN hE (ginT_succ hE ha)
  have ha1 : GinT (gseDecA1 G) (TmS (gseDecY G) (giNatTy (gseDecY G))) := gseT_WN hE ha
  have ex : GinE (gseDecX G) (giSucc (gseDecY G) (gseDecA1 G)) (TmS (gseDecY G) (giNatTy (gseDecY G))) :=
    gseWkSucc hE (ginT_nat hE) ha (.refl (ginT_succ hE ha))
  -- (succ a', 0): λ e. exfalso e
  have h0 := ginT_zero hY
  have hA0 := gseEqT_fam.ty hY hx h0
  have hW0 := ginT_ext hY hA0
  have hp0 := ginT_p hY hA0
  have hx' := gseT_wkN hY hA0 hx
  have h0' := gseT_wkN hY hA0 h0
  have ha1' := gseT_wkN hY hA0 ha1
  have he0 :=
    ginConv hW0 (ginT_q hY hA0)
      ((gseEqT_fam.sub hW0 hY hp0 hx h0).trans
        (ginCongId hW0 (ginT_bool hW0)
          ((gslCongEq hW0 hx' h0' (gseWkSucc hY hA0 ha1 ex) (gseWkZero hY hA0 (.refl h0))).trans
            (gseEqS0 hW0 ha1'))
          (.refl (ginT_true hW0))))
  have hz : GinT (gseDecZ1 (gseDecY G) (gseDecX G))
      (TmS (gseDecY G) (gseDecF (gseDecY G) (gseDecX G) (giZero (gseDecY G)))) :=
    gseT_lamA hY hA0 (gseIdN_fam.ty hY hx h0)
      (ginConv hW0 (gseT_exN hW0 hx' h0' he0) (.symm (gseIdN_fam.sub hW0 hY hp0 hx h0)))
  -- (succ a', succ m): λ e. ap succ (h · m · e)
  have hN : GinT (gseDecN G) (Ty (giNE (gseDecY G))) := gseT_MP gseDecF_fam hY hx
  have hE3 : GinT (gseDecE3 G) Con := gseT_EP gseDecF_fam hY hx
  have hm : GinT (gseDecM G) (TmS (gseDecE3 G) (giNatTy (gseDecE3 G))) := gseT_PVP gseDecF_fam hY hx
  have hxw : GinT (gseDecXW G) (TmS (gseDecE3 G) (giNatTy (gseDecE3 G))) := gseT_XW gseDecF_fam hY hx
  have ha2 : GinT (gseDecA2 G) (TmS (giNE (gseDecY G)) (giNatTy (giNE (gseDecY G)))) := gseT_WN hY ha1
  have ha3 : GinT (gseDecA3 G) (TmS (gseDecE3 G) (giNatTy (gseDecE3 G))) := gseT_wkN hYN hN ha2
  have exw : GinE (gseDecXW G) (giSucc (gseDecE3 G) (gseDecA3 G)) (TmS (gseDecE3 G) (giNatTy (gseDecE3 G))) :=
    gseWkSucc hYN hN ha2 (gseWkSucc hY (ginT_nat hY) ha1 ex)
  have hh1 := gseT_wkF gseDecP_fam hE (ginT_nat hE) ha hh
  have hh2 := gseT_wkF gseDecP_fam hY (ginT_nat hY) ha1 hh1
  have hh3 : GinT (gseDecH3 G) (TmS (gseDecE3 G) (gseDecP (gseDecE3 G) (gseDecA3 G))) :=
    gseT_wkF gseDecP_fam hYN hN ha2 hh2
  have hsm := ginT_succ hE3 hm
  have hD : GinT (gseDecD G) (Ty (gseDecE3 G)) := gseEqT_fam.ty hE3 hxw hsm
  have hW : GinT (gseDecW G) Con := ginT_ext hE3 hD
  have hp := ginT_p hE3 hD
  have ha4 : GinT (gseDecA4 G) (TmS (gseDecW G) (giNatTy (gseDecW G))) := gseT_wkN hE3 hD ha3
  have hm4 : GinT (gseDecM4 G) (TmS (gseDecW G) (giNatTy (gseDecW G))) := gseT_wkN hE3 hD hm
  have hh4 : GinT (gseDecH4 G) (TmS (gseDecW G) (gseDecP (gseDecW G) (gseDecA4 G))) :=
    gseT_wkF gseDecP_fam hE3 hD ha3 hh3
  have exw4 := gseWkSucc hE3 hD ha3 exw
  have esm4 := gseWkSucc hE3 hD hm (.refl hsm)
  have hxw4 := gseT_wkN hE3 hD hxw
  have hsm4 := gseT_wkN hE3 hD hsm
  have he : GinT (qS (gseDecE3 G) (gseDecD G)) (TmS (gseDecW G) (gseEqT (gseDecW G) (gseDecA4 G) (gseDecM4 G))) :=
    ginConv hW (ginT_q hE3 hD)
      ((gseEqT_fam.sub hW hE3 hp hxw hsm).trans
        ((gseEqT_fam.cong hW hxw4 hsm4 exw4 esm4).trans
          (ginCongId hW (ginT_bool hW) (gslEqSS hW ha4 hm4) (.refl (ginT_true hW)))))
  have hp0 : GinT (gseDecP0 G) (TmS (gseDecW G) (gseIdN (gseDecW G) (gseDecA4 G) (gseDecM4 G))) :=
    gseT_aplA hW (gseEqT_fam.ty hW ha4 hm4) (gseIdN_fam.ty hW ha4 hm4)
      (gseApPi gseDecF_fam hW ha4 hh4 hm4) he
  have hsq := gseT_sq hW
  have hc := gseT_atN hW (ginT_nat hW) hsq ha4
  have hap : GinT (gseDecAp1 G) (TmS (gseDecW G) (giIdTy (gseDecW G) (giNatTy (gseDecW G))
      (gseAtN (gseDecW G) (giNatTy (gseDecW G)) (gseSq (gseDecW G)) (gseDecA4 G))
      (gseAtN (gseDecW G) (giNatTy (gseDecW G)) (gseSq (gseDecW G)) (gseDecM4 G)))) :=
    gseT_trN hW (ginT_nat hW) ha4 hc hsq (ginT_refl hW (ginT_nat hW) hc) hm4 hp0
  have hs : GinT (gseDecS1 G) (TmS (gseDecE3 G)
      (gseDecF (gseDecE3 G) (gseDecXW G) (giSucc (gseDecE3 G) (gseDecM G)))) :=
    gseT_lamA hE3 hD (gseIdN_fam.ty hE3 hxw hsm)
      (ginConv hW hap
        ((ginCongId hW (ginT_nat hW) (gseAtSucc hW ha4) (gseAtSucc hW hm4)).trans
          (.symm ((gseIdN_fam.sub hW hE3 hp hxw hsm).trans (gseIdN_fam.cong hW hxw4 hsm4 exw4 esm4)))))
  exact ginT_lam hE (ginT_nat hE) (gseDecF_fam.ty hY hx (ginT_qN hE))
    (gseIndP gseDecF_fam hY hx hz hs (ginT_qN hE))

/-- **The decision property, over any context**: `Γ ⊢ natrec … n : Π b. Id Bool (eq n b) true → Id ℕ n b`. -/
theorem gseDecRec_typed (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gseDecRec G n) (TmS G (gseDecP G n)) :=
  gseInd gseDecP_fam hG (gseDecBase_typed hG) (gseDecStep_typed hG) hn

/-- **The decision property applied**: `X ⊢ gseDecAp a b e : Id ℕ a b`. -/
theorem gseT_decAp (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (he : GinT e (TmS X (gseEqT X a b))) : GinT (gseDecAp X a b e) (TmS X (gseIdN X a b)) :=
  gseT_aplA hX (gseEqT_fam.ty hX ha hb) (gseIdN_fam.ty hX ha hb)
    (gseApPi gseDecF_fam hX ha (gseDecRec_typed hX ha) hb) he

theorem gseDecPf_typedG (hG : GinT G Con) : GinT (gseDecPf G) (TmS G (gseDecTy G)) :=
  ginT_lam hG (ginT_nat hG) (gseDecP_fam.ty (ginT_NE hG) (ginT_qN hG))
    (gseDecRec_typed (ginT_NE hG) (ginT_qN hG))

end

/-! ## The converse -/

/-- `Id ℕ a b → Id Bool (eq a b) true`. -/
abbrev gseCmpF : Tm → Tm → Tm → Tm := gseArrF gseIdN gseEqT

/-- **The converse**: `J` along `e : Id ℕ a b` of reflexivity in `y ↦ Id Bool (eq a y) true`. -/
def gseCmpBody (X a b e : Tm) : Tm := gseTrB X (giNatTy X) a (gseEqA X a) true (gslRRec X a) b e

/-- `λ a b e. J …` over `G`. -/
def gseCmpPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gsePi gseCmpF (giNE G) (qS G (giNatTy G)))
    (Examples.TT.lamTm (giNE G) (giNatTy (giNE G))
      (gseCmpF (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
      (gseLamA (giNE (giNE G))
        (gseIdN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
        (gseEqT (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
        (gseCmpBody
          (ext (giNE (giNE G))
            (gseIdN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G)))))
          (gseWkN (giNE (giNE G))
            (gseIdN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
            (gseWN (giNE G) (qS G (giNatTy G))))
          (gseWkN (giNE (giNE G))
            (gseIdN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
            (qS (giNE G) (giNatTy (giNE G))))
          (qS (giNE (giNE G))
            (gseIdN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))))))
def gseCmpTy (G : Tm) : Tm := gseAll2 gseCmpF G

section
variable {G X a b c e p₁ p₂ : Tm}

/-- **The converse, over any context**: `X ⊢ J … : Id Bool (eq a b) true` from `e : Id ℕ a b`. -/
theorem gseT_cmpBody (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (he : GinT e (TmS X (gseIdN X a b))) : GinT (gseCmpBody X a b e) (TmS X (gseEqT X a b)) := by
  have hN := ginT_nat hX
  have hB := ginT_bool hX
  have hd : GinT (gslRRec X a)
      (TmS X (giIdTy X (ginBo X) (gseAtB X (giNatTy X) (gseEqA X a) a) (ginBLit X true))) :=
    ginConv hX (gslRRec_typed hX ha) (ginCongId hX hB (.symm (gseAtEq hX ha ha)) (.refl (ginT_true hX)))
  exact ginConv hX (gseT_trB hX hN ha (gseT_eqA hX ha) true hd hb he)
    (ginCongId hX hB (gseAtEq hX ha hb) (.refl (ginT_true hX)))

theorem gseCmpPf_typedG (hG : GinT G Con) : GinT (gseCmpPf G) (TmS G (gseCmpTy G)) := by
  have hG1 := ginT_NE hG
  have hG2 := ginT_NE hG1
  have ha : GinT (gseWN (giNE G) (qS G (giNatTy G))) (TmS (giNE (giNE G)) (giNatTy (giNE (giNE G)))) :=
    gseT_WN hG1 (ginT_qN hG)
  have hb := ginT_qN hG1
  have hA := gseIdN_fam.ty hG2 ha hb
  have hW := ginT_ext hG2 hA
  have hp := ginT_p hG2 hA
  have he := ginConv hW (ginT_q hG2 hA) (gseIdN_fam.sub hW hG2 hp ha hb)
  have hbody := gseT_cmpBody hW (gseT_wkN hG2 hA ha) (gseT_wkN hG2 hA hb) he
  exact ginT_lam hG (ginT_nat hG) ((gsePi_fam (gseArrF_fam gseIdN_fam gseEqT_fam)).ty hG1 (ginT_qN hG))
    (ginT_lam hG1 (ginT_nat hG1) ((gseArrF_fam gseIdN_fam gseEqT_fam).ty hG2 ha hb)
      (gseT_lamA hG2 hA (gseEqT_fam.ty hG2 ha hb)
        (ginConv hW hbody (.symm (gseEqT_fam.sub hW hG2 hp ha hb)))))

/-! ## Transitivity -/

/-- **Transitivity of `Id ℕ`**: `J` along `p₂ : Id ℕ b c` of `p₁ : Id ℕ a b` in `y ↦ Id ℕ a y`. -/
def gseTrnN (X a b c p₁ p₂ : Tm) : Tm := gseTrN X (giNatTy X) b a (qS X (giNatTy X)) p₁ c p₂

theorem gseT_trnN (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (hc : GinT c (TmS X (giNatTy X))) (h₁ : GinT p₁ (TmS X (gseIdN X a b)))
    (h₂ : GinT p₂ (TmS X (gseIdN X b c))) : GinT (gseTrnN X a b c p₁ p₂) (TmS X (gseIdN X a c)) := by
  have hN := ginT_nat hX
  have hd : GinT p₁ (TmS X (giIdTy X (giNatTy X) a (gseAtN X (giNatTy X) (qS X (giNatTy X)) b))) :=
    ginConv hX h₁ (ginCongId hX hN (.refl ha) (.symm (ginS_qN hX hb)))
  exact ginConv hX (gseT_trN hX hN hb ha (ginT_qN hX) hd hc h₂)
    (ginCongId hX hN (.refl ha) (ginS_qN hX hc))

end

/-- `Id Bool (eq a b) true → Id Bool (eq b c) true → Id Bool (eq a c) true` over `X`. -/
def gseTrF (X a b c : Tm) : Tm := gseArr X (gseEqT X a b) (gseArr X (gseEqT X b c) (gseEqT X a c))

/-- The three variables `a b c` of `G.ℕ.ℕ.ℕ`. -/
def gseG3 (G : Tm) : Tm := giNE (giNE (giNE G))
def gseV3a (G : Tm) : Tm := gseWN (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G)))
def gseV3b (G : Tm) : Tm := gseWN (giNE (giNE G)) (qS (giNE G) (giNatTy (giNE G)))
def gseV3c (G : Tm) : Tm := qS (giNE (giNE G)) (giNatTy (giNE (giNE G)))

/-- The body `λ e₁ e₂. cmp (trans (dec e₁) (dec e₂))` over `X = G.ℕ.ℕ.ℕ`. -/
def gseTransBody (X a b c : Tm) : Tm :=
  let A₁ := gseEqT X a b
  let A₂ := gseEqT X b c
  let A₃ := gseEqT X a c
  let X₁ := ext X A₁
  let A₂' := tySub X₁ X A₂ (pS X A₁)
  let A₃' := tySub X₁ X A₃ (pS X A₁)
  let X₂ := ext X₁ A₂'
  let w : Tm → Tm := fun t => gseWkN X₁ A₂' (gseWkN X A₁ t)
  let e₁ := gseWk X₁ A₂' (tySub X₁ X A₁ (pS X A₁)) (qS X A₁)
  let e₂ := qS X₁ A₂'
  gseLamA X A₁ (gseArr X A₂ A₃)
    (gseLamA X₁ A₂' A₃'
      (gseCmpBody X₂ (w a) (w c)
        (gseTrnN X₂ (w a) (w b) (w c) (gseDecAp X₂ (w a) (w b) e₁) (gseDecAp X₂ (w b) (w c) e₂))))

def gseTransPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (gseTrF (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))
    (Examples.TT.lamTm (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (gseTrF (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G)))
      (Examples.TT.lamTm (giNE (giNE G)) (giNatTy (giNE (giNE G))) (gseTrF (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))
        (gseTransBody (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))
def gseTransTy (G : Tm) : Tm :=
  Examples.TT.piTy G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G))) (gseTrF (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G))))

section
variable {G X a b c : Tm}

theorem gseT_transBody (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (hc : GinT c (TmS X (giNatTy X))) : GinT (gseTransBody X a b c) (TmS X (gseTrF X a b c)) := by
  have hA₁ := gseEqT_fam.ty hX ha hb
  have hA₂ := gseEqT_fam.ty hX hb hc
  have hA₃ := gseEqT_fam.ty hX ha hc
  have hX₁ := ginT_ext hX hA₁
  have hp₁ := ginT_p hX hA₁
  have hA₂' := ginT_tySub hX₁ hX hA₂ hp₁
  have hA₃' := ginT_tySub hX₁ hX hA₃ hp₁
  have hX₂ := ginT_ext hX₁ hA₂'
  have hw : ∀ {t : Tm}, GinT t (TmS X (giNatTy X)) →
      GinT (gseWkN (ext X (gseEqT X a b)) (tySub (ext X (gseEqT X a b)) X (gseEqT X b c) (pS X (gseEqT X a b)))
        (gseWkN X (gseEqT X a b) t))
        (TmS (ext (ext X (gseEqT X a b)) (tySub (ext X (gseEqT X a b)) X (gseEqT X b c) (pS X (gseEqT X a b))))
          (giNatTy (ext (ext X (gseEqT X a b))
            (tySub (ext X (gseEqT X a b)) X (gseEqT X b c) (pS X (gseEqT X a b)))))) :=
    fun ht => gseT_wkN hX₁ hA₂' (gseT_wkN hX hA₁ ht)
  have he₁ := ginConv hX₂ (gseT_wk hX₁ hA₂' (ginT_tySub hX₁ hX hA₁ hp₁) (ginT_q hX hA₁))
    (gseWk2 gseEqT_fam hX hA₁ hA₂' ha hb)
  have he₂ := ginConv hX₂ (ginT_q hX₁ hA₂') (gseWk2 gseEqT_fam hX hA₁ hA₂' hb hc)
  have hd₁ := gseT_decAp hX₂ (hw ha) (hw hb) he₁
  have hd₂ := gseT_decAp hX₂ (hw hb) (hw hc) he₂
  have hcmp := gseT_cmpBody hX₂ (hw ha) (hw hc) (gseT_trnN hX₂ (hw ha) (hw hb) (hw hc) hd₁ hd₂)
  have h1 := gseT_lamA hX₁ hA₂' hA₃' (ginConv hX₂ hcmp (.symm (gseWk2 gseEqT_fam hX hA₁ hA₂' ha hc)))
  exact gseT_lamA hX hA₁ (gseT_arr hX hA₂ hA₃)
    (ginConv hX₁ h1 (.symm (gseS_arrSub hX₁ hX hp₁ hA₂ hA₃)))

theorem gseTransPf_typedG (hG : GinT G Con) : GinT (gseTransPf G) (TmS G (gseTransTy G)) := by
  have hG1 := ginT_NE hG
  have hG2 := ginT_NE hG1
  have hG3 : GinT (gseG3 G) Con := ginT_NE hG2
  have ha : GinT (gseV3a G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (gseT_WN hG1 (ginT_qN hG))
  have hb : GinT (gseV3b G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (ginT_qN hG1)
  have hc : GinT (gseV3c G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := ginT_qN hG2
  have hT : GinT (gseTrF (gseG3 G) (gseV3a G) (gseV3b G) (gseV3c G)) (Ty (gseG3 G)) :=
    gseT_arr hG3 (gseEqT_fam.ty hG3 ha hb) (gseT_arr hG3 (gseEqT_fam.ty hG3 hb hc) (gseEqT_fam.ty hG3 ha hc))
  have hT2 := ginT_pi hG2 (ginT_nat hG2) hT
  exact ginT_lam hG (ginT_nat hG) (ginT_pi hG1 (ginT_nat hG1) hT2)
    (ginT_lam hG1 (ginT_nat hG1) hT2 (ginT_lam hG2 (ginT_nat hG2) hT (gseT_transBody hG3 ha hb hc)))

end

/-! ## The closed theorems -/

/-- **The decision property, inside the theory**:
`◇ ⊢ λ a. natrec … : Π (a b : ℕ). Id Bool (eq a b) true → Id ℕ a b`. -/
theorem gseDec_typed : GinT (gseDecPf Examples.TT.emp) (TmS Examples.TT.emp (gseDecTy Examples.TT.emp)) :=
  gseDecPf_typedG ginT_emp

/-- **The converse, inside the theory**:
`◇ ⊢ λ a b e. J … : Π (a b : ℕ). Id ℕ a b → Id Bool (eq a b) true`. -/
theorem gseCmp_typed : GinT (gseCmpPf Examples.TT.emp) (TmS Examples.TT.emp (gseCmpTy Examples.TT.emp)) :=
  gseCmpPf_typedG ginT_emp

/-- **Transitivity, inside the theory**: `◇ ⊢ … : Π (a b c : ℕ).
Id Bool (eq a b) true → Id Bool (eq b c) true → Id Bool (eq a c) true`. -/
theorem gseTrans_typed :
    GinT (gseTransPf Examples.TT.emp) (TmS Examples.TT.emp (gseTransTy Examples.TT.emp)) :=
  gseTransPf_typedG ginT_emp

/-- The type of the decision property, spelled out over `◇.ℕ.ℕ` with `a = q[p]`, `b = q`. -/
theorem gseDecTy_eq : gseDecTy Examples.TT.emp =
    Examples.TT.piTy Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1
      (gseArr giG2 (giIdTy giG2 (ginBo giG2) (ginEqI giG2 giVa giVb) (ginTt giG2))
        (giIdTy giG2 (giNatTy giG2) giVa giVb))) := rfl

/-- The variables of transitivity are those of `◇.ℕ.ℕ.ℕ` used by `ginVarF`. -/
theorem gseV3_eq : gseG3 Examples.TT.emp = ginG3 ∧ gseV3a Examples.TT.emp = ginV3a ∧
    gseV3b Examples.TT.emp = ginV3b ∧ gseV3c Examples.TT.emp = ginV3c := ⟨rfl, rfl, rfl, rfl⟩

theorem gseDec_check :
    ∃ d, check giPres (.tm [] (gseDecPf Examples.TT.emp) (TmS Examples.TT.emp (gseDecTy Examples.TT.emp))) d =
      true :=
  check_complete gseDec_typed

/-! ## The bridge to the closed function -/

section
variable {a b : Tm}

/-- **`ginEqF2 · a · b = eq a b`** for closed `a b : ℕ`: two β-steps, the
substitution law of `eq` under the lifted `⟨a⟩`, and the weakening laws. -/
theorem gseBridge (ha : GinT a (TmS Examples.TT.emp (giNatTy Examples.TT.emp)))
    (hb : GinT b (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :
    GinE (giAp2 ginEqF2 a b) (ginEqI Examples.TT.emp a b) (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have h0 := ginT_emp
  have h1 := ginT_G1
  have h2 := ginT_G2
  have hs := ginT_sgN h0 ha
  have hl := gslT_LN h0 h1 hs
  have hbody : GinT (ginEqI giG2 giVa giVb) (TmS giG2 (ginBo giG2)) := ginT_eq h2 ginT_Va ginT_Vb
  have hlam : GinT (Examples.TT.lamTm giG1 giN1 giB2 (ginEqI giG2 giVa giVb)) (TmS giG1 (ginNB giG1)) :=
    ginT_lam h1 (ginT_nat h1) (ginT_bool h2) hbody
  -- the first application: `ginEqF2 · a = λ b. eq (a[p]) b`
  have b1 := ginConvEq h0 (ginS_beta h0 (ginT_nat h0) (ginT_NB h1) hlam ha) (ginNBSub h0 h1 hs)
  have b2 := gslS_lamSub h0 h1 hs hbody
  have eVa : GinE (tmSub giG1 giG2 (giNatTy giG2) giVa (gslLN Examples.TT.emp giG1
        (giSgN Examples.TT.emp a))) (gseWN Examples.TT.emp a) (TmS giG1 (giNatTy giG1)) :=
    (gseS_wkLiftN h0 h1 hs ginT_V1).trans (gseCongWN h0 (ginS_qN h0 ha))
  have b3 := gslCongLam h0 ((gslEqSub h1 h2 hl ginT_Va ginT_Vb).trans
    (gslCongEq h1 (gslT_subN h1 h2 hl ginT_Va) (gslT_subN h1 h2 hl ginT_Vb) eVa (gslS_qLift h0 h1 hs)))
  have eF := b1.trans (b2.trans b3)
  -- the second application
  have c1 := gslCongApl h0 eF (.refl hb) hb
  have hEqA := gseT_eqA h0 ha
  have c2 := ginConvEq h0 (ginS_beta h0 (ginT_nat h0) (ginT_bool h1) hEqA hb) (ginBoolSub h0 h1 (ginT_sgN h0 hb))
  exact c1.trans (c2.trans (gseAtEq h0 ha hb))

end

end Gat
end TreeCalculus
