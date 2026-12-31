/-
# The assistant: derived rules over an arbitrary context, typing and congruence

Round 4 (`GatNbEScheme`) derived the rules its canonicity proof needs for terms
*closed* by a substitution `s : Sub ◇ g`. Normalizing *open* terms needs the
same rules at an arbitrary target: a substitution `σ : Sub g' g` between two
contexts that are both GAT variables, so that a term in the translated
context `⟦Δ⟧` can be moved along a renaming to `⟦Δ'⟧`. This module and
`GatAsstSchemeEq`, `GatAsstSchemeBeta`, `GatAsstSchemeApp`,
`GatAsstSchemeProj` derive them, in the style of round 4: each rule is a
judgement of `TT.pres` in an open GAT context (a *scheme*), its derivation
comes from the untrusted elaborator of `GatNbE` and is checked by `check`,
evaluated in the kernel (`decide +kernel`), and its instances are computed
by `gnInst` (substitution of derivations, `gmSubD_ok`).

This module has the typing schemes, the sort conversions, and congruence.

* typing: `t[σ] : Tm g' a[ε]` for `t : Tm g a[ε]` (`gjI_sub`), the identity,
  composition, the projection `p` and the extension `⟨σ, u⟩ : Sub g' (g.a[ε])`
  (`gjI_id`, `gjI_comp`, `gjI_p`, `gjI_ext`);
* sort conversions over any context `g`: the sorts at which `·`, `fst`, `snd`,
  `if`, `λ`, pairs and substitution are declared, against the sorts of the
  translation (`gjI_sArr`, `gjI_sPrd`, `gjI_sAplRes`, `gjI_sIfRes`,
  `gjI_sBool`, `gjI_sSub`);
* congruence over any context, along conversion-free typing schemes
  (`gjJ_raw…`, with `gjF_raw…` checking that they are conversion-free), moved
  to the translated sorts: `·` in both arguments (`gjDC_app`), `fst`, `snd`
  (`gjDC_fst`, `gjDC_snd`), `if` in all three arguments (`gjDC_ite`), `λ`
  (`gjDC_lam`), pairs in both components (`gjDC_pair`), and `t[σ]` in `t`
  (`gjDC_sub`).

Variables of the schemes: `g g' g'' : Con`, closed types `a b : Ty ◇`,
substitutions `σ : Sub g' g`, terms. The type of the fragment over `g` is
`a[ε]` (`gnA g a`), as in `GatNbE`.

Not proved here. Nothing about the elaborator: the schemes are checked
derivations, the instances follow by the proved substitution lemma, and the
congruences by the proved congruence lemma `gmCong_ok`.
-/
import TreeCalculus.GatNbEScheme

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-! ## Typing schemes -/

/-- `t[σ] : Tm g' a[ε]` for `t : Tm g a[ε]` and `σ : Sub g' g`. -/
def gjJ_sub : Judgement := .tm [Con, Con, Ty emp, TmS (v 1) (gnA (v 1) (v 2)), Sub (v 0) (v 1)]
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 3) (v 4)) (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_sub : check TT.pres gjJ_sub (gnAuto gjJ_sub) = true := by decide +kernel

def gjJ_id : Judgement := .tm [Con] (idS (v 0)) (Sub (v 0) (v 0))
theorem gjK_id : check TT.pres gjJ_id (gnAuto gjJ_id) = true := by decide +kernel

/-- `σ ∘ τ : Sub g'' g` for `τ : Sub g'' g'`, `σ : Sub g' g`. -/
def gjJ_comp : Judgement := .tm [Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2)]
    (compS (v 0) (v 1) (v 2) (v 3) (v 4)) (Sub (v 0) (v 2))
theorem gjK_comp : check TT.pres gjJ_comp (gnAuto gjJ_comp) = true := by decide +kernel

def gjJ_p : Judgement := .tm [Con, Ty emp] (pS (v 0) (gnA (v 0) (v 1))) (Sub (gnE (v 0) (v 1)) (v 0))
theorem gjK_p : check TT.pres gjJ_p (gnAuto gjJ_p) = true := by decide +kernel

/-- `⟨σ, u⟩ : Sub g' (g.a[ε])` for `σ : Sub g' g`, `u : Tm g' a[ε]`. -/
def gjJ_ext : Judgement := .tm [Con, Con, Ty emp, Sub (v 0) (v 1), TmS (v 0) (gnA (v 0) (v 2))]
    (pair (v 0) (v 1) (gnA (v 1) (v 2)) (v 3) (v 4)) (Sub (v 0) (gnE (v 1) (v 2)))
theorem gjK_ext : check TT.pres gjJ_ext (gnAuto gjJ_ext) = true := by decide +kernel

def gjI_sub {h g a t s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (ht : GnHas t (TmS g (gnA g a))) (hs : GnHas s (Sub h g)) :
    GnHas (tmSub h g (gnA g a) t s) (TmS h (gnA h a)) :=
  gnInst [h, g, a, t, s] _ gjK_sub trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons ht (gnD_cons hs gnD_nil)))))

def gjI_id {g : Tm} (hg : GnCon g) : GnHas (idS g) (Sub g g) :=
  gnInst [g] _ gjK_id trivial (gnD_cons hg gnD_nil)

def gjI_comp {k h g s t : Tm} (hk : GnCon k) (hh : GnCon h) (hg : GnCon g)
    (hs : GnHas s (Sub k h)) (ht : GnHas t (Sub h g)) : GnHas (compS k h g s t) (Sub k g) :=
  gnInst [k, h, g, s, t] _ gjK_comp trivial
    (gnD_cons hk (gnD_cons hh (gnD_cons hg (gnD_cons hs (gnD_cons ht gnD_nil)))))

def gjI_p {g a : Tm} (hg : GnCon g) (ha : GnTy0 a) : GnHas (pS g (gnA g a)) (Sub (gnE g a) g) :=
  gnInst [g, a] _ gjK_p trivial (gnD_cons hg (gnD_cons ha gnD_nil))

def gjI_ext {h g a s u : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (hs : GnHas s (Sub h g)) (hu : GnHas u (TmS h (gnA h a))) :
    GnHas (pair h g (gnA g a) s u) (Sub h (gnE g a)) :=
  gnInst [h, g, a, s, u] _ gjK_ext trivial
    (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hs (gnD_cons hu gnD_nil)))))

/-! ## Sort conversions over any context -/

def gjJ_sArr : Judgement := .sortEq [Con, Ty emp, Ty emp] (TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))))
    (TmS (v 0) (piTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))))
theorem gjK_sArr : check TT.pres gjJ_sArr (gnAuto gjJ_sArr) = true := by decide +kernel

def gjJ_sPrd : Judgement := .sortEq [Con, Ty emp, Ty emp] (TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2))))
    (TmS (v 0) (sgTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))))
theorem gjK_sPrd : check TT.pres gjJ_sPrd (gnAuto gjJ_sPrd) = true := by decide +kernel

def gjJ_sAplRes : Judgement := .sortEq [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 1))]
    (TmS (v 0) (tySub (v 0) (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (sgS (v 0) (gnA (v 0) (v 1)) (v 3))))
    (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_sAplRes : check TT.pres gjJ_sAplRes (gnAuto gjJ_sAplRes) = true := by decide +kernel

def gjJ_sIfRes : Judgement := .sortEq [Con, Ty emp, TmS (v 0) (boolTy (v 0))]
    (TmS (v 0) (tySub (v 0) (boolE (v 0)) (gnA (boolE (v 0)) (v 1)) (sgB (v 0) (v 2))))
    (TmS (v 0) (gnA (v 0) (v 1)))
theorem gjK_sIfRes : check TT.pres gjJ_sIfRes (gnAuto gjJ_sIfRes) = true := by decide +kernel

def gjJ_sBool : Judgement := .sortEq [Con] (TmS (v 0) (gnA (v 0) gnB0)) (TmS (v 0) (boolTy (v 0)))
theorem gjK_sBool : check TT.pres gjJ_sBool (gnAuto gjJ_sBool) = true := by decide +kernel

def gjJ_sSub : Judgement := .sortEq [Con, Con, Ty emp, Sub (v 0) (v 1)]
    (TmS (v 0) (tySub (v 0) (v 1) (gnA (v 1) (v 2)) (v 3))) (TmS (v 0) (gnA (v 0) (v 2)))
theorem gjK_sSub : check TT.pres gjJ_sSub (gnAuto gjJ_sSub) = true := by decide +kernel

def gjI_sArr {g a b : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b) :
    GnD (.sortEq [] (TmS g (gnA g (gnArr0 a b))) (TmS g (piTy g (gnA g a) (gnA (gnE g a) b)))) :=
  gnInst [g, a, b] _ gjK_sArr trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb gnD_nil)))

def gjI_sPrd {g a b : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b) :
    GnD (.sortEq [] (TmS g (gnA g (gnPrd0 a b))) (TmS g (sgTy g (gnA g a) (gnA (gnE g a) b)))) :=
  gnInst [g, a, b] _ gjK_sPrd trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb gnD_nil)))

def gjI_sAplRes {g a b u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hu : GnHas u (TmS g (gnA g a))) :
    GnD (.sortEq [] (TmS g (tySub g (gnE g a) (gnA (gnE g a) b) (sgS g (gnA g a) u)))
      (TmS g (gnA g b))) :=
  gnInst [g, a, b, u] _ gjK_sAplRes trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hu gnD_nil))))

def gjI_sIfRes {g a b : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnHas b (TmS g (boolTy g))) :
    GnD (.sortEq [] (TmS g (tySub g (boolE g) (gnA (boolE g) a) (sgB g b))) (TmS g (gnA g a))) :=
  gnInst [g, a, b] _ gjK_sIfRes trivial (gnD_cons hg (gnD_cons ha (gnD_cons hb gnD_nil)))

def gjI_sBool {g : Tm} (hg : GnCon g) : GnD (.sortEq [] (TmS g (gnA g gnB0)) (TmS g (boolTy g))) :=
  gnInst [g] _ gjK_sBool trivial (gnD_cons hg gnD_nil)

def gjI_sSub {h g a s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a) (hs : GnHas s (Sub h g)) :
    GnD (.sortEq [] (TmS h (tySub h g (gnA g a) s)) (TmS h (gnA h a))) :=
  gnInst [h, g, a, s] _ gjK_sSub trivial (gnD_cons hh (gnD_cons hg (gnD_cons ha (gnD_cons hs gnD_nil))))

/-! ## Conversion-free typing schemes, for congruence -/

def gjJ_rawApl : Judgement :=
  .tm [Con, Ty emp, Ty emp, TmS (v 0) (piTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))),
      TmS (v 0) (gnA (v 0) (v 1))]
    (aplTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4))
    (TmS (v 0) (tySub (v 0) (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (sgS (v 0) (gnA (v 0) (v 1)) (v 4))))
theorem gjK_rawApl : check TT.pres gjJ_rawApl (gnAuto gjJ_rawApl) = true := by decide +kernel
theorem gjF_rawApl : gmConvFree (gnAuto gjJ_rawApl) = true := by decide +kernel

def gjJ_rawFst : Judgement :=
  .tm [Con, Ty emp, Ty emp, TmS (v 0) (sgTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)))]
    (fstTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3)) (TmS (v 0) (gnA (v 0) (v 1)))
theorem gjK_rawFst : check TT.pres gjJ_rawFst (gnAuto gjJ_rawFst) = true := by decide +kernel
theorem gjF_rawFst : gmConvFree (gnAuto gjJ_rawFst) = true := by decide +kernel

def gjJ_rawSnd : Judgement :=
  .tm [Con, Ty emp, Ty emp, TmS (v 0) (sgTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)))]
    (sndTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
    (TmS (v 0) (tySub (v 0) (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))
      (sgS (v 0) (gnA (v 0) (v 1)) (fstTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3)))))
theorem gjK_rawSnd : check TT.pres gjJ_rawSnd (gnAuto gjJ_rawSnd) = true := by decide +kernel
theorem gjF_rawSnd : gmConvFree (gnAuto gjJ_rawSnd) = true := by decide +kernel

def gjJ_rawIf : Judgement :=
  .tm [Con, Ty emp,
      TmS (v 0) (tySub (v 0) (boolE (v 0)) (gnA (boolE (v 0)) (v 1)) (sgB (v 0) (trueTm (v 0)))),
      TmS (v 0) (tySub (v 0) (boolE (v 0)) (gnA (boolE (v 0)) (v 1)) (sgB (v 0) (falseTm (v 0)))),
      TmS (v 0) (boolTy (v 0))]
    (ifTm (v 0) (gnA (boolE (v 0)) (v 1)) (v 2) (v 3) (v 4))
    (TmS (v 0) (tySub (v 0) (boolE (v 0)) (gnA (boolE (v 0)) (v 1)) (sgB (v 0) (v 4))))
theorem gjK_rawIf : check TT.pres gjJ_rawIf (gnAuto gjJ_rawIf) = true := by decide +kernel
theorem gjF_rawIf : gmConvFree (gnAuto gjJ_rawIf) = true := by decide +kernel

def gjJ_rawLam : Judgement :=
  .tm [Con, Ty emp, Ty emp, TmS (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))]
    (lamTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
    (TmS (v 0) (piTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))))
theorem gjK_rawLam : check TT.pres gjJ_rawLam (gnAuto gjJ_rawLam) = true := by decide +kernel
theorem gjF_rawLam : gmConvFree (gnAuto gjJ_rawLam) = true := by decide +kernel

def gjJ_rawPr : Judgement :=
  .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 1)),
      TmS (v 0) (tySub (v 0) (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (sgS (v 0) (gnA (v 0) (v 1)) (v 3)))]
    (prTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4))
    (TmS (v 0) (sgTy (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))))
theorem gjK_rawPr : check TT.pres gjJ_rawPr (gnAuto gjJ_rawPr) = true := by decide +kernel
theorem gjF_rawPr : gmConvFree (gnAuto gjJ_rawPr) = true := by decide +kernel

def gjJ_rawSub : Judgement :=
  .tm [Con, Con, Ty emp, TmS (v 1) (gnA (v 1) (v 2)), Sub (v 0) (v 1)]
    (tmSub (v 0) (v 1) (gnA (v 1) (v 2)) (v 3) (v 4)) (TmS (v 0) (tySub (v 0) (v 1) (gnA (v 1) (v 2)) (v 4)))
theorem gjK_rawSub : check TT.pres gjJ_rawSub (gnAuto gjJ_rawSub) = true := by decide +kernel
theorem gjF_rawSub : gmConvFree (gnAuto gjJ_rawSub) = true := by decide +kernel

/-! ## Typing instances at the translated sorts -/

/-- `true : Tm g Bool`, at the sort the symbol `if` asks of its scrutinee. -/
def gjI_boolRaw {g b : Tm} (hg : GnCon g) (hb : GnHas b (TmS g (gnA g gnB0))) : GnHas b (TmS g (boolTy g)) :=
  gnD_conv hb (gjI_sBool hg)

/-! ## Congruences over any context -/

/-- `t' = t` and `u' = u` give `t' · u' = t · u`. -/
def gjDC_app {g a b t t' u u' : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hu' : GnHas u' (TmS g (gnA g a)))
    (ht : GnEq t' t (TmS g (gnA g (gnArr0 a b)))) (hu : GnEq u' u (TmS g (gnA g a))) :
    GnEq (aplTm g (gnA g a) (gnA (gnE g a) b) t' u') (aplTm g (gnA g a) (gnA (gnE g a) b) t u)
      (TmS g (gnA g b)) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawApl) gjK_rawApl gjF_rawApl (σ := [g, a, b, t', u']) (τ := [g, a, b, t, u])
      (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons (gnD_convEq ht (gjI_sArr hg ha hb)) (gnD_eqCons hu gnD_eqNil))))))
    (gjI_sAplRes hg ha hb hu')

def gjDC_fst {g a b t t' : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (h : GnEq t' t (TmS g (gnA g (gnPrd0 a b)))) :
    GnEq (fstTm g (gnA g a) (gnA (gnE g a) b) t') (fstTm g (gnA g a) (gnA (gnE g a) b) t) (TmS g (gnA g a)) :=
  gnCongD (gnAuto gjJ_rawFst) gjK_rawFst gjF_rawFst (σ := [g, a, b, t']) (τ := [g, a, b, t])
    (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
      (gnD_eqCons (gnD_convEq h (gjI_sPrd hg ha hb)) gnD_eqNil))))

def gjDC_snd {g a b t t' : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht' : GnHas t' (TmS g (gnA g (gnPrd0 a b)))) (h : GnEq t' t (TmS g (gnA g (gnPrd0 a b)))) :
    GnEq (sndTm g (gnA g a) (gnA (gnE g a) b) t') (sndTm g (gnA g a) (gnA (gnE g a) b) t) (TmS g (gnA g b)) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawSnd) gjK_rawSnd gjF_rawSnd (σ := [g, a, b, t']) (τ := [g, a, b, t])
      (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons (gnD_convEq h (gjI_sPrd hg ha hb)) gnD_eqNil)))))
    (gjI_sAplRes hg ha hb (gnI_fst hg ha hb ht'))

/-- `b' = b`, `x' = x`, `y' = y` give `if b' x' y' = if b x y`. -/
def gjDC_ite {g a b b' x x' y y' : Tm} (hg : GnCon g) (ha : GnTy0 a)
    (hb' : GnHas b' (TmS g (gnA g gnB0))) (h : GnEq b' b (TmS g (gnA g gnB0)))
    (hx : GnEq x' x (TmS g (gnA g a))) (hy : GnEq y' y (TmS g (gnA g a))) :
    GnEq (ifTm g (gnA (boolE g) a) x' y' b') (ifTm g (gnA (boolE g) a) x y b) (TmS g (gnA g a)) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawIf) gjK_rawIf gjF_rawIf (σ := [g, a, x', y', b']) (τ := [g, a, x, y, b])
      (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha)
        (gnD_eqCons (gnD_convEq hx (gnD_sortSymm (gjI_sIfRes hg ha (gjI_boolRaw hg (gnI_true hg)))))
          (gnD_eqCons (gnD_convEq hy (gnD_sortSymm (gjI_sIfRes hg ha (gjI_boolRaw hg (gnI_false hg)))))
            (gnD_eqCons (gnD_convEq h (gjI_sBool hg)) gnD_eqNil))))))
    (gjI_sIfRes hg ha (gjI_boolRaw hg hb'))

def gjDC_lam {g a b t t' : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (h : GnEq t' t (TmS (gnE g a) (gnA (gnE g a) b))) :
    GnEq (lamTm g (gnA g a) (gnA (gnE g a) b) t') (lamTm g (gnA g a) (gnA (gnE g a) b) t)
      (TmS g (gnA g (gnArr0 a b))) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawLam) gjK_rawLam gjF_rawLam (σ := [g, a, b, t']) (τ := [g, a, b, t])
      (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons h gnD_eqNil)))))
    (gnD_sortSymm (gjI_sArr hg ha hb))

def gjDC_pair {g a b x x' y y' : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx' : GnHas x' (TmS g (gnA g a)))
    (hx : GnEq x' x (TmS g (gnA g a))) (hy : GnEq y' y (TmS g (gnA g b))) :
    GnEq (prTm g (gnA g a) (gnA (gnE g a) b) x' y') (prTm g (gnA g a) (gnA (gnE g a) b) x y)
      (TmS g (gnA g (gnPrd0 a b))) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawPr) gjK_rawPr gjF_rawPr (σ := [g, a, b, x', y']) (τ := [g, a, b, x, y])
      (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons hx (gnD_eqCons (gnD_convEq hy (gnD_sortSymm (gjI_sAplRes hg ha hb hx')))
          gnD_eqNil))))))
    (gnD_sortSymm (gjI_sPrd hg ha hb))

/-- `t' = t` gives `t'[σ] = t[σ]`. -/
def gjDC_sub {h g a t t' s : Tm} (hh : GnCon h) (hg : GnCon g) (ha : GnTy0 a)
    (hs : GnHas s (Sub h g)) (e : GnEq t' t (TmS g (gnA g a))) :
    GnEq (tmSub h g (gnA g a) t' s) (tmSub h g (gnA g a) t s) (TmS h (gnA h a)) :=
  gnD_convEq
    (gnCongD (gnAuto gjJ_rawSub) gjK_rawSub gjF_rawSub (σ := [h, g, a, t', s]) (τ := [h, g, a, t, s])
      (gnD_eqCons (gnD_refl hh) (gnD_eqCons (gnD_refl hg) (gnD_eqCons (gnD_refl ha)
        (gnD_eqCons e (gnD_eqCons (gnD_refl hs) gnD_eqNil))))))
    (gjI_sSub hh hg ha hs)

end Gat
end TreeCalculus
