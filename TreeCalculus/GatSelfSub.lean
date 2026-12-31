/-
# Substitution laws for application and the projections, derived

`TT.pres` (and so `giPres`) has substitution laws for `λ`, pairs, `if`,
`natrec` and `J` as axioms, but none for application `t · u` or for the
projections `fst`, `snd`; only `app (t[σ]) = (app t)[σ↑]` was known to be
derivable (`TT.appSub_derivable`). Here the three missing laws are
**derived in `giPres` as it stands**, with no new declaration, for all
well-typed instances (as Lean theorems about `Derivable`, in the style of
`GatSelfCheckLib`):

* `(t · u)[σ] = t[σ] · u[σ]`: unfold `t · u = (app t)[⟨u⟩]` (axiom 38), then
  `(app t)[⟨u⟩][σ]` and `((app t)[σ↑])[⟨u[σ]⟩]` are both `(app t)[⟨σ, u[σ]⟩]` by
  the CwF laws (found by the elaborator, `gslS_aplR3`), and
  `(app t)[σ↑] = app (t[σ])` is the derived law of `app`, used under a
  congruence;
* `(fst p)[σ] = fst (p[σ])`: η for Σ (axiom 45) rewrites `p` to
  `(fst p, snd p)` under `σ`, and then the substitution law of pairs (47) and
  the β-law of `fst` (43) compute `fst ((fst p, snd p)[σ]) = (fst p)[σ]`;
* `(snd p)[σ] = snd (p[σ])` likewise, at the type `B[⟨fst p⟩][σ]`, to which
  the type of `snd (p[σ])` is converted by the law for `fst`.

So all three laws are derivable and no extension of the theory is needed;
`gslPres` of the plan (an extension by these laws as axioms) is not built.
The laws are derived in Lean, not checked as one derivation by `check`;
`check_complete` turns each instance into a checked derivation if wanted.

Also the forms used for the internal proof of `GatSelfSubRefl`, and
congruence rules:

* `gslT_lift`, `gslT_app`         typing of `σ↑` and `app`
* **`gslAplSub`**                 `Γ ⊢ (t · u)[σ] = t[σ] · u[σ] : B[σ↑][⟨u[σ]⟩]` for
                                  `t : Tm Δ (Π A B)`, `u : Tm Δ A`, `σ : Sub Γ Δ`
* **`gslFstSub`**                 `Γ ⊢ (fst p)[σ] = fst (p[σ]) : A[σ]` for `p : Tm Δ (Σ A B)`
* **`gslSndSub`**                 `Γ ⊢ (snd p)[σ] = snd (p[σ]) : B[⟨fst p⟩][σ]`
* `gslFstEta`                     `fst (p[σ]) = fst ((fst p, snd p)[σ])`, by η under `σ`
* `gslAplSubNB`                   `(f · u)[σ] = f[σ] · u[σ] : Bool` for `f : Π ℕ Bool`
* `gslCongTmSub`, `gslCongApl`, `gslCongLam`, `gslCongIf`, `gslCongRec`, `gslCongEq`,
  `gslCongIsZero`, `gslCongPred`   congruence rules at the closed types `ℕ`, `Bool`, `Π ℕ Bool`

Not proved here. The laws are not added to the elaborator's rewriting rules
(they are not axioms, so it cannot use them); large judgements that need them
are assembled in Lean, as in `GatSelfSubRefl`. The laws for `if`, `natrec`,
`J`, pairs and `λ` were already axioms (57, 82, 89, 47, 34); only their
instances at the closed types `ℕ`, `Bool`, `Π ℕ Bool` are added
(`GatSelfSubStep`). The closed-type corollaries of the projection laws (for
`Σ ℕ ℕ`, as unpairing would need) are not stated.
-/
import TreeCalculus.GatSelfSubStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s n t u a b f p x y cz cs cz' cs' n' ct cf ct' cf' b' t' f' u' : Tm}

/-! ## Typing -/

theorem gslT_lift (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hs : GinT s (Sub g d)) :
    GinT (Examples.TT.liftS g d a s) (Sub (ext g (tySub g d a s)) (ext d a)) :=
  Derivable.op (f := 31) (Δ := Examples.TT.liftCtx)
    (B := Sub (ext (v 0) Examples.TT.aSig3) (ext (v 1) (v 2))) (σ := [g, d, a, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hs (.argsNil .teleNil)))))

theorem gslT_app (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (ht : GinT t (TmS g (Examples.TT.piTy g a b))) : GinT (Examples.TT.appTm g a b t) (TmS (ext g a) b) :=
  Derivable.op (f := 28) (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2))])
    (B := TmS Examples.TT.e01 (v 2)) (σ := [g, a, b, t]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons ht (.argsNil .teleNil)))))

/-! ## Congruence -/

/-- Congruence of `t[σ]` in `t`. -/
theorem gslCongTmSub {A : Tm} (hg : GinT g Con) (hd : GinT d Con) (ha : GinT A (Ty d))
    (hs : GinT s (Sub g d)) (e : GinE t t' (TmS d A)) :
    GinE (tmSub g d A t s) (tmSub g d A t' s) (TmS g (tySub g d A s)) :=
  Derivable.opCong (f := 12) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)])
    (B := TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4))) (σ := [g, d, A, t, s]) (τ := [g, d, A, t', s]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl hd) (.argsEqCons (.refl ha) (.argsEqCons e
      (.argsEqCons (.refl hs) (.argsEqNil .teleNil))))))

/-- Congruence of application at `Π ℕ Bool`, in both arguments. -/
theorem gslCongApl (hg : GinT g Con) (ef : GinE f f' (TmS g (ginNB g)))
    (eu : GinE u u' (TmS g (giNatTy g))) (hu : GinT u (TmS g (giNatTy g))) :
    GinE (Examples.TT.aplTm g (giNatTy g) (ginBo (giNE g)) f u)
      (Examples.TT.aplTm g (giNatTy g) (ginBo (giNE g)) f' u') (TmS g (ginBo g)) :=
  ginConvEq hg
    (Derivable.opCong (f := 37)
      (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
      (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4))))
      (σ := [g, giNatTy g, ginBo (giNE g), f, u]) (τ := [g, giNatTy g, ginBo (giNE g), f', u']) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_bool (ginT_NE hg)))
        (.argsEqCons ef (.argsEqCons eu (.argsEqNil .teleNil)))))))
    (ginBoolSub hg (ginT_NE hg) (ginT_sgN hg hu))

/-- Congruence of `λ` at `Π ℕ Bool`. -/
theorem gslCongLam (hg : GinT g Con) (e : GinE t t' (TmS (giNE g) (ginBo (giNE g)))) :
    GinE (Examples.TT.lamTm g (giNatTy g) (ginBo (giNE g)) t)
      (Examples.TT.lamTm g (giNatTy g) (ginBo (giNE g)) t') (TmS g (ginNB g)) :=
  Derivable.opCong (f := 27) (Δ := Examples.TT.piCtx ++ [TmS Examples.TT.e01 (v 2)])
    (B := TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2))) (σ := [g, giNatTy g, ginBo (giNE g), t])
    (τ := [g, giNatTy g, ginBo (giNE g), t']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_bool (ginT_NE hg)))
      (.argsEqCons e (.argsEqNil .teleNil)))))

/-- Congruence of `if` at `Bool`, in all three arguments. -/
theorem gslCongIf (hg : GinT g Con) (ect : GinE ct ct' (TmS g (ginBo g))) (ecf : GinE cf cf' (TmS g (ginBo g)))
    (eb : GinE b b' (TmS g (ginBo g))) (hb : GinT b (TmS g (ginBo g))) :
    GinE (Examples.TT.ifTm g (ginBo (Examples.TT.boolE g)) ct cf b)
      (Examples.TT.ifTm g (ginBo (Examples.TT.boolE g)) ct' cf' b') (TmS g (ginBo g)) := by
  have hgB := ginT_ext hg (ginT_bool hg)
  have hC := ginT_bool hgB
  have ect' := ginConvEq hg ect (.symm (ginBoolSub hg hgB (ginT_sg hg (ginT_bool hg) (ginT_true hg))))
  have ecf' := ginConvEq hg ecf (.symm (ginBoolSub hg hgB (ginT_sg hg (ginT_bool hg) (ginT_false hg))))
  exact ginConvEq hg
    (Derivable.opCong (f := 54) (Δ := Examples.TT.ifCtx)
      (B := TmS (v 0) (tySub (v 0) (Examples.TT.boolE (v 0)) (v 1) (Examples.TT.sgB (v 0) (v 4))))
      (σ := [g, ginBo (Examples.TT.boolE g), ct, cf, b]) (τ := [g, ginBo (Examples.TT.boolE g), ct', cf', b'])
      rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hC) (.argsEqCons ect'
        (.argsEqCons ecf' (.argsEqCons eb (.argsEqNil .teleNil)))))))
    (ginBoolSub hg hgB (ginT_sg hg (ginT_bool hg) hb))

/-- Congruence of `natrec` at a closed type `T`, in base, step and argument. -/
theorem gslCongRec (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (ez : GinE cz cz' (TmS g (T g)))
    (es : GinE cs cs' (TmS (ext (giNE g) (T (giNE g))) (T (ext (giNE g) (T (giNE g))))))
    (en : GinE n n' (TmS g (giNatTy g))) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giRec g (T (giNE g)) cz cs n) (giRec g (T (giNE g)) cz' cs' n') (TmS g (T g)) := by
  have hgN := ginT_NE hg
  have hC := hT hgN
  have hh := ginT_ext hgN hC
  have ez' := ginConvEq hg ez (.symm (hTs hg hgN (ginT_sgN hg (ginT_zero hg))))
  have es' := ginConvEq hh es (.symm (hTs hh hgN (ginT_stepS hg hC)))
  exact ginConvEq hg
    (Derivable.opCong (f := 79) (Δ := giRecCtx) (B := TmS (v 0) (giRecTyN (v 0) (v 1) (v 4)))
      (σ := [g, T (giNE g), cz, cs, n]) (τ := [g, T (giNE g), cz', cs', n']) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hC) (.argsEqCons ez'
        (.argsEqCons es' (.argsEqCons en (.argsEqNil .teleNil)))))))
    (hTs hg hgN (ginT_sgN hg hn))

theorem gslCongIsZero (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (e : GinE x y (TmS g (giNatTy g))) : GinE (giIsZeroI g x) (giIsZeroI g y) (TmS g (ginBo g)) :=
  ginCongRecC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_true hg)
    (ginT_false (ginT_ext (ginT_NE hg) (ginT_bool (ginT_NE hg)))) hx e

theorem gslCongPred (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (e : GinE x y (TmS g (giNatTy g))) : GinE (giPredI g x) (giPredI g y) (TmS g (giNatTy g)) :=
  ginCongRecC giNatTy ginT_nat ginNatSub hg (ginT_zero hg) (ginT_predV hg (ginT_nat (ginT_NE hg))) hx e

/-- Congruence of the code equality `eq a b` in both arguments. -/
theorem gslCongEq (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (ea : GinE a x (TmS g (giNatTy g))) (eb : GinE b y (TmS g (giNatTy g))) :
    GinE (ginEqI g a b) (ginEqI g x y) (TmS g (ginBo g)) :=
  gslCongApl hg (ginCongRecC ginNB ginT_NB ginNBSub hg (ginT_eqBase hg) (ginT_eqStep hg) ha ea) eb hb

/-! ## The substitution law of application -/

/-- **`(t · u)[σ] = t[σ] · u[σ]`**, derived in `giPres`: for `t : Tm Δ (Π A B)`,
`u : Tm Δ A`, `σ : Sub Γ Δ`, at the type `B[σ↑][⟨u[σ]⟩]` of the right side. -/
theorem gslAplSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (ht : GinT t (TmS d (Examples.TT.piTy d a b))) (hu : GinT u (TmS d a)) (hs : GinT s (Sub g d)) :
    GinE (gslAplLc g d a b t u s) (gslAplRc g d a b t u s) (TmS g (gslAplTy g d a b u s)) := by
  have haS : GinT (gslAS g d a s) (Ty g) := ginT_tySub hg hd ha hs
  have hgA := ginT_ext hg haS
  have hlf := gslT_lift hg hd ha hs
  have hbL : GinT (gslBL g d a b s) (Ty (ext g (gslAS g d a s))) := ginT_tySub hgA (ginT_ext hd ha) hb hlf
  have hu' : GinT (tmSub g d a u s) (TmS g (gslAS g d a s)) := ginT_tmSub hg hd ha hu hs
  have hsg : GinT (gslSgU g d a u s) (Sub g (ext g (gslAS g d a s))) := ginT_sg hg haS hu'
  have happ : GinE
      (Examples.TT.appTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.piTy d a b) t s))
      (tmSub (ext g (gslAS g d a s)) (ext d a) b (Examples.TT.appTm d a b t) (Examples.TT.liftS g d a s))
      (TmS (ext g (gslAS g d a s)) (gslBL g d a b s)) :=
    ginInst (gm_derivable_append giExtra Examples.TT.appSub_derivable) trivial [g, d, a, b, t, s]
      (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons ht (.argsCons hs
        (.argsNil .teleNil)))))))
  have e23 : GinE (gslAplR2c g d a b t u s) (gslAplR3c g d a b t u s) (TmS g (gslAplTy g d a b u s)) :=
    Derivable.opCong (f := 12) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)])
      (B := TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4)))
      (σ := [g, ext g (gslAS g d a s), gslBL g d a b s,
        Examples.TT.appTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.piTy d a b) t s),
        gslSgU g d a u s])
      (τ := [g, ext g (gslAS g d a s), gslBL g d a b s,
        tmSub (ext g (gslAS g d a s)) (ext d a) b (Examples.TT.appTm d a b t) (Examples.TT.liftS g d a s),
        gslSgU g d a u s]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hgA) (.argsEqCons (.refl hbL) (.argsEqCons happ
        (.argsEqCons (.refl hsg) (.argsEqNil .teleNil))))))
  exact (gslS_aplR3 hg hd ha hb ht hu hs).trans (e23.symm.trans (gslS_apl38 hg hd ha hb ht hu hs))

/-- **`(f · u)[σ] = f[σ] · u[σ] : Bool`** for `f : Tm Δ (Π ℕ Bool)`, `u : Tm Δ ℕ`,
with the annotations `ℕ`, `Bool` on both sides. -/
theorem gslAplSubNB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslApl5L g d s f u) (gslApl5R g d s f u) (TmS g (ginBo g)) :=
  (gslS_a5L hg hd hs hf hu).trans
    ((ginConvEq hg (gslAplSub hg hd (ginT_nat hd) (ginT_bool (ginT_NE hd)) hf hu hs)
      (gslS_a5T hg hd hs hf hu)).trans (gslS_a5R hg hd hs hf hu))

/-! ## The substitution laws of the projections -/

/-- `Σ A B` and `(Σ A B)[σ] = Σ A[σ] B[σ↑]` (axiom 46). -/
theorem gslSgSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hs : GinT s (Sub g d)) :
    GinE (tySub g d (Examples.TT.sgTy d a b) s) (Examples.TT.sgTy g (gslAS g d a s) (gslBL g d a b s)) (Ty g) :=
  Derivable.ax (k := 46) (Δ := Examples.TT.subCtx)
    (l := tySub (v 0) (v 1) (Examples.TT.sgTy (v 1) (v 2) (v 3)) (v 4))
    (r := Examples.TT.sgTy (v 0) Examples.TT.aSig4 Examples.TT.bLift4) (A := Ty (v 0))
    (σ := [g, d, a, b, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons hs (.argsNil .teleNil))))))

/-- η for Σ: `p = (fst p, snd p)` (axiom 45, read backwards). -/
theorem gslSgEta (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) :
    GinE p (Examples.TT.prTm d a b (Examples.TT.fstTm d a b p) (Examples.TT.sndTm d a b p))
      (TmS d (Examples.TT.sgTy d a b)) :=
  .symm (Derivable.ax (k := 45) (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (l := Examples.TT.prTm (v 0) (v 1) (v 2) (Examples.TT.fstTm (v 0) (v 1) (v 2) (v 3))
      (Examples.TT.sndTm (v 0) (v 1) (v 2) (v 3)))
    (r := v 3) (A := TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))) (σ := [d, a, b, p]) rfl
    (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons hp (.argsNil .teleNil))))))

/-- `p[σ] = (fst p, snd p)[σ] : Σ A[σ] B[σ↑]`. -/
theorem gslSgEtaSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (Examples.TT.sgTy d a b) p s) (gslXin g d a b p s)
      (TmS g (Examples.TT.sgTy g (gslAS g d a s) (gslBL g d a b s))) :=
  ginConvEq hg (gslCongTmSub hg hd (ginT_sgTy hd ha hb) hs (gslSgEta hd ha hb hp)) (gslSgSub hg hd ha hb hs)

/-- `fst (p[σ]) = fst ((fst p, snd p)[σ])`. -/
theorem gslFstEta (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s))
      (gslXf g d a b p s) (TmS g (gslAS g d a s)) := by
  have haS : GinT (gslAS g d a s) (Ty g) := ginT_tySub hg hd ha hs
  have hbL : GinT (gslBL g d a b s) (Ty (ext g (gslAS g d a s))) :=
    ginT_tySub (ginT_ext hg haS) (ginT_ext hd ha) hb (gslT_lift hg hd ha hs)
  exact Derivable.opCong (f := 41)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))]) (B := TmS (v 0) (v 1))
    (σ := [g, gslAS g d a s, gslBL g d a b s, tmSub g d (Examples.TT.sgTy d a b) p s])
    (τ := [g, gslAS g d a s, gslBL g d a b s, gslXin g d a b p s]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl haS) (.argsEqCons (.refl hbL)
      (.argsEqCons (gslSgEtaSub hg hd ha hb hp hs) (.argsEqNil .teleNil)))))

/-- **`(fst p)[σ] = fst (p[σ])`**, derived in `giPres`, for `p : Tm Δ (Σ A B)`,
`σ : Sub Γ Δ`, at `A[σ]`. -/
theorem gslFstSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d a (Examples.TT.fstTm d a b p) s)
      (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s))
      (TmS g (gslAS g d a s)) :=
  (gslS_fstX hg hd ha hb hp hs).symm.trans (gslFstEta hg hd ha hb hp hs).symm

/-- **`(snd p)[σ] = snd (p[σ])`**, derived in `giPres`, at `B[⟨fst p⟩][σ]` (the type of
`snd (p[σ])`, `B[σ↑][⟨fst (p[σ])⟩]`, is converted to it by the law for `fst`). -/
theorem gslSndSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (gslSndTyD d a b p) (Examples.TT.sndTm d a b p) s)
      (Examples.TT.sndTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s))
      (TmS g (tySub g d (gslSndTyD d a b p) s)) := by
  have haS : GinT (gslAS g d a s) (Ty g) := ginT_tySub hg hd ha hs
  have hgA := ginT_ext hg haS
  have hbL : GinT (gslBL g d a b s) (Ty (ext g (gslAS g d a s))) :=
    ginT_tySub hgA (ginT_ext hd ha) hb (gslT_lift hg hd ha hs)
  have e1 : GinE
      (Examples.TT.sndTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s))
      (gslXs g d a b p s)
      (TmS g (gslSndTyG g d a b s
        (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s)))) :=
    Derivable.opCong (f := 42)
      (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
      (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2)
        (Examples.TT.sgS (v 0) (v 1) (Examples.TT.fstTm (v 0) (v 1) (v 2) (v 3)))))
      (σ := [g, gslAS g d a s, gslBL g d a b s, tmSub g d (Examples.TT.sgTy d a b) p s])
      (τ := [g, gslAS g d a s, gslBL g d a b s, gslXin g d a b p s]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl haS) (.argsEqCons (.refl hbL)
        (.argsEqCons (gslSgEtaSub hg hd ha hb hp hs) (.argsEqNil .teleNil)))))
  have esg : GinE
      (Examples.TT.sgS g (gslAS g d a s)
        (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s)))
      (Examples.TT.sgS g (gslAS g d a s) (gslXf g d a b p s)) (Sub g (ext g (gslAS g d a s))) :=
    Derivable.opCong (f := 35) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1)]) (B := Sub (v 0) Examples.TT.e01)
      (σ := [g, gslAS g d a s,
        Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s)])
      (τ := [g, gslAS g d a s, gslXf g d a b p s]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl haS)
        (.argsEqCons (gslFstEta hg hd ha hb hp hs) (.argsEqNil .teleNil))))
  have ety : GinE
      (gslSndTyG g d a b s
        (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s)))
      (gslSndTyG g d a b s (gslXf g d a b p s)) (Ty g) :=
    Derivable.opCong (f := 9) (Δ := [Con, Con, Ty (v 1), Sub (v 0) (v 1)]) (B := Ty (v 0))
      (σ := [g, ext g (gslAS g d a s), gslBL g d a b s, Examples.TT.sgS g (gslAS g d a s)
        (Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.sgTy d a b) p s))])
      (τ := [g, ext g (gslAS g d a s), gslBL g d a b s, Examples.TT.sgS g (gslAS g d a s) (gslXf g d a b p s)])
      rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hgA) (.argsEqCons (.refl hbL)
        (.argsEqCons esg (.argsEqNil .teleNil)))))
  exact (gslS_sndX hg hd ha hb hp hs).symm.trans
    (ginConvEq hg e1.symm (ety.trans (gslS_sndT hg hd ha hb hp hs)))

end

end Gat
end TreeCalculus
