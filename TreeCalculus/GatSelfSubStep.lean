/-
# Substitution laws, stage 1: one-step equations over variables

The small equations from which the substitution laws of application and the
projections (`GatSelfSub`) and the internal reflexivity of the code equality
(`GatSelfSubRefl`) are assembled. Each is a judgement of `giPres` whose
subterms are variables of the GAT context (`Γ Δ : Con`, `σ : Sub Γ Δ`,
`t : Tm Δ A`, …), derived by the rewriting elaborator of `GatTTElab`, checked
by `check` in the kernel, and instantiated at closed terms through
admissibility of substitution (`ginInst`, `ginStepInst`), as in
`GatSelfCheckStep`. None of them uses a substitution law for application or
for the projections: where those are needed (the general laws of
`GatSelfSub`), the chain is cut so that the elaborator proves only the links
that are rewriting, and the remaining link is a Lean congruence with the
derived law `TT.appSub_derivable`, or with η for Σ.

The steps, with `N = ℕ`, `B = Bool`, `NB = Π ℕ Bool`, `σ↑ = gslLN` the lifting
along `ℕ` and `σ↑↑ = gslLL` the further lifting along `NB` (the substitution
under which `natrec`'s step lives):

* substitution under the symbols the code equality is built from:
  `(Id B y true)[σ] = Id B y[σ] true` (and with `false`), `(λ t)[σ] = λ (t[σ↑])` and
  `(if b ct cf)[σ] = if b[σ] ct[σ] cf[σ]` at the closed types, `(isZero n)[σ]`,
  `(pred n)[σ]`, `false[σ]`, `q[σ↑] = q`, and `(natrec NB cz cs n)[σ] =
  natrec NB cz[σ] cs[σ↑↑] n[σ]` (`gslS_idSubBT`, `gslS_idSubBF`, `gslS_lamSub`, `gslS_ifSub`,
  `gslS_isZeroSub`, `gslS_predSub`, `gslS_falseSub`, `gslS_qLift`, `gslS_recSub`);
* the variables of the step of `eq`: `(r[p])[σ↑↑↑] = r[p]`, and at the
  composite `κ = σ↑ ∘ ⟨u⟩` that β produces, `b[κ] = u` and `(r[p])[κ] = r[τ]`
  (`gslS_rpSub`, `gslS_bAt`, `gslS_rpAt`, `gslS_compB`);
* computation: `natrec NB cz cs 0 = cz`, `natrec NB cz cs (succ n) = cs[⟨⟨n⟩, natrec … n⟩]`,
  `isZero 0 = true`, `isZero (succ n) = false`, `pred (succ n) = n`,
  `if false ct cf = cf`, `r[⟨⟨m⟩, f⟩] = f` (`gslS_recZero`, `gslS_recSucc`,
  `gslS_isZeroZero`, `gslS_isZeroSucc`, `gslS_predSucc`, `gslS_ifFalse`, `gslS_rPair`);
* the rewriting links of the general laws: `(t · u)[σ] = ((app t)[σ↑])[⟨u[σ]⟩]`
  and `t[σ] · u[σ] = (app (t[σ]))[⟨u[σ]⟩]` (`gslS_aplR3`, `gslS_apl38`), the
  annotations of application at `ℕ → Bool` (`gslS_a5L`, `gslS_a5R`, `gslS_a5T`),
  and, with a configuration of the elaborator that leaves out η for Σ
  (`gslCfgNE`), `fst ((fst p, snd p)[σ]) = (fst p)[σ]`,
  `snd ((fst p, snd p)[σ]) = (snd p)[σ]` and the type of the latter
  (`gslS_fstX`, `gslS_sndX`, `gslS_sndT`);
* typing: `σ↑ : Sub (Γ.ℕ) (Δ.ℕ)` and `σ↑↑ : Sub (Γ.ℕ.NB) (Δ.ℕ.NB)` (`gslT_LN`, `gslT_LL`).

* `gslInstE`, `gslTyInst`         instances of a checked equation or typing over variables
* `gslLN`, `gslLL`, `gslRP`, `gslBody`, `gslKap`   the lifted substitutions, the parts of
                                  the step of `eq`, the composite `κ`

Not proved here. Nothing about the elaborator; every step is checked by
`check`. The configuration without η for Σ is used only to find derivations;
they are checked against `giPres` itself, which has η.
-/
import TreeCalculus.GatSelfCheckStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## Instances -/

/-- **An instance of a checked equation over variables.** -/
theorem gslInstE {G : Ctx} {l r : Tm} {A : Srt} {d : Deriv}
    (h : check giPres (ginStepJ G l r A) d = true) (σ : List Tm)
    (hσ : Derivable giPres (.args [] σ σ G)) : GinE (l.subst σ) (r.subst σ) (A.subst σ) :=
  ginInst (check_sound _ h) trivial σ hσ

/-- An instance of a checked typing judgement over variables. -/
theorem gslTyInst {G : Ctx} {t : Tm} {A : Srt}
    (h : check giPres (.tm G t A) (ttTm giCfg G t A) = true) (σ : List Tm)
    (hσ : Derivable giPres (.args [] σ σ G)) : GinT (t.subst σ) (A.subst σ) :=
  ginInst (check_sound _ h) trivial σ hσ

/-- The elaborator without η for Σ (axiom 45), so that `(fst p, snd p)[σ]` is
pushed into the pair rather than contracted. Only for finding derivations. -/
def gslCfgNE : TtCfg := ⟨giPres, giRules.filter (fun r => r.1 != 45), giNann⟩

/-- A step derived by `gslCfgNE`. -/
def gslStepDNE (G : Ctx) (l r : Tm) (A : Srt) : Deriv := ttEq gslCfgNE G l r A

/-! ## The terms -/

/-- `σ↑ : Sub (Γ.ℕ) (Δ.ℕ)`, the lifting of `σ : Sub Γ Δ` along `ℕ`. -/
def gslLN (g d s : Tm) : Tm := Examples.TT.liftS g d (giNatTy d) s

/-- `σ↑↑ : Sub (Γ.ℕ.NB) (Δ.ℕ.NB)`, the substitution of the step of a `natrec`
into `Π ℕ Bool` under `σ` (declaration 82). -/
def gslLL (g d s : Tm) : Tm :=
  Examples.TT.liftS (giNE g) (giNE d) (ginNB (giNE d)) (gslLN g d s)

/-- `r[p] : Tm (g.ℕ.NB.ℕ) NB`, the previous function in the step of `eq`. -/
def gslRP (g : Tm) : Tm :=
  tmSub (ginEK g) (ginEH g) (ginNB (ginEH g)) (ginER g) (pS (ginEH g) (giNatTy (ginEH g)))

/-- The body `if isZero b then false else r[p] · pred b` of the step of `eq`. -/
def gslBody (g : Tm) : Tm :=
  Examples.TT.ifTm (ginEK g) (ginBo (Examples.TT.boolE (ginEK g))) (ginFf (ginEK g)) (ginEqRec g)
    (giIsZeroI (ginEK g) (ginEB g))

theorem gslStep_eq (g : Tm) :
    ginEqStep g = Examples.TT.lamTm (ginEH g) (giNatTy (ginEH g)) (ginBo (ginEK g)) (gslBody g) :=
  rfl

theorem gslRec_eq (g : Tm) :
    ginEqRec g = Examples.TT.aplTm (ginEK g) (giNatTy (ginEK g)) (ginBo (giNE (ginEK g))) (gslRP g)
      (giPredI (ginEK g) (ginEB g)) := rfl

/-- The composite `κ = τ↑ ∘ ⟨u⟩ : Sub X (Y.ℕ.NB.ℕ)` for `τ : Sub X (Y.ℕ.NB)`. -/
def gslKap (X Y t u : Tm) : Tm :=
  compS X (giNE X) (ginEK Y) (giSgN X u) (gslLN X (ginEH Y) t)

/-! ## Contexts of the steps -/

/-- `Γ Δ : Con, σ : Sub Γ Δ, t : Tm (Δ.ℕ) Bool`. -/
def gslCtxL : Ctx := ginSubCtx ++ [TmS (giNE (v 1)) (ginBo (giNE (v 1)))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, ct cf b : Tm Δ Bool`. -/
def gslCtxI : Ctx := ginSubCtx ++ [TmS (v 1) (ginBo (v 1)), TmS (v 1) (ginBo (v 1)), TmS (v 1) (ginBo (v 1))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, cz : Tm Δ NB, cs : Tm (Δ.ℕ.NB) NB, n : Tm Δ ℕ`. -/
def gslCtxR : Ctx :=
  ginSubCtx ++ [TmS (v 1) (ginNB (v 1)), TmS (ginEH (v 1)) (ginNB (ginEH (v 1))), TmS (v 1) (giNatTy (v 1))]
/-- `X Z : Con, σ : Sub (X.ℕ) Z, t : Tm Z Bool, u : Tm X ℕ`. -/
def gslCtxC : Ctx :=
  [Con, Con, Sub (giNE (v 0)) (v 1), TmS (v 1) (ginBo (v 1)), TmS (v 0) (giNatTy (v 0))]
/-- `X Y : Con, τ : Sub X (Y.ℕ.NB), u : Tm X ℕ`. -/
def gslCtxK : Ctx := [Con, Con, Sub (v 0) (ginEH (v 1)), TmS (v 0) (giNatTy (v 0))]
/-- `Γ : Con, cz : Tm Γ NB, cs : Tm (Γ.ℕ.NB) NB`. -/
def gslCtxZ : Ctx := [Con, TmS (v 0) (ginNB (v 0)), TmS (ginEH (v 0)) (ginNB (ginEH (v 0)))]
/-- `gslCtxZ` and `n : Tm Γ ℕ`. -/
def gslCtxS : Ctx := gslCtxZ ++ [TmS (v 0) (giNatTy (v 0))]
/-- `Γ : Con, ct cf : Tm Γ Bool`. -/
def gslCtxBB : Ctx := [Con, TmS (v 0) (ginBo (v 0)), TmS (v 0) (ginBo (v 0))]
/-- `Γ : Con, m : Tm Γ ℕ, f : Tm Γ NB`. -/
def gslCtxMF : Ctx := [Con, TmS (v 0) (giNatTy (v 0)), TmS (v 0) (ginNB (v 0))]

/-! ## Typing of the lifted substitutions -/

theorem gslT_LN_c : check giPres (.tm ginSubCtx (gslLN (v 0) (v 1) (v 2)) (Sub (giNE (v 0)) (giNE (v 1))))
    (ttTm giCfg ginSubCtx (gslLN (v 0) (v 1) (v 2)) (Sub (giNE (v 0)) (giNE (v 1)))) = true := by
  decide +kernel

theorem gslT_LL_c : check giPres (.tm ginSubCtx (gslLL (v 0) (v 1) (v 2)) (Sub (ginEH (v 0)) (ginEH (v 1))))
    (ttTm giCfg ginSubCtx (gslLL (v 0) (v 1) (v 2)) (Sub (ginEH (v 0)) (ginEH (v 1)))) = true := by
  decide +kernel

/-! ## Substitution steps -/

theorem gslS_idSubBT_c : check giPres
    (ginStepJ ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (v 3) (ginTt (v 1))) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2)) (ginTt (v 0))) (Ty (v 0)))
    (ginStepD ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (v 3) (ginTt (v 1))) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2)) (ginTt (v 0))) (Ty (v 0))) =
    true := by decide +kernel

theorem gslS_idSubBF_c : check giPres
    (ginStepJ ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (v 3) (ginFf (v 1))) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2)) (ginFf (v 0))) (Ty (v 0)))
    (ginStepD ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (v 3) (ginFf (v 1))) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2)) (ginFf (v 0))) (Ty (v 0))) =
    true := by decide +kernel

theorem gslS_lamSub_c : check giPres
    (ginStepJ gslCtxL
      (tmSub (v 0) (v 1) (ginNB (v 1)) (Examples.TT.lamTm (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3)) (v 2))
      (Examples.TT.lamTm (v 0) (giNatTy (v 0)) (ginBo (giNE (v 0)))
        (tmSub (giNE (v 0)) (giNE (v 1)) (ginBo (giNE (v 1))) (v 3) (gslLN (v 0) (v 1) (v 2))))
      (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxL
      (tmSub (v 0) (v 1) (ginNB (v 1)) (Examples.TT.lamTm (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3)) (v 2))
      (Examples.TT.lamTm (v 0) (giNatTy (v 0)) (ginBo (giNE (v 0)))
        (tmSub (giNE (v 0)) (giNE (v 1)) (ginBo (giNE (v 1))) (v 3) (gslLN (v 0) (v 1) (v 2))))
      (TmS (v 0) (ginNB (v 0)))) = true := by decide +kernel

theorem gslS_ifSub_c : check giPres
    (ginStepJ gslCtxI
      (tmSub (v 0) (v 1) (ginBo (v 1)) (Examples.TT.ifTm (v 1) (ginBo (Examples.TT.boolE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (Examples.TT.ifTm (v 0) (ginBo (Examples.TT.boolE (v 0))) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))
        (tmSub (v 0) (v 1) (ginBo (v 1)) (v 4) (v 2)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 5) (v 2)))
      (TmS (v 0) (ginBo (v 0))))
    (ginStepD gslCtxI
      (tmSub (v 0) (v 1) (ginBo (v 1)) (Examples.TT.ifTm (v 1) (ginBo (Examples.TT.boolE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (Examples.TT.ifTm (v 0) (ginBo (Examples.TT.boolE (v 0))) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))
        (tmSub (v 0) (v 1) (ginBo (v 1)) (v 4) (v 2)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 5) (v 2)))
      (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem gslS_isZeroSub_c : check giPres
    (ginStepJ ginSubN (tmSub (v 0) (v 1) (ginBo (v 1)) (giIsZeroI (v 1) (v 3)) (v 2))
      (giIsZeroI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginSubN (tmSub (v 0) (v 1) (ginBo (v 1)) (giIsZeroI (v 1) (v 3)) (v 2))
      (giIsZeroI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem gslS_predSub_c : check giPres
    (ginStepJ ginSubN (tmSub (v 0) (v 1) (giNatTy (v 1)) (giPredI (v 1) (v 3)) (v 2))
      (giPredI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginSubN (tmSub (v 0) (v 1) (giNatTy (v 1)) (giPredI (v 1) (v 3)) (v 2))
      (giPredI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

theorem gslS_falseSub_c : check giPres
    (ginStepJ ginSubCtx (tmSub (v 0) (v 1) (ginBo (v 1)) (ginFf (v 1)) (v 2)) (ginFf (v 0))
      (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginSubCtx (tmSub (v 0) (v 1) (ginBo (v 1)) (ginFf (v 1)) (v 2)) (ginFf (v 0))
      (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem gslS_qLift_c : check giPres
    (ginStepJ ginSubCtx
      (tmSub (giNE (v 0)) (giNE (v 1)) (giNatTy (giNE (v 1))) (qS (v 1) (giNatTy (v 1))) (gslLN (v 0) (v 1) (v 2)))
      (qS (v 0) (giNatTy (v 0))) (TmS (giNE (v 0)) (giNatTy (giNE (v 0)))))
    (ginStepD ginSubCtx
      (tmSub (giNE (v 0)) (giNE (v 1)) (giNatTy (giNE (v 1))) (qS (v 1) (giNatTy (v 1))) (gslLN (v 0) (v 1) (v 2)))
      (qS (v 0) (giNatTy (v 0))) (TmS (giNE (v 0)) (giNatTy (giNE (v 0))))) = true := by decide +kernel

theorem gslS_recSub_c : check giPres
    (ginStepJ gslCtxR
      (tmSub (v 0) (v 1) (ginNB (v 1)) (giRec (v 1) (ginNB (giNE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (giRec (v 0) (ginNB (giNE (v 0))) (tmSub (v 0) (v 1) (ginNB (v 1)) (v 3) (v 2))
        (tmSub (ginEH (v 0)) (ginEH (v 1)) (ginNB (ginEH (v 1))) (v 4) (gslLL (v 0) (v 1) (v 2)))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
      (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxR
      (tmSub (v 0) (v 1) (ginNB (v 1)) (giRec (v 1) (ginNB (giNE (v 1))) (v 3) (v 4) (v 5)) (v 2))
      (giRec (v 0) (ginNB (giNE (v 0))) (tmSub (v 0) (v 1) (ginNB (v 1)) (v 3) (v 2))
        (tmSub (ginEH (v 0)) (ginEH (v 1)) (ginNB (ginEH (v 1))) (v 4) (gslLL (v 0) (v 1) (v 2)))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
      (TmS (v 0) (ginNB (v 0)))) = true := by decide +kernel

theorem gslS_rpSub_c : check giPres
    (ginStepJ ginSubCtx
      (tmSub (ginEK (v 0)) (ginEK (v 1)) (ginNB (ginEK (v 1))) (gslRP (v 1))
        (gslLN (ginEH (v 0)) (ginEH (v 1)) (gslLL (v 0) (v 1) (v 2))))
      (gslRP (v 0)) (TmS (ginEK (v 0)) (ginNB (ginEK (v 0)))))
    (ginStepD ginSubCtx
      (tmSub (ginEK (v 0)) (ginEK (v 1)) (ginNB (ginEK (v 1))) (gslRP (v 1))
        (gslLN (ginEH (v 0)) (ginEH (v 1)) (gslLL (v 0) (v 1) (v 2))))
      (gslRP (v 0)) (TmS (ginEK (v 0)) (ginNB (ginEK (v 0))))) = true := by decide +kernel

theorem gslS_compB_c : check giPres
    (ginStepJ gslCtxC
      (tmSub (v 0) (giNE (v 0)) (ginBo (giNE (v 0))) (tmSub (giNE (v 0)) (v 1) (ginBo (v 1)) (v 3) (v 2))
        (giSgN (v 0) (v 4)))
      (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (compS (v 0) (giNE (v 0)) (v 1) (giSgN (v 0) (v 4)) (v 2)))
      (TmS (v 0) (ginBo (v 0))))
    (ginStepD gslCtxC
      (tmSub (v 0) (giNE (v 0)) (ginBo (giNE (v 0))) (tmSub (giNE (v 0)) (v 1) (ginBo (v 1)) (v 3) (v 2))
        (giSgN (v 0) (v 4)))
      (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (compS (v 0) (giNE (v 0)) (v 1) (giSgN (v 0) (v 4)) (v 2)))
      (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem gslS_bAt_c : check giPres
    (ginStepJ gslCtxK
      (tmSub (v 0) (ginEK (v 1)) (giNatTy (ginEK (v 1))) (ginEB (v 1)) (gslKap (v 0) (v 1) (v 2) (v 3)))
      (v 3) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD gslCtxK
      (tmSub (v 0) (ginEK (v 1)) (giNatTy (ginEK (v 1))) (ginEB (v 1)) (gslKap (v 0) (v 1) (v 2) (v 3)))
      (v 3) (TmS (v 0) (giNatTy (v 0)))) = true := by decide +kernel

theorem gslS_rpAt_c : check giPres
    (ginStepJ gslCtxK
      (tmSub (v 0) (ginEK (v 1)) (ginNB (ginEK (v 1))) (gslRP (v 1)) (gslKap (v 0) (v 1) (v 2) (v 3)))
      (tmSub (v 0) (ginEH (v 1)) (ginNB (ginEH (v 1))) (ginER (v 1)) (v 2)) (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxK
      (tmSub (v 0) (ginEK (v 1)) (ginNB (ginEK (v 1))) (gslRP (v 1)) (gslKap (v 0) (v 1) (v 2) (v 3)))
      (tmSub (v 0) (ginEH (v 1)) (ginNB (ginEH (v 1))) (ginER (v 1)) (v 2)) (TmS (v 0) (ginNB (v 0)))) =
    true := by decide +kernel

/-! ## Computation steps -/

theorem gslS_recZero_c : check giPres
    (ginStepJ gslCtxZ (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (giZero (v 0))) (v 1)
      (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxZ (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (giZero (v 0))) (v 1)
      (TmS (v 0) (ginNB (v 0)))) = true := by decide +kernel

theorem gslS_recSucc_c : check giPres
    (ginStepJ gslCtxS (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (giSucc (v 0) (v 3)))
      (tmSub (v 0) (ginEH (v 0)) (ginNB (ginEH (v 0))) (v 2)
        (pair (v 0) (giNE (v 0)) (ginNB (giNE (v 0))) (giSgN (v 0) (v 3))
          (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (v 3))))
      (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxS (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (giSucc (v 0) (v 3)))
      (tmSub (v 0) (ginEH (v 0)) (ginNB (ginEH (v 0))) (v 2)
        (pair (v 0) (giNE (v 0)) (ginNB (giNE (v 0))) (giSgN (v 0) (v 3))
          (giRec (v 0) (ginNB (giNE (v 0))) (v 1) (v 2) (v 3))))
      (TmS (v 0) (ginNB (v 0)))) = true := by decide +kernel

theorem gslS_isZeroZero_c : check giPres
    (ginStepJ [Con] (giIsZeroI (v 0) (giZero (v 0))) (ginTt (v 0)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD [Con] (giIsZeroI (v 0) (giZero (v 0))) (ginTt (v 0)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem gslS_isZeroSucc_c : check giPres
    (ginStepJ ginCtxN (giIsZeroI (v 0) (giSucc (v 0) (v 1))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginCtxN (giIsZeroI (v 0) (giSucc (v 0) (v 1))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem gslS_predSucc_c : check giPres
    (ginStepJ ginCtxN (giPredI (v 0) (giSucc (v 0) (v 1))) (v 1) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginCtxN (giPredI (v 0) (giSucc (v 0) (v 1))) (v 1) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

theorem gslS_ifFalse_c : check giPres
    (ginStepJ gslCtxBB (Examples.TT.ifTm (v 0) (ginBo (Examples.TT.boolE (v 0))) (v 1) (v 2) (ginFf (v 0)))
      (v 2) (TmS (v 0) (ginBo (v 0))))
    (ginStepD gslCtxBB (Examples.TT.ifTm (v 0) (ginBo (Examples.TT.boolE (v 0))) (v 1) (v 2) (ginFf (v 0)))
      (v 2) (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem gslS_rPair_c : check giPres
    (ginStepJ gslCtxMF
      (tmSub (v 0) (ginEH (v 0)) (ginNB (ginEH (v 0))) (ginER (v 0))
        (pair (v 0) (giNE (v 0)) (ginNB (giNE (v 0))) (giSgN (v 0) (v 1)) (v 2)))
      (v 2) (TmS (v 0) (ginNB (v 0))))
    (ginStepD gslCtxMF
      (tmSub (v 0) (ginEH (v 0)) (ginNB (ginEH (v 0))) (ginER (v 0))
        (pair (v 0) (giNE (v 0)) (ginNB (giNE (v 0))) (giSgN (v 0) (v 1)) (v 2)))
      (v 2) (TmS (v 0) (ginNB (v 0)))) = true := by decide +kernel

/-! ## The rewriting links of the general laws -/

/-- `A[σ]`, `B[σ↑]` for `σ : Sub Γ Δ`, `A : Ty Δ`, `B : Ty (Δ.A)`. -/
def gslAS (g d a s : Tm) : Tm := tySub g d a s
def gslBL (g d a b s : Tm) : Tm :=
  tySub (ext g (gslAS g d a s)) (ext d a) b (Examples.TT.liftS g d a s)

/-- `(t · u)[σ]`, at the type `B[⟨u⟩]` of `t · u`. -/
def gslAplLc (g d a b t u s : Tm) : Tm :=
  tmSub g d (tySub d (ext d a) b (Examples.TT.sgS d a u)) (Examples.TT.aplTm d a b t u) s
/-- `t[σ] · u[σ]`, where `t[σ]` is used at `Π A[σ] B[σ↑]`. -/
def gslAplRc (g d a b t u s : Tm) : Tm :=
  Examples.TT.aplTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.piTy d a b) t s)
    (tmSub g d a u s)
/-- `⟨u[σ]⟩ : Sub Γ (Γ.A[σ])`. -/
def gslSgU (g d a u s : Tm) : Tm := Examples.TT.sgS g (gslAS g d a s) (tmSub g d a u s)
/-- `(app (t[σ]))[⟨u[σ]⟩]`, the unfolding of `t[σ] · u[σ]`. -/
def gslAplR2c (g d a b t u s : Tm) : Tm :=
  tmSub g (ext g (gslAS g d a s)) (gslBL g d a b s)
    (Examples.TT.appTm g (gslAS g d a s) (gslBL g d a b s) (tmSub g d (Examples.TT.piTy d a b) t s))
    (gslSgU g d a u s)
/-- `((app t)[σ↑])[⟨u[σ]⟩]`. -/
def gslAplR3c (g d a b t u s : Tm) : Tm :=
  tmSub g (ext g (gslAS g d a s)) (gslBL g d a b s)
    (tmSub (ext g (gslAS g d a s)) (ext d a) b (Examples.TT.appTm d a b t) (Examples.TT.liftS g d a s))
    (gslSgU g d a u s)
/-- `B[σ↑][⟨u[σ]⟩]`, the type of `t[σ] · u[σ]`. -/
def gslAplTy (g d a b u s : Tm) : Tm := tySub g (ext g (gslAS g d a s)) (gslBL g d a b s) (gslSgU g d a u s)

/-- `Γ Δ : Con, A : Ty Δ, B : Ty (Δ.A), t : Tm Δ (Π A B), u : Tm Δ A, σ : Sub Γ Δ`. -/
def gslAplCtx : Ctx :=
  [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), TmS (v 1) (Examples.TT.piTy (v 1) (v 2) (v 3)), TmS (v 1) (v 2),
   Sub (v 0) (v 1)]

theorem gslS_aplR3_c : check giPres
    (ginStepJ gslAplCtx (gslAplLc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      (gslAplR3c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (TmS (v 0) (gslAplTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6))))
    (ginStepD gslAplCtx (gslAplLc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      (gslAplR3c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (TmS (v 0) (gslAplTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)))) =
    true := by decide +kernel

theorem gslS_apl38_c : check giPres
    (ginStepJ gslAplCtx (gslAplR2c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      (gslAplRc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (TmS (v 0) (gslAplTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6))))
    (ginStepD gslAplCtx (gslAplR2c (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))
      (gslAplRc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) (TmS (v 0) (gslAplTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)))) =
    true := by decide +kernel

/-- `Γ Δ : Con, σ : Sub Γ Δ, f : Tm Δ NB, u : Tm Δ ℕ`. -/
def gslCtx5 : Ctx := ginSubCtx ++ [TmS (v 1) (ginNB (v 1)), TmS (v 1) (giNatTy (v 1))]

/-- `(f · u)[σ]` at `Bool`, and `f[σ] · u[σ]` with the annotations `ℕ`, `Bool`. -/
def gslApl5L (g d s f u : Tm) : Tm :=
  tmSub g d (ginBo d) (Examples.TT.aplTm d (giNatTy d) (ginBo (giNE d)) f u) s
def gslApl5R (g d s f u : Tm) : Tm :=
  Examples.TT.aplTm g (giNatTy g) (ginBo (giNE g)) (tmSub g d (ginNB d) f s) (tmSub g d (giNatTy d) u s)

theorem gslS_a5L_c : check giPres
    (ginStepJ gslCtx5 (gslApl5L (v 0) (v 1) (v 2) (v 3) (v 4))
      (gslAplLc (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3) (v 4) (v 2)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD gslCtx5 (gslApl5L (v 0) (v 1) (v 2) (v 3) (v 4))
      (gslAplLc (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3) (v 4) (v 2)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem gslS_a5R_c : check giPres
    (ginStepJ gslCtx5 (gslAplRc (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3) (v 4) (v 2))
      (gslApl5R (v 0) (v 1) (v 2) (v 3) (v 4)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD gslCtx5 (gslAplRc (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 3) (v 4) (v 2))
      (gslApl5R (v 0) (v 1) (v 2) (v 3) (v 4)) (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem gslS_a5T_c : check giPres
    (ginStepJ gslCtx5 (gslAplTy (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 4) (v 2)) (ginBo (v 0))
      (Ty (v 0)))
    (ginStepD gslCtx5 (gslAplTy (v 0) (v 1) (giNatTy (v 1)) (ginBo (giNE (v 1))) (v 4) (v 2)) (ginBo (v 0))
      (Ty (v 0))) = true := by decide +kernel

/-- `Γ Δ : Con, A : Ty Δ, B : Ty (Δ.A), p : Tm Δ (Σ A B), σ : Sub Γ Δ`. -/
def gslSgCtx : Ctx :=
  [Con, Con, Ty (v 1), Ty (ext (v 1) (v 2)), TmS (v 1) (Examples.TT.sgTy (v 1) (v 2) (v 3)), Sub (v 0) (v 1)]

/-- `(fst p, snd p)[σ]`. -/
def gslXin (g d a b p s : Tm) : Tm :=
  tmSub g d (Examples.TT.sgTy d a b)
    (Examples.TT.prTm d a b (Examples.TT.fstTm d a b p) (Examples.TT.sndTm d a b p)) s
/-- `fst ((fst p, snd p)[σ])` and `snd ((fst p, snd p)[σ])`. -/
def gslXf (g d a b p s : Tm) : Tm := Examples.TT.fstTm g (gslAS g d a s) (gslBL g d a b s) (gslXin g d a b p s)
def gslXs (g d a b p s : Tm) : Tm := Examples.TT.sndTm g (gslAS g d a s) (gslBL g d a b s) (gslXin g d a b p s)
/-- `B[⟨fst p⟩]` over `Δ`, the type of `snd p`. -/
def gslSndTyD (d a b p : Tm) : Tm := tySub d (ext d a) b (Examples.TT.sgS d a (Examples.TT.fstTm d a b p))
/-- `B[σ↑][⟨x⟩]` over `Γ`, for `x : Tm Γ A[σ]`. -/
def gslSndTyG (g d a b s x : Tm) : Tm :=
  tySub g (ext g (gslAS g d a s)) (gslBL g d a b s) (Examples.TT.sgS g (gslAS g d a s) x)

theorem gslS_fstX_c : check giPres
    (ginStepJ gslSgCtx (gslXf (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (tmSub (v 0) (v 1) (v 2) (Examples.TT.fstTm (v 1) (v 2) (v 3) (v 4)) (v 5)) (TmS (v 0) (gslAS (v 0) (v 1) (v 2) (v 5))))
    (gslStepDNE gslSgCtx (gslXf (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (tmSub (v 0) (v 1) (v 2) (Examples.TT.fstTm (v 1) (v 2) (v 3) (v 4)) (v 5)) (TmS (v 0) (gslAS (v 0) (v 1) (v 2) (v 5)))) =
    true := by decide +kernel

theorem gslS_sndX_c : check giPres
    (ginStepJ gslSgCtx (gslXs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (tmSub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (Examples.TT.sndTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (TmS (v 0) (tySub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (v 5))))
    (gslStepDNE gslSgCtx (gslXs (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      (tmSub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (Examples.TT.sndTm (v 1) (v 2) (v 3) (v 4)) (v 5))
      (TmS (v 0) (tySub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (v 5)))) = true := by decide +kernel

theorem gslS_sndT_c : check giPres
    (ginStepJ gslSgCtx (gslSndTyG (v 0) (v 1) (v 2) (v 3) (v 5) (gslXf (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
      (tySub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (v 5)) (Ty (v 0)))
    (gslStepDNE gslSgCtx (gslSndTyG (v 0) (v 1) (v 2) (v 3) (v 5) (gslXf (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)))
      (tySub (v 0) (v 1) (gslSndTyD (v 1) (v 2) (v 3) (v 4)) (v 5)) (Ty (v 0))) = true := by decide +kernel

/-! ## Instances at closed terms -/

section
variable {g d s n t u X Y Z a b f p y cz cs m ct cf : Tm}

theorem gslT_LN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gslLN g d s) (Sub (giNE g) (giNE d)) :=
  gslTyInst gslT_LN_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gslT_LL (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gslLL g d s) (Sub (ginEH g) (ginEH d)) :=
  gslTyInst gslT_LL_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gslS_idSubBT (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hy : GinT y (TmS d (ginBo d))) :
    GinE (tySub g d (giIdTy d (ginBo d) y (ginTt d)) s)
      (giIdTy g (ginBo g) (tmSub g d (ginBo d) y s) (ginTt g)) (Ty g) :=
  gslInstE gslS_idSubBT_c [g, d, s, y]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hy (.argsNil .teleNil)))))

theorem gslS_idSubBF (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hy : GinT y (TmS d (ginBo d))) :
    GinE (tySub g d (giIdTy d (ginBo d) y (ginFf d)) s)
      (giIdTy g (ginBo g) (tmSub g d (ginBo d) y s) (ginFf g)) (Ty g) :=
  gslInstE gslS_idSubBF_c [g, d, s, y]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hy (.argsNil .teleNil)))))

theorem gslS_lamSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ht : GinT t (TmS (giNE d) (ginBo (giNE d)))) :
    GinE (tmSub g d (ginNB d) (Examples.TT.lamTm d (giNatTy d) (ginBo (giNE d)) t) s)
      (Examples.TT.lamTm g (giNatTy g) (ginBo (giNE g))
        (tmSub (giNE g) (giNE d) (ginBo (giNE d)) t (gslLN g d s)))
      (TmS g (ginNB g)) :=
  gslInstE gslS_lamSub_c [g, d, s, t]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons ht (.argsNil .teleNil)))))

theorem gslS_ifSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hct : GinT ct (TmS d (ginBo d))) (hcf : GinT cf (TmS d (ginBo d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (tmSub g d (ginBo d) (Examples.TT.ifTm d (ginBo (Examples.TT.boolE d)) ct cf b) s)
      (Examples.TT.ifTm g (ginBo (Examples.TT.boolE g)) (tmSub g d (ginBo d) ct s)
        (tmSub g d (ginBo d) cf s) (tmSub g d (ginBo d) b s))
      (TmS g (ginBo g)) :=
  gslInstE gslS_ifSub_c [g, d, s, ct, cf, b]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hct (.argsCons hcf (.argsCons hb
      (.argsNil .teleNil)))))))

theorem gslS_isZeroSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginBo d) (giIsZeroI d n) s) (giIsZeroI g (tmSub g d (giNatTy d) n s))
      (TmS g (ginBo g)) :=
  gslInstE gslS_isZeroSub_c [g, d, s, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hn (.argsNil .teleNil)))))

theorem gslS_predSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (giPredI d n) s) (giPredI g (tmSub g d (giNatTy d) n s))
      (TmS g (giNatTy g)) :=
  gslInstE gslS_predSub_c [g, d, s, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hn (.argsNil .teleNil)))))

theorem gslS_falseSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (ginBo d) (ginFf d) s) (ginFf g) (TmS g (ginBo g)) :=
  gslInstE gslS_falseSub_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gslS_qLift (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (giNE g) (giNE d) (giNatTy (giNE d)) (qS d (giNatTy d)) (gslLN g d s))
      (qS g (giNatTy g)) (TmS (giNE g) (giNatTy (giNE g))) :=
  gslInstE gslS_qLift_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gslS_recSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT cz (TmS d (ginNB d))) (hcs : GinT cs (TmS (ginEH d) (ginNB (ginEH d))))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginNB d) (giRec d (ginNB (giNE d)) cz cs n) s)
      (giRec g (ginNB (giNE g)) (tmSub g d (ginNB d) cz s)
        (tmSub (ginEH g) (ginEH d) (ginNB (ginEH d)) cs (gslLL g d s)) (tmSub g d (giNatTy d) n s))
      (TmS g (ginNB g)) :=
  gslInstE gslS_recSub_c [g, d, s, cz, cs, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hz (.argsCons hcs (.argsCons hn
      (.argsNil .teleNil)))))))

theorem gslS_rpSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (ginEK g) (ginEK d) (ginNB (ginEK d)) (gslRP d) (gslLN (ginEH g) (ginEH d) (gslLL g d s)))
      (gslRP g) (TmS (ginEK g) (ginNB (ginEK g))) :=
  gslInstE gslS_rpSub_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gslS_compB (hX : GinT X Con) (hZ : GinT Z Con) (hs : GinT s (Sub (giNE X) Z))
    (ht : GinT t (TmS Z (ginBo Z))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (tmSub X (giNE X) (ginBo (giNE X)) (tmSub (giNE X) Z (ginBo Z) t s) (giSgN X u))
      (tmSub X Z (ginBo Z) t (compS X (giNE X) Z (giSgN X u) s)) (TmS X (ginBo X)) :=
  gslInstE gslS_compB_c [X, Z, s, t, u]
    (.argsCons hX (.argsCons hZ (.argsCons hs (.argsCons ht (.argsCons hu (.argsNil .teleNil))))))

theorem gslS_bAt (hX : GinT X Con) (hY : GinT Y Con) (ht : GinT t (Sub X (ginEH Y)))
    (hu : GinT u (TmS X (giNatTy X))) :
    GinE (tmSub X (ginEK Y) (giNatTy (ginEK Y)) (ginEB Y) (gslKap X Y t u)) u (TmS X (giNatTy X)) :=
  gslInstE gslS_bAt_c [X, Y, t, u]
    (.argsCons hX (.argsCons hY (.argsCons ht (.argsCons hu (.argsNil .teleNil)))))

theorem gslS_rpAt (hX : GinT X Con) (hY : GinT Y Con) (ht : GinT t (Sub X (ginEH Y)))
    (hu : GinT u (TmS X (giNatTy X))) :
    GinE (tmSub X (ginEK Y) (ginNB (ginEK Y)) (gslRP Y) (gslKap X Y t u))
      (tmSub X (ginEH Y) (ginNB (ginEH Y)) (ginER Y) t) (TmS X (ginNB X)) :=
  gslInstE gslS_rpAt_c [X, Y, t, u]
    (.argsCons hX (.argsCons hY (.argsCons ht (.argsCons hu (.argsNil .teleNil)))))

theorem gslS_recZero (hg : GinT g Con) (hz : GinT cz (TmS g (ginNB g)))
    (hcs : GinT cs (TmS (ginEH g) (ginNB (ginEH g)))) :
    GinE (giRec g (ginNB (giNE g)) cz cs (giZero g)) cz (TmS g (ginNB g)) :=
  gslInstE gslS_recZero_c [g, cz, cs] (.argsCons hg (.argsCons hz (.argsCons hcs (.argsNil .teleNil))))

theorem gslS_recSucc (hg : GinT g Con) (hz : GinT cz (TmS g (ginNB g)))
    (hcs : GinT cs (TmS (ginEH g) (ginNB (ginEH g)))) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giRec g (ginNB (giNE g)) cz cs (giSucc g n))
      (tmSub g (ginEH g) (ginNB (ginEH g)) cs
        (pair g (giNE g) (ginNB (giNE g)) (giSgN g n) (giRec g (ginNB (giNE g)) cz cs n)))
      (TmS g (ginNB g)) :=
  gslInstE gslS_recSucc_c [g, cz, cs, n]
    (.argsCons hg (.argsCons hz (.argsCons hcs (.argsCons hn (.argsNil .teleNil)))))

theorem gslS_isZeroZero (hg : GinT g Con) :
    GinE (giIsZeroI g (giZero g)) (ginTt g) (TmS g (ginBo g)) :=
  gslInstE gslS_isZeroZero_c [g] (.argsCons hg (.argsNil .teleNil))

theorem gslS_isZeroSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giIsZeroI g (giSucc g n)) (ginFf g) (TmS g (ginBo g)) :=
  gslInstE gslS_isZeroSucc_c [g, n] (.argsCons hg (.argsCons hn (.argsNil .teleNil)))

theorem gslS_predSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giPredI g (giSucc g n)) n (TmS g (giNatTy g)) :=
  gslInstE gslS_predSucc_c [g, n] (.argsCons hg (.argsCons hn (.argsNil .teleNil)))

theorem gslS_ifFalse (hg : GinT g Con) (hct : GinT ct (TmS g (ginBo g))) (hcf : GinT cf (TmS g (ginBo g))) :
    GinE (Examples.TT.ifTm g (ginBo (Examples.TT.boolE g)) ct cf (ginFf g)) cf (TmS g (ginBo g)) :=
  gslInstE gslS_ifFalse_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

theorem gslS_rPair (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g))) (hf : GinT f (TmS g (ginNB g))) :
    GinE (tmSub g (ginEH g) (ginNB (ginEH g)) (ginER g)
        (pair g (giNE g) (ginNB (giNE g)) (giSgN g m) f)) f (TmS g (ginNB g)) :=
  gslInstE gslS_rPair_c [g, m, f] (.argsCons hg (.argsCons hm (.argsCons hf (.argsNil .teleNil))))

theorem gslS_aplR3 (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (ht : GinT t (TmS d (Examples.TT.piTy d a b))) (hu : GinT u (TmS d a)) (hs : GinT s (Sub g d)) :
    GinE (gslAplLc g d a b t u s) (gslAplR3c g d a b t u s) (TmS g (gslAplTy g d a b u s)) :=
  gslInstE gslS_aplR3_c [g, d, a, b, t, u, s]
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons ht (.argsCons hu (.argsCons hs
      (.argsNil .teleNil))))))))

theorem gslS_apl38 (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (ht : GinT t (TmS d (Examples.TT.piTy d a b))) (hu : GinT u (TmS d a)) (hs : GinT s (Sub g d)) :
    GinE (gslAplR2c g d a b t u s) (gslAplRc g d a b t u s) (TmS g (gslAplTy g d a b u s)) :=
  gslInstE gslS_apl38_c [g, d, a, b, t, u, s]
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons ht (.argsCons hu (.argsCons hs
      (.argsNil .teleNil))))))))

theorem gslS_a5L (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslApl5L g d s f u) (gslAplLc g d (giNatTy d) (ginBo (giNE d)) f u s) (TmS g (ginBo g)) :=
  gslInstE gslS_a5L_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem gslS_a5R (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslAplRc g d (giNatTy d) (ginBo (giNE d)) f u s) (gslApl5R g d s f u) (TmS g (ginBo g)) :=
  gslInstE gslS_a5R_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem gslS_a5T (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hf : GinT f (TmS d (ginNB d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (gslAplTy g d (giNatTy d) (ginBo (giNE d)) u s) (ginBo g) (Ty g) :=
  gslInstE gslS_a5T_c [g, d, s, f, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem gslS_fstX (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (gslXf g d a b p s) (tmSub g d a (Examples.TT.fstTm d a b p) s) (TmS g (gslAS g d a s)) :=
  gslInstE gslS_fstX_c [g, d, a, b, p, s]
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons hp (.argsCons hs
      (.argsNil .teleNil)))))))

theorem gslS_sndX (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (gslXs g d a b p s) (tmSub g d (gslSndTyD d a b p) (Examples.TT.sndTm d a b p) s)
      (TmS g (tySub g d (gslSndTyD d a b p) s)) :=
  gslInstE gslS_sndX_c [g, d, a, b, p, s]
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons hp (.argsCons hs
      (.argsNil .teleNil)))))))

theorem gslS_sndT (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d)) (hb : GinT b (Ty (ext d a)))
    (hp : GinT p (TmS d (Examples.TT.sgTy d a b))) (hs : GinT s (Sub g d)) :
    GinE (gslSndTyG g d a b s (gslXf g d a b p s)) (tySub g d (gslSndTyD d a b p) s) (Ty g) :=
  gslInstE gslS_sndT_c [g, d, a, b, p, s]
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hb (.argsCons hp (.argsCons hs
      (.argsNil .teleNil)))))))

end

end Gat
end TreeCalculus
