/-
# Deciding equality in the type theory: derived rules, checked once

The translation of `GatNbE` sends the simply typed fragment into `TT.pres`.
Everything the later modules need to know about it is a judgement of
`TT.pres` *in an open GAT context*, a scheme whose variables stand for a
context `g`, closed types `a`, `b`, terms and substitutions: the typing of
each term former of the translation, and equations such as
`(λ t)[s] · u = t[⟨s, u⟩]`. Each scheme is derived once, by the elaborator of
`GatNbE`, and the derivation is checked by `check`, evaluated in the kernel
(`decide +kernel`). Its instances at closed terms of the right sorts are then
computed: the scheme's tree substituted along the instance (`gmSubD` of
`GatMorph`), which `check` accepts by the proved substitution lemma
`gmSubD_ok` as soon as the substituted terms come with accepted typings.
Everything here and in `GatNbECanon` manipulates *certified derivations*
`GnD J`, a tree with the fact that `check` accepts it for `J`; some scaffolding
is composed by hand (in `GatNbESchemeApp` and `GatNbESchemeProj`), but every
derivation, by hand or from the elaborator, is checked.

**The schemes** (variables: `g : Con`, `a b : Ty ◇`, `s : Sub ◇ g`, terms; the
type of the fragment at `g` is `a[ε]`).

* typing: the closed types `Bool`, `Π a b`, `Σ a b` (`gnI_tyArr`, `gnI_tyPrd`),
  context extension, `q` and its weakening `x[p]`, `λ`, `·`, pairs, `fst`,
  `snd`, `true`, `false`, `if`, a term closed by `s` (`gnI_close`) and a
  closing substitution `⟨s, u⟩` (`gnI_envCons`);
* substitution through the formers, at a closing `s`: `q[⟨s, u⟩] = u`,
  `x[p][⟨s, u⟩] = x[s]`, `true[s] = true`, `(if b x y)[s] = if b[s] x[s] y[s]`,
  `t[id] = t`, and the two β-laws of `if` over `◇`; the remaining ones, slower
  to check, are in `GatNbESchemeApp` (β at a closing substitution,
  `(λ t)[s] · u = t[⟨s, u⟩]`, and `(t · u)[s] = t[s] · u[s]`),
  `GatNbESchemePair` (`fst ((x, y)[s]) = x[s]`, `snd ((x, y)[s]) = y[s]`) and
  `GatNbESchemeProj` (`(fst t)[s] = fst (t[s])`, `(snd t)[s] = snd (t[s])`),
  three modules that build in parallel;
* sort conversions: `Tm ◇ Bool[ε] = Tm ◇ Bool` (`gnSBoolD`), and the sorts at
  which `·`, `snd`, `if` and their arguments are declared, against the sorts
  of the translation (`gnI_sArr`, …, `gnI_sIfRes`);
* congruence: `t' = t` gives `t' · u = t · u`, `fst t' = fst t`,
  `snd t' = snd t`, and `b' = b` gives `if b' x y = if b x y` (`gnDC_app`,
  `gnDC_fst`, `gnDC_snd`, `gnDC_ite`). These are computed along
  conversion-free typing schemes (`gnJ_rawApl`, …) by `gmCongTm`, accepted by
  `gmCong_ok`, and moved to the right sorts by the conversions above.

* `gnAuto`; `gnJ_…`, `gnK_…` (checked by `decide +kernel`), `gnF_…` (conversion-free)
* **`GnD`**, `GnCon`, `GnTy0`, `GnHas`, `GnEq`, `gnD_refl`, `gnD_symm`, `gnD_trans`, `gnD_conv`,
  `gnD_convEq`, `gnD_cons`, `gnD_eqCons`, …   certified derivations and their rules
* **`gnInst`**                    an instance of a scheme, computed and certified
* **`gnI_…`**, `gnCongD`, **`gnDC_…`**   the instances and congruences used by `GatNbECanon`

Not proved here. Nothing about the elaborator: the schemes are checked
derivations, and the instances follow from them by proved lemmas about
substitution and congruence of trees.
-/
import TreeCalculus.GatNbE

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF Examples.TT

/-- The elaborator's derivation of a typing judgement (by search) or of an
equation (by normal forms). -/
def gnAuto : Judgement → Deriv
  | .tm G t A => gnTmD G t A
  | .tmEq G s t A => gnNfEqD G s t A
  | .sortEq G A B => (gnEqSort gnCfg G (gnCtxD G) ttFuel A B).getD default
  | _ => default

/-- The closed type `Bool` over `◇`. -/
abbrev gnB0 : Tm := boolTy emp

/-! ## Typing schemes -/

def gnJ_tyBool : Judgement := .tm [] gnB0 (Ty emp)
theorem gnK_tyBool : check TT.pres gnJ_tyBool (gnAuto gnJ_tyBool) = true := by decide +kernel

def gnJ_tyArr : Judgement := .tm [Ty emp, Ty emp] (gnArr0 (v 0) (v 1)) (Ty emp)
theorem gnK_tyArr : check TT.pres gnJ_tyArr (gnAuto gnJ_tyArr) = true := by decide +kernel

def gnJ_tyPrd : Judgement := .tm [Ty emp, Ty emp] (gnPrd0 (v 0) (v 1)) (Ty emp)
theorem gnK_tyPrd : check TT.pres gnJ_tyPrd (gnAuto gnJ_tyPrd) = true := by decide +kernel

def gnJ_conEmp : Judgement := .tm [] emp Con
theorem gnK_conEmp : check TT.pres gnJ_conEmp (gnAuto gnJ_conEmp) = true := by decide +kernel

def gnJ_conExt : Judgement := .tm [Con, Ty emp] (gnE (v 0) (v 1)) Con
theorem gnK_conExt : check TT.pres gnJ_conExt (gnAuto gnJ_conExt) = true := by decide +kernel

def gnJ_varZ : Judgement := .tm [Con, Ty emp] (qS (v 0) (gnA (v 0) (v 1)))
    (TmS (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 1)))
theorem gnK_varZ : check TT.pres gnJ_varZ (gnAuto gnJ_varZ) = true := by decide +kernel

def gnJ_varS : Judgement := .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 2))]
    (tmSub (gnE (v 0) (v 1)) (v 0) (gnA (v 0) (v 2)) (v 3) (pS (v 0) (gnA (v 0) (v 1))))
    (TmS (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)))
theorem gnK_varS : check TT.pres gnJ_varS (gnAuto gnJ_varS) = true := by decide +kernel

def gnJ_lam : Judgement := .tm [Con, Ty emp, Ty emp, TmS (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))]
    (lamTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
    (TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))))
theorem gnK_lam : check TT.pres gnJ_lam (gnAuto gnJ_lam) = true := by decide +kernel

def gnJ_app : Judgement := .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnArr0 (v 1) (v 2))),
      TmS (v 0) (gnA (v 0) (v 1))]
    (aplTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4))
    (TmS (v 0) (gnA (v 0) (v 2)))
theorem gnK_app : check TT.pres gnJ_app (gnAuto gnJ_app) = true := by decide +kernel

def gnJ_pair : Judgement := .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 1)),
      TmS (v 0) (gnA (v 0) (v 2))]
    (prTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3) (v 4))
    (TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2))))
theorem gnK_pair : check TT.pres gnJ_pair (gnAuto gnJ_pair) = true := by decide +kernel

def gnJ_fst : Judgement := .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2)))]
    (fstTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
    (TmS (v 0) (gnA (v 0) (v 1)))
theorem gnK_fst : check TT.pres gnJ_fst (gnAuto gnJ_fst) = true := by decide +kernel

def gnJ_snd : Judgement := .tm [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (gnPrd0 (v 1) (v 2)))]
    (sndTm (v 0) (gnA (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2)) (v 3))
    (TmS (v 0) (gnA (v 0) (v 2)))
theorem gnK_snd : check TT.pres gnJ_snd (gnAuto gnJ_snd) = true := by decide +kernel

def gnJ_true : Judgement := .tm [Con] (trueTm (v 0)) (TmS (v 0) (gnA (v 0) gnB0))
theorem gnK_true : check TT.pres gnJ_true (gnAuto gnJ_true) = true := by decide +kernel

def gnJ_false : Judgement := .tm [Con] (falseTm (v 0)) (TmS (v 0) (gnA (v 0) gnB0))
theorem gnK_false : check TT.pres gnJ_false (gnAuto gnJ_false) = true := by decide +kernel

def gnJ_ite : Judgement := .tm [Con, Ty emp, TmS (v 0) (gnA (v 0) gnB0), TmS (v 0) (gnA (v 0) (v 1)),
      TmS (v 0) (gnA (v 0) (v 1))]
    (ifTm (v 0) (gnA (boolE (v 0)) (v 1)) (v 3) (v 4) (v 2)) (TmS (v 0) (gnA (v 0) (v 1)))
theorem gnK_ite : check TT.pres gnJ_ite (gnAuto gnJ_ite) = true := by decide +kernel

def gnJ_close : Judgement := .tm [Con, Ty emp, TmS (v 0) (gnA (v 0) (v 1)), Sub emp (v 0)]
    (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 2) (v 3)) (TmS emp (gnA emp (v 1)))
theorem gnK_close : check TT.pres gnJ_close (gnAuto gnJ_close) = true := by decide +kernel

def gnJ_envCons : Judgement := .tm [Con, Ty emp, Sub emp (v 0), TmS emp (gnA emp (v 1))]
    (pair emp (v 0) (gnA (v 0) (v 1)) (v 2) (v 3)) (Sub emp (gnE (v 0) (v 1)))
theorem gnK_envCons : check TT.pres gnJ_envCons (gnAuto gnJ_envCons) = true := by decide +kernel

def gnJ_envNil : Judgement := .tm [] (idS emp) (Sub emp emp)
theorem gnK_envNil : check TT.pres gnJ_envNil (gnAuto gnJ_envNil) = true := by decide +kernel

/-! ## Equation schemes -/

def gnJ_eVarZ : Judgement := .tmEq [Con, Ty emp, Sub emp (v 0), TmS emp (gnA emp (v 1))]
    (tmSub emp (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 1)) (qS (v 0) (gnA (v 0) (v 1)))
      (pair emp (v 0) (gnA (v 0) (v 1)) (v 2) (v 3)))
    (v 3) (TmS emp (gnA emp (v 1)))
theorem gnK_eVarZ : check TT.pres gnJ_eVarZ (gnAuto gnJ_eVarZ) = true := by decide +kernel

def gnJ_eVarS : Judgement := .tmEq
    [Con, Ty emp, Ty emp, TmS (v 0) (gnA (v 0) (v 2)), Sub emp (v 0), TmS emp (gnA emp (v 1))]
    (tmSub emp (gnE (v 0) (v 1)) (gnA (gnE (v 0) (v 1)) (v 2))
      (tmSub (gnE (v 0) (v 1)) (v 0) (gnA (v 0) (v 2)) (v 3) (pS (v 0) (gnA (v 0) (v 1))))
      (pair emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5)))
    (tmSub emp (v 0) (gnA (v 0) (v 2)) (v 3) (v 4)) (TmS emp (gnA emp (v 2)))
theorem gnK_eVarS : check TT.pres gnJ_eVarS (gnAuto gnJ_eVarS) = true := by decide +kernel

def gnJ_eTrue : Judgement := .tmEq [Con, Sub emp (v 0)]
    (tmSub emp (v 0) (gnA (v 0) gnB0) (trueTm (v 0)) (v 1)) (trueTm emp) (TmS emp (gnA emp gnB0))
theorem gnK_eTrue : check TT.pres gnJ_eTrue (gnAuto gnJ_eTrue) = true := by decide +kernel

def gnJ_eFalse : Judgement := .tmEq [Con, Sub emp (v 0)]
    (tmSub emp (v 0) (gnA (v 0) gnB0) (falseTm (v 0)) (v 1)) (falseTm emp) (TmS emp (gnA emp gnB0))
theorem gnK_eFalse : check TT.pres gnJ_eFalse (gnAuto gnJ_eFalse) = true := by decide +kernel

def gnJ_eIte : Judgement := .tmEq
    [Con, Ty emp, TmS (v 0) (gnA (v 0) gnB0), TmS (v 0) (gnA (v 0) (v 1)), TmS (v 0) (gnA (v 0) (v 1)),
      Sub emp (v 0)]
    (tmSub emp (v 0) (gnA (v 0) (v 1)) (ifTm (v 0) (gnA (boolE (v 0)) (v 1)) (v 3) (v 4) (v 2)) (v 5))
    (ifTm emp (gnA (boolE emp) (v 1)) (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 3) (v 5))
      (tmSub emp (v 0) (gnA (v 0) (v 1)) (v 4) (v 5)) (tmSub emp (v 0) (gnA (v 0) gnB0) (v 2) (v 5)))
    (TmS emp (gnA emp (v 1)))
theorem gnK_eIte : check TT.pres gnJ_eIte (gnAuto gnJ_eIte) = true := by decide +kernel

def gnJ_eIfT : Judgement := .tmEq [Ty emp, TmS emp (gnA emp (v 0)), TmS emp (gnA emp (v 0))]
    (ifTm emp (gnA (boolE emp) (v 0)) (v 1) (v 2) (trueTm emp)) (v 1) (TmS emp (gnA emp (v 0)))
theorem gnK_eIfT : check TT.pres gnJ_eIfT (gnAuto gnJ_eIfT) = true := by decide +kernel

def gnJ_eIfF : Judgement := .tmEq [Ty emp, TmS emp (gnA emp (v 0)), TmS emp (gnA emp (v 0))]
    (ifTm emp (gnA (boolE emp) (v 0)) (v 1) (v 2) (falseTm emp)) (v 2) (TmS emp (gnA emp (v 0)))
theorem gnK_eIfF : check TT.pres gnJ_eIfF (gnAuto gnJ_eIfF) = true := by decide +kernel

def gnJ_eId : Judgement := .tmEq [Ty emp, TmS emp (gnA emp (v 0))]
    (tmSub emp emp (gnA emp (v 0)) (v 1) (idS emp)) (v 1) (TmS emp (gnA emp (v 0)))
theorem gnK_eId : check TT.pres gnJ_eId (gnAuto gnJ_eId) = true := by decide +kernel

def gnJ_sBool : Judgement := .sortEq [] (TmS emp (gnA emp gnB0)) (TmS emp gnB0)
theorem gnK_sBool : check TT.pres gnJ_sBool (gnAuto gnJ_sBool) = true := by decide +kernel
/-! ## Derivations as data -/

/-- **A certified derivation**: a derivation tree of `J` in `TT.pres` together
with the fact that `check` accepts it. Everything below computes such trees. -/
abbrev GnD (J : Judgement) : Type := {d : Deriv // check TT.pres J d = true}

/-- `g` is a context. -/
abbrev GnCon (g : Tm) : Type := GnD (.tm [] g Con)
/-- `a` is a closed type. -/
abbrev GnTy0 (a : Tm) : Type := GnD (.tm [] a (Ty emp))
/-- `t` has sort `S` in the empty GAT context. -/
abbrev GnHas (t : Tm) (S : Srt) : Type := GnD (.tm [] t S)
/-- `t = u : S` in the empty GAT context. -/
abbrev GnEq (t u : Tm) (S : Srt) : Type := GnD (.tmEq [] t u S)

def gnD_refl {t : Tm} {S : Srt} (h : GnHas t S) : GnEq t t S := ⟨.refl h.1, by simp [check, h.2]⟩

def gnD_symm {t u : Tm} {S : Srt} (h : GnEq t u S) : GnEq u t S := ⟨.symm h.1, by simp [check, h.2]⟩

def gnD_trans {t u w : Tm} {S : Srt} (h1 : GnEq t u S) (h2 : GnEq u w S) : GnEq t w S :=
  ⟨.trans u h1.1 h2.1, by simp [check, h1.2, h2.2]⟩

def gnD_conv {t : Tm} {S S' : Srt} (h : GnHas t S) (e : GnD (.sortEq [] S S')) : GnHas t S' :=
  ⟨.conv S h.1 e.1, by simp [check, h.2, e.2]⟩

def gnD_convEq {t u : Tm} {S S' : Srt} (h : GnEq t u S) (e : GnD (.sortEq [] S S')) : GnEq t u S' :=
  ⟨.convEq S h.1 e.1, by simp [check, h.2, e.2]⟩

def gnD_nil {σ : List Tm} : GnD (.args [] σ [] []) := ⟨.argsNil .teleNil, by simp [check]⟩

def gnD_cons {σ : List Tm} {t : Tm} {ts : List Tm} {A : Srt} {Δ : Ctx} (h : GnHas t (A.subst σ))
    (hs : GnD (.args [] σ ts Δ)) : GnD (.args [] σ (t :: ts) (A :: Δ)) :=
  ⟨.argsCons h.1 hs.1, by simp [check, h.2, hs.2]⟩

def gnD_eqNil {σ : List Tm} : GnD (.argsEq [] σ [] [] []) := ⟨.argsEqNil .teleNil, by simp [check]⟩

def gnD_eqCons {σ : List Tm} {s t : Tm} {ss ts : List Tm} {A : Srt} {Δ : Ctx}
    (h : GnEq s t (A.subst σ)) (hs : GnD (.argsEq [] σ ss ts Δ)) :
    GnD (.argsEq [] σ (s :: ss) (t :: ts) (A :: Δ)) :=
  ⟨.argsEqCons h.1 hs.1, by simp [check, h.2, hs.2]⟩

/-- **An instance of a scheme** at the closed terms `σ`, given certified typings
of them: the scheme's tree substituted along `σ` (`gmSubD`), accepted by
`gmSubD_ok`. -/
def gnInst {J : Judgement} (σ : List Tm) (d : Deriv) (hd : check TT.pres J d = true) (hok : gmSubOK J)
    (hσ : GnD (.args [] σ σ (gmJCtx J))) : GnD (gmJSub [] σ J) :=
  ⟨gmSubD TT.pres σ hσ.1 J d, gmSubD_ok TT.pres_scoped d hd hok hσ.2⟩

/-- A closed scheme is its own instance. -/
def gnClosed {J : Judgement} (d : Deriv) (hd : check TT.pres J d = true) : GnD J := ⟨d, hd⟩

def gnTyBoolD : GnTy0 gnB0 := gnClosed _ gnK_tyBool
def gnConEmpD : GnCon emp := gnClosed _ gnK_conEmp
def gnEnvNilD : GnHas (idS emp) (Sub emp emp) := gnClosed _ gnK_envNil

/-- **`Tm ◇ Bool[ε] = Tm ◇ Bool`**: the sort of a translated closed boolean is
the sort of `true` and `false` over `◇`. -/
def gnSBoolD : GnD (.sortEq [] (TmS emp (gnA emp gnB0)) (TmS emp gnB0)) := gnClosed _ gnK_sBool

/-! ## Instances -/

def gnI_tyArr {a b : Tm} (ha : GnTy0 a) (hb : GnTy0 b) : GnTy0 (gnArr0 a b) :=
  gnInst [a, b] _ gnK_tyArr trivial (gnD_cons ha (gnD_cons hb gnD_nil))

def gnI_tyPrd {a b : Tm} (ha : GnTy0 a) (hb : GnTy0 b) : GnTy0 (gnPrd0 a b) :=
  gnInst [a, b] _ gnK_tyPrd trivial (gnD_cons ha (gnD_cons hb gnD_nil))

def gnI_conExt {g a : Tm} (hg : GnCon g) (ha : GnTy0 a) : GnCon (gnE g a) :=
  gnInst [g, a] _ gnK_conExt trivial (gnD_cons hg (gnD_cons ha gnD_nil))

def gnI_varZ {g a : Tm} (hg : GnCon g) (ha : GnTy0 a) :
    GnHas (qS g (gnA g a)) (TmS (gnE g a) (gnA (gnE g a) a)) :=
  gnInst [g, a] _ gnK_varZ trivial (gnD_cons hg (gnD_cons ha gnD_nil))

def gnI_varS {g a b x : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g b))) :
    GnHas (tmSub (gnE g a) g (gnA g b) x (pS g (gnA g a))) (TmS (gnE g a) (gnA (gnE g a) b)) :=
  gnInst [g, a, b, x] _ gnK_varS trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx gnD_nil))))

def gnI_lam {g a b t : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS (gnE g a) (gnA (gnE g a) b))) :
    GnHas (lamTm g (gnA g a) (gnA (gnE g a) b) t) (TmS g (gnA g (gnArr0 a b))) :=
  gnInst [g, a, b, t] _ gnK_lam trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil))))

def gnI_app {g a b t u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnArr0 a b)))) (hu : GnHas u (TmS g (gnA g a))) :
    GnHas (aplTm g (gnA g a) (gnA (gnE g a) b) t u) (TmS g (gnA g b)) :=
  gnInst [g, a, b, t, u] _ gnK_app trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht (gnD_cons hu gnD_nil)))))

def gnI_pair {g a b x y : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g b))) :
    GnHas (prTm g (gnA g a) (gnA (gnE g a) b) x y) (TmS g (gnA g (gnPrd0 a b))) :=
  gnInst [g, a, b, x, y] _ gnK_pair trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy gnD_nil)))))

def gnI_fst {g a b t : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) :
    GnHas (fstTm g (gnA g a) (gnA (gnE g a) b) t) (TmS g (gnA g a)) :=
  gnInst [g, a, b, t] _ gnK_fst trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil))))

def gnI_snd {g a b t : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS g (gnA g (gnPrd0 a b)))) :
    GnHas (sndTm g (gnA g a) (gnA (gnE g a) b) t) (TmS g (gnA g b)) :=
  gnInst [g, a, b, t] _ gnK_snd trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil))))

def gnI_true {g : Tm} (hg : GnCon g) : GnHas (trueTm g) (TmS g (gnA g gnB0)) :=
  gnInst [g] _ gnK_true trivial (gnD_cons hg gnD_nil)

def gnI_false {g : Tm} (hg : GnCon g) : GnHas (falseTm g) (TmS g (gnA g gnB0)) :=
  gnInst [g] _ gnK_false trivial (gnD_cons hg gnD_nil)

def gnI_ite {g a b x y : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnHas b (TmS g (gnA g gnB0)))
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g a))) :
    GnHas (ifTm g (gnA (boolE g) a) x y b) (TmS g (gnA g a)) :=
  gnInst [g, a, b, x, y] _ gnK_ite trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy gnD_nil)))))

def gnI_close {g a t s : Tm} (hg : GnCon g) (ha : GnTy0 a) (ht : GnHas t (TmS g (gnA g a)))
    (hs : GnHas s (Sub emp g)) : GnHas (tmSub emp g (gnA g a) t s) (TmS emp (gnA emp a)) :=
  gnInst [g, a, t, s] _ gnK_close trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons ht (gnD_cons hs gnD_nil))))

def gnI_envCons {g a s u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hs : GnHas s (Sub emp g))
    (hu : GnHas u (TmS emp (gnA emp a))) : GnHas (pair emp g (gnA g a) s u) (Sub emp (gnE g a)) :=
  gnInst [g, a, s, u] _ gnK_envCons trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hs (gnD_cons hu gnD_nil))))

def gnI_eVarZ {g a s u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hs : GnHas s (Sub emp g))
    (hu : GnHas u (TmS emp (gnA emp a))) :
    GnEq (tmSub emp (gnE g a) (gnA (gnE g a) a) (qS g (gnA g a)) (pair emp g (gnA g a) s u)) u
      (TmS emp (gnA emp a)) :=
  gnInst [g, a, s, u] _ gnK_eVarZ trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hs (gnD_cons hu gnD_nil))))

def gnI_eVarS {g a b x s u : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnTy0 b)
    (hx : GnHas x (TmS g (gnA g b))) (hs : GnHas s (Sub emp g)) (hu : GnHas u (TmS emp (gnA emp a))) :
    GnEq (tmSub emp (gnE g a) (gnA (gnE g a) b) (tmSub (gnE g a) g (gnA g b) x (pS g (gnA g a)))
        (pair emp g (gnA g a) s u))
      (tmSub emp g (gnA g b) x s) (TmS emp (gnA emp b)) :=
  gnInst [g, a, b, x, s, u] _ gnK_eVarS trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hs (gnD_cons hu
      gnD_nil))))))

def gnI_eTrue {g s : Tm} (hg : GnCon g) (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g gnB0) (trueTm g) s) (trueTm emp) (TmS emp (gnA emp gnB0)) :=
  gnInst [g, s] _ gnK_eTrue trivial (gnD_cons hg (gnD_cons hs gnD_nil))

def gnI_eFalse {g s : Tm} (hg : GnCon g) (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g gnB0) (falseTm g) s) (falseTm emp) (TmS emp (gnA emp gnB0)) :=
  gnInst [g, s] _ gnK_eFalse trivial (gnD_cons hg (gnD_cons hs gnD_nil))

def gnI_eIte {g a b x y s : Tm} (hg : GnCon g) (ha : GnTy0 a) (hb : GnHas b (TmS g (gnA g gnB0)))
    (hx : GnHas x (TmS g (gnA g a))) (hy : GnHas y (TmS g (gnA g a))) (hs : GnHas s (Sub emp g)) :
    GnEq (tmSub emp g (gnA g a) (ifTm g (gnA (boolE g) a) x y b) s)
      (ifTm emp (gnA (boolE emp) a) (tmSub emp g (gnA g a) x s) (tmSub emp g (gnA g a) y s)
        (tmSub emp g (gnA g gnB0) b s)) (TmS emp (gnA emp a)) :=
  gnInst [g, a, b, x, y, s] _ gnK_eIte trivial
    (gnD_cons hg (gnD_cons ha (gnD_cons hb (gnD_cons hx (gnD_cons hy (gnD_cons hs
      gnD_nil))))))

def gnI_eIfT {a x y : Tm} (ha : GnTy0 a) (hx : GnHas x (TmS emp (gnA emp a)))
    (hy : GnHas y (TmS emp (gnA emp a))) :
    GnEq (ifTm emp (gnA (boolE emp) a) x y (trueTm emp)) x (TmS emp (gnA emp a)) :=
  gnInst [a, x, y] _ gnK_eIfT trivial (gnD_cons ha (gnD_cons hx (gnD_cons hy gnD_nil)))

def gnI_eIfF {a x y : Tm} (ha : GnTy0 a) (hx : GnHas x (TmS emp (gnA emp a)))
    (hy : GnHas y (TmS emp (gnA emp a))) :
    GnEq (ifTm emp (gnA (boolE emp) a) x y (falseTm emp)) y (TmS emp (gnA emp a)) :=
  gnInst [a, x, y] _ gnK_eIfF trivial (gnD_cons ha (gnD_cons hx (gnD_cons hy gnD_nil)))

def gnI_eId {a t : Tm} (ha : GnTy0 a) (ht : GnHas t (TmS emp (gnA emp a))) :
    GnEq (tmSub emp emp (gnA emp a) t (idS emp)) t (TmS emp (gnA emp a)) :=
  gnInst [a, t] _ gnK_eId trivial (gnD_cons ha (gnD_cons ht gnD_nil))

/-! ## Sort conversions, and congruences along conversion-free schemes -/

def gnD_sortSymm {S S' : Srt} (e : GnD (.sortEq [] S S')) : GnD (.sortEq [] S' S) :=
  ⟨.sortSymm e.1, by simp [check, e.2]⟩

def gnJ_sArr : Judgement := .sortEq [Ty emp, Ty emp] (TmS emp (gnA emp (gnArr0 (v 0) (v 1))))
    (TmS emp (piTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1))))
theorem gnK_sArr : check TT.pres gnJ_sArr (gnAuto gnJ_sArr) = true := by decide +kernel

def gnJ_sPrd : Judgement := .sortEq [Ty emp, Ty emp] (TmS emp (gnA emp (gnPrd0 (v 0) (v 1))))
    (TmS emp (sgTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1))))
theorem gnK_sPrd : check TT.pres gnJ_sPrd (gnAuto gnJ_sPrd) = true := by decide +kernel

def gnJ_sAplRes : Judgement := .sortEq [Ty emp, Ty emp, TmS emp (gnA emp (v 0))]
    (TmS emp (tySub emp (gnE emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (sgS emp (gnA emp (v 0)) (v 2))))
    (TmS emp (gnA emp (v 1)))
theorem gnK_sAplRes : check TT.pres gnJ_sAplRes (gnAuto gnJ_sAplRes) = true := by decide +kernel

def gnJ_sSndRes : Judgement :=
  .sortEq [Ty emp, Ty emp, TmS emp (sgTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)))]
    (TmS emp (tySub emp (gnE emp (v 0)) (gnA (gnE emp (v 0)) (v 1))
      (sgS emp (gnA emp (v 0)) (fstTm emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (v 2)))))
    (TmS emp (gnA emp (v 1)))
theorem gnK_sSndRes : check TT.pres gnJ_sSndRes (gnAuto gnJ_sSndRes) = true := by decide +kernel

def gnJ_sIfT : Judgement := .sortEq [Ty emp]
    (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (trueTm emp)))) (TmS emp (gnA emp (v 0)))
theorem gnK_sIfT : check TT.pres gnJ_sIfT (gnAuto gnJ_sIfT) = true := by decide +kernel

def gnJ_sIfF : Judgement := .sortEq [Ty emp]
    (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (falseTm emp)))) (TmS emp (gnA emp (v 0)))
theorem gnK_sIfF : check TT.pres gnJ_sIfF (gnAuto gnJ_sIfF) = true := by decide +kernel

def gnJ_sIfRes : Judgement := .sortEq [Ty emp, TmS emp (boolTy emp)]
    (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (v 1)))) (TmS emp (gnA emp (v 0)))
theorem gnK_sIfRes : check TT.pres gnJ_sIfRes (gnAuto gnJ_sIfRes) = true := by decide +kernel

def gnI_sArr {a b : Tm} (ha : GnTy0 a) (hb : GnTy0 b) :
    GnD (.sortEq [] (TmS emp (gnA emp (gnArr0 a b))) (TmS emp (piTy emp (gnA emp a) (gnA (gnE emp a) b)))) :=
  gnInst [a, b] _ gnK_sArr trivial (gnD_cons ha (gnD_cons hb gnD_nil))

def gnI_sPrd {a b : Tm} (ha : GnTy0 a) (hb : GnTy0 b) :
    GnD (.sortEq [] (TmS emp (gnA emp (gnPrd0 a b))) (TmS emp (sgTy emp (gnA emp a) (gnA (gnE emp a) b)))) :=
  gnInst [a, b] _ gnK_sPrd trivial (gnD_cons ha (gnD_cons hb gnD_nil))

def gnI_sAplRes {a b u : Tm} (ha : GnTy0 a) (hb : GnTy0 b) (hu : GnHas u (TmS emp (gnA emp a))) :
    GnD (.sortEq [] (TmS emp (tySub emp (gnE emp a) (gnA (gnE emp a) b) (sgS emp (gnA emp a) u)))
      (TmS emp (gnA emp b))) :=
  gnInst [a, b, u] _ gnK_sAplRes trivial (gnD_cons ha (gnD_cons hb (gnD_cons hu gnD_nil)))

def gnI_sSndRes {a b t : Tm} (ha : GnTy0 a) (hb : GnTy0 b)
    (ht : GnHas t (TmS emp (sgTy emp (gnA emp a) (gnA (gnE emp a) b)))) :
    GnD (.sortEq [] (TmS emp (tySub emp (gnE emp a) (gnA (gnE emp a) b)
      (sgS emp (gnA emp a) (fstTm emp (gnA emp a) (gnA (gnE emp a) b) t)))) (TmS emp (gnA emp b))) :=
  gnInst [a, b, t] _ gnK_sSndRes trivial (gnD_cons ha (gnD_cons hb (gnD_cons ht gnD_nil)))

def gnI_sIfT {a : Tm} (ha : GnTy0 a) :
    GnD (.sortEq [] (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) a) (sgB emp (trueTm emp))))
      (TmS emp (gnA emp a))) :=
  gnInst [a] _ gnK_sIfT trivial (gnD_cons ha gnD_nil)

def gnI_sIfF {a : Tm} (ha : GnTy0 a) :
    GnD (.sortEq [] (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) a) (sgB emp (falseTm emp))))
      (TmS emp (gnA emp a))) :=
  gnInst [a] _ gnK_sIfF trivial (gnD_cons ha gnD_nil)

def gnI_sIfRes {a b : Tm} (ha : GnTy0 a) (hb : GnHas b (TmS emp (boolTy emp))) :
    GnD (.sortEq [] (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) a) (sgB emp b))) (TmS emp (gnA emp a))) :=
  gnInst [a, b] _ gnK_sIfRes trivial (gnD_cons ha (gnD_cons hb gnD_nil))

/-- `t · u` over `◇` with each argument at the sort the symbol asks for: a
typing without conversions, along which congruence is computable. -/
def gnJ_rawApl : Judgement :=
  .tm [Ty emp, Ty emp, TmS emp (piTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1))), TmS emp (gnA emp (v 0))]
    (aplTm emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (v 2) (v 3))
    (TmS emp (tySub emp (gnE emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (sgS emp (gnA emp (v 0)) (v 3))))
theorem gnK_rawApl : check TT.pres gnJ_rawApl (gnAuto gnJ_rawApl) = true := by decide +kernel
theorem gnF_rawApl : gmConvFree (gnAuto gnJ_rawApl) = true := by decide +kernel

/-- `fst t` over `◇`, without conversions. -/
def gnJ_rawFst : Judgement :=
  .tm [Ty emp, Ty emp, TmS emp (sgTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)))]
    (fstTm emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (v 2)) (TmS emp (gnA emp (v 0)))
theorem gnK_rawFst : check TT.pres gnJ_rawFst (gnAuto gnJ_rawFst) = true := by decide +kernel
theorem gnF_rawFst : gmConvFree (gnAuto gnJ_rawFst) = true := by decide +kernel

/-- `snd t` over `◇`, without conversions. -/
def gnJ_rawSnd : Judgement :=
  .tm [Ty emp, Ty emp, TmS emp (sgTy emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)))]
    (sndTm emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (v 2))
    (TmS emp (tySub emp (gnE emp (v 0)) (gnA (gnE emp (v 0)) (v 1))
      (sgS emp (gnA emp (v 0)) (fstTm emp (gnA emp (v 0)) (gnA (gnE emp (v 0)) (v 1)) (v 2)))))
theorem gnK_rawSnd : check TT.pres gnJ_rawSnd (gnAuto gnJ_rawSnd) = true := by decide +kernel
theorem gnF_rawSnd : gmConvFree (gnAuto gnJ_rawSnd) = true := by decide +kernel

/-- `if b x y` over `◇` with the constant motive, without conversions. -/
def gnJ_rawIf : Judgement :=
  .tm [Ty emp, TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (trueTm emp))),
      TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (falseTm emp))), TmS emp (boolTy emp)]
    (ifTm emp (gnA (boolE emp) (v 0)) (v 1) (v 2) (v 3))
    (TmS emp (tySub emp (boolE emp) (gnA (boolE emp) (v 0)) (sgB emp (v 3))))
theorem gnK_rawIf : check TT.pres gnJ_rawIf (gnAuto gnJ_rawIf) = true := by decide +kernel
theorem gnF_rawIf : gmConvFree (gnAuto gnJ_rawIf) = true := by decide +kernel

/-- **Congruence**, computed: along a conversion-free derivation of
`Δ ⊢ u : A`, entrywise equal substitutions give `u[σ] = u[τ] : A[σ]`
(`gmCongTm`, accepted by `gmCong_ok`). -/
def gnCongD {Δ : Ctx} {u : Tm} {A : Srt} (d : Deriv) (hd : check TT.pres (.tm Δ u A) d = true)
    (hf : gmConvFree d = true) {σ τ : List Tm} (e : GnD (.argsEq [] σ σ τ Δ)) :
    GnEq (u.subst σ) (u.subst τ) (A.subst σ) :=
  ⟨gmCongTm e.1 u d, (gmCong_ok TT.pres_scoped e.2 d).1 u A hd hf⟩

def gnDC_app {a b t t' u : Tm} (ha : GnTy0 a) (hb : GnTy0 b) (h : GnEq t' t (TmS emp (gnA emp (gnArr0 a b))))
    (hu : GnHas u (TmS emp (gnA emp a))) :
    GnEq (aplTm emp (gnA emp a) (gnA (gnE emp a) b) t' u) (aplTm emp (gnA emp a) (gnA (gnE emp a) b) t u)
      (TmS emp (gnA emp b)) :=
  gnD_convEq
    (gnCongD (gnAuto gnJ_rawApl) gnK_rawApl gnF_rawApl (σ := [a, b, t', u]) (τ := [a, b, t, u])
      (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons (gnD_convEq h (gnI_sArr ha hb)) (gnD_eqCons (gnD_refl hu) gnD_eqNil)))))
    (gnI_sAplRes ha hb hu)

def gnDC_fst {a b t t' : Tm} (ha : GnTy0 a) (hb : GnTy0 b) (h : GnEq t' t (TmS emp (gnA emp (gnPrd0 a b)))) :
    GnEq (fstTm emp (gnA emp a) (gnA (gnE emp a) b) t') (fstTm emp (gnA emp a) (gnA (gnE emp a) b) t)
      (TmS emp (gnA emp a)) :=
  gnCongD (gnAuto gnJ_rawFst) gnK_rawFst gnF_rawFst (σ := [a, b, t']) (τ := [a, b, t])
    (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
      (gnD_eqCons (gnD_convEq h (gnI_sPrd ha hb)) gnD_eqNil)))

def gnDC_snd {a b t t' : Tm} (ha : GnTy0 a) (hb : GnTy0 b) (ht' : GnHas t' (TmS emp (gnA emp (gnPrd0 a b))))
    (h : GnEq t' t (TmS emp (gnA emp (gnPrd0 a b)))) :
    GnEq (sndTm emp (gnA emp a) (gnA (gnE emp a) b) t') (sndTm emp (gnA emp a) (gnA (gnE emp a) b) t)
      (TmS emp (gnA emp b)) :=
  gnD_convEq
    (gnCongD (gnAuto gnJ_rawSnd) gnK_rawSnd gnF_rawSnd (σ := [a, b, t']) (τ := [a, b, t])
      (gnD_eqCons (gnD_refl ha) (gnD_eqCons (gnD_refl hb)
        (gnD_eqCons (gnD_convEq h (gnI_sPrd ha hb)) gnD_eqNil))))
    (gnI_sSndRes ha hb (gnD_conv ht' (gnI_sPrd ha hb)))

def gnDC_ite {a b b' x y : Tm} (ha : GnTy0 a) (hb' : GnHas b' (TmS emp (gnA emp gnB0)))
    (h : GnEq b' b (TmS emp (gnA emp gnB0))) (hx : GnHas x (TmS emp (gnA emp a)))
    (hy : GnHas y (TmS emp (gnA emp a))) :
    GnEq (ifTm emp (gnA (boolE emp) a) x y b') (ifTm emp (gnA (boolE emp) a) x y b) (TmS emp (gnA emp a)) :=
  gnD_convEq
    (gnCongD (gnAuto gnJ_rawIf) gnK_rawIf gnF_rawIf (σ := [a, x, y, b']) (τ := [a, x, y, b])
      (gnD_eqCons (gnD_refl ha)
        (gnD_eqCons (gnD_refl (gnD_conv hx (gnD_sortSymm (gnI_sIfT ha))))
          (gnD_eqCons (gnD_refl (gnD_conv hy (gnD_sortSymm (gnI_sIfF ha))))
            (gnD_eqCons (gnD_convEq h gnSBoolD) gnD_eqNil)))))
    (gnI_sIfRes ha (gnD_conv hb' gnSBoolD))

end Gat
end TreeCalculus
