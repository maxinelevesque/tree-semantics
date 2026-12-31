/-
# The self-describing loop, stage 2: one-step equations over variables

Running the rewriting elaborator of `GatTTElab` under `decide +kernel` costs
in proportion to the derivation it produces, and that grows very fast with
the size of the terms: on `isOp 3 = true` it produces about 430 000 nodes
(86 seconds of kernel time), on the type of a transport by `J` 1.7 million.
On a judgement whose subterms are *variables* of the GAT context it is
much smaller. So every equation needed below is cut into single computation or
substitution steps, each stated over variables (`Γ Δ : Con`, `σ : Sub Γ Δ`,
`n : Tm Γ ℕ`, …), derived by the elaborator, checked by `check` in the kernel,
and instantiated where needed (`ginStepInst`, through `gm_subst_derivable`);
the steps are put together in Lean with the congruence rules of
`GatSelfCheckLib`.

The steps (each over variables):
* substitution: `(Id Bool true Y)[σ] = Id Bool true (Y[σ])`, `(Id ℕ Y Z)[σ]`,
  `(isOp Z)[σ] = isOp (Z[σ])`, `(dbl Z)[σ] = dbl (Z[σ])`, `(¬ b)[σ] = ¬ (b[σ])`,
  `q[⟨u⟩] = u`, `q[⇑] = succ (q[p])`, the type of the path variable
  `(Id A[p] x[p] q)[⟨y⟩] = Id A x y`, and the variable of a `J` motive at
  `⟨⟨y⟩, e⟩` (`ginS_idSubB`, `ginS_idSubN`, `ginS_oddSub`, `ginS_dblSub`,
  `ginS_notSub`, `ginS_qN`, `ginS_qStep`, `ginS_idM`, `ginS_idMN`, `ginS_yJ`, `ginS_yJN`);
* computation: `dbl 0 = 0`, `dbl (succ n) = succ (succ (dbl n))`, `isOp 0 = false`,
  `isOp (succ n) = ¬ isOp n`, `¬ true = false`, `¬ false = true`, and β for
  application `(λ t) · u = t[⟨u⟩]` (`ginS_dblZero`, `ginS_dblSucc`, `ginS_oddZero`,
  `ginS_oddSucc`, `ginS_notT`, `ginS_notF`, `ginS_beta`).

* `ginStepJ`, `ginStepD`, `ginStepInst`   a one-step equation over variables, its derivation
                                  by the elaborator, its instances
* `ginCongOdd`, `ginCongDbl`, `ginCongNot`   congruence of `isOp`, `dbl`, `¬`
* `ginBLit`, `ginNotLit`, **`ginOddNum`**   `◇ ⊢ isOp k = (parity of k) : Bool` is derivable
                                  for every numeral `k` (a Lean induction over `k`)
* `ginIsOpBeta`                   β for stage 1's `isOp` applied to a closed natural

Most steps are small (a few hundred to a few tens of thousands of nodes).
The substitution and successor steps of `isOp` and `dbl` are not: `natrec`
under a doubly lifted substitution gives derivations of 6 to 17 million nodes
(`ginS_oddSucc`, `ginS_oddSub`), and these dominate the two to three minutes
this module takes to build; they could be cut further by hand.

Not proved here. Anything about the elaborator; each step is checked.
-/
import TreeCalculus.GatSelfCheckTyped

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF


/-- An equation over variables and its derivation by the elaborator. -/
def ginStepJ (G : Ctx) (l r : Tm) (A : Srt) : Judgement := .tmEq G l r A
def ginStepD (G : Ctx) (l r : Tm) (A : Srt) : Deriv := ttEq giCfg G l r A

/-- **Instances of a checked step.** -/
theorem ginStepInst {G : Ctx} {l r : Tm} {A : Srt}
    (h : check giPres (ginStepJ G l r A) (ginStepD G l r A) = true) (σ : List Tm)
    (hσ : Derivable giPres (.args [] σ σ G)) : GinE (l.subst σ) (r.subst σ) (A.subst σ) :=
  ginInst (check_sound _ h) trivial σ hσ

/-- Short names for the types, used in the statements below. -/
abbrev ginBo (g : Tm) : Tm := Examples.TT.boolTy g
abbrev ginTt (g : Tm) : Tm := Examples.TT.trueTm g
abbrev ginFf (g : Tm) : Tm := Examples.TT.falseTm g

/-! ## The steps, checked over variables -/

def ginSubB : Ctx := ginSubCtx ++ [TmS (v 1) (ginBo (v 1))]
def ginSubN : Ctx := ginSubCtx ++ [TmS (v 1) (giNatTy (v 1))]
def ginSubNN : Ctx := ginSubCtx ++ [TmS (v 1) (giNatTy (v 1)), TmS (v 1) (giNatTy (v 1))]
def ginCtxN : Ctx := [Con, TmS (v 0) (giNatTy (v 0))]

theorem ginS_idSubB_c : check giPres
    (ginStepJ ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (ginTt (v 1)) (v 3)) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (ginTt (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))) (Ty (v 0)))
    (ginStepD ginSubB (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (ginTt (v 1)) (v 3)) (v 2))
      (giIdTy (v 0) (ginBo (v 0)) (ginTt (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))) (Ty (v 0))) =
    true := by decide +kernel

theorem ginS_idSubN_c : check giPres
    (ginStepJ ginSubNN (tySub (v 0) (v 1) (giIdTy (v 1) (giNatTy (v 1)) (v 3) (v 4)) (v 2))
      (giIdTy (v 0) (giNatTy (v 0)) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 4) (v 2))) (Ty (v 0)))
    (ginStepD ginSubNN (tySub (v 0) (v 1) (giIdTy (v 1) (giNatTy (v 1)) (v 3) (v 4)) (v 2))
      (giIdTy (v 0) (giNatTy (v 0)) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))
        (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 4) (v 2))) (Ty (v 0))) = true := by decide +kernel

theorem ginS_oddSub_c : check giPres
    (ginStepJ ginSubN (tmSub (v 0) (v 1) (ginBo (v 1)) (ginOddI (v 1) (v 3)) (v 2))
      (ginOddI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginSubN (tmSub (v 0) (v 1) (ginBo (v 1)) (ginOddI (v 1) (v 3)) (v 2))
      (ginOddI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem ginS_dblSub_c : check giPres
    (ginStepJ ginSubN (tmSub (v 0) (v 1) (giNatTy (v 1)) (ginDblI (v 1) (v 3)) (v 2))
      (ginDblI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginSubN (tmSub (v 0) (v 1) (giNatTy (v 1)) (ginDblI (v 1) (v 3)) (v 2))
      (ginDblI (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

theorem ginS_notSub_c : check giPres
    (ginStepJ ginSubB (tmSub (v 0) (v 1) (ginBo (v 1)) (giNotI (v 1) (v 3)) (v 2))
      (giNotI (v 0) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginSubB (tmSub (v 0) (v 1) (ginBo (v 1)) (giNotI (v 1) (v 3)) (v 2))
      (giNotI (v 0) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem ginS_qN_c : check giPres
    (ginStepJ ginCtxN
      (tmSub (v 0) (giNE (v 0)) (giNatTy (giNE (v 0))) (qS (v 0) (giNatTy (v 0))) (giSgN (v 0) (v 1)))
      (v 1) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginCtxN
      (tmSub (v 0) (giNE (v 0)) (giNatTy (giNE (v 0))) (qS (v 0) (giNatTy (v 0))) (giSgN (v 0) (v 1)))
      (v 1) (TmS (v 0) (giNatTy (v 0)))) = true := by decide +kernel

def ginCtxC : Ctx := [Con, Ty (giNE (v 0))]
def ginCE : Tm := ext (giNE (v 0)) (v 1)

theorem ginS_qStep_c : check giPres
    (ginStepJ ginCtxC
      (tmSub ginCE (giNE (v 0)) (giNatTy (giNE (v 0))) (qS (v 0) (giNatTy (v 0))) (giStepS (v 0) (v 1)))
      (giSucc ginCE (giPredV (v 0) (v 1))) (TmS ginCE (giNatTy ginCE)))
    (ginStepD ginCtxC
      (tmSub ginCE (giNE (v 0)) (giNatTy (giNE (v 0))) (qS (v 0) (giNatTy (v 0))) (giStepS (v 0) (v 1)))
      (giSucc ginCE (giPredV (v 0) (v 1))) (TmS ginCE (giNatTy ginCE))) = true := by decide +kernel

theorem ginS_dblZero_c : check giPres
    (ginStepJ [Con] (ginDblI (v 0) (giZero (v 0))) (giZero (v 0)) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD [Con] (ginDblI (v 0) (giZero (v 0))) (giZero (v 0)) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

theorem ginS_dblSucc_c : check giPres
    (ginStepJ ginCtxN (ginDblI (v 0) (giSucc (v 0) (v 1)))
      (giSucc (v 0) (giSucc (v 0) (ginDblI (v 0) (v 1)))) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginCtxN (ginDblI (v 0) (giSucc (v 0) (v 1)))
      (giSucc (v 0) (giSucc (v 0) (ginDblI (v 0) (v 1)))) (TmS (v 0) (giNatTy (v 0)))) =
    true := by decide +kernel

theorem ginS_oddZero_c : check giPres
    (ginStepJ [Con] (ginOddI (v 0) (giZero (v 0))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD [Con] (ginOddI (v 0) (giZero (v 0))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem ginS_oddSucc_c : check giPres
    (ginStepJ ginCtxN (ginOddI (v 0) (giSucc (v 0) (v 1))) (giNotI (v 0) (ginOddI (v 0) (v 1)))
      (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginCtxN (ginOddI (v 0) (giSucc (v 0) (v 1))) (giNotI (v 0) (ginOddI (v 0) (v 1)))
      (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

theorem ginS_notT_c : check giPres
    (ginStepJ [Con] (giNotI (v 0) (ginTt (v 0))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD [Con] (giNotI (v 0) (ginTt (v 0))) (ginFf (v 0)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

theorem ginS_notF_c : check giPres
    (ginStepJ [Con] (giNotI (v 0) (ginFf (v 0))) (ginTt (v 0)) (TmS (v 0) (ginBo (v 0))))
    (ginStepD [Con] (giNotI (v 0) (ginFf (v 0))) (ginTt (v 0)) (TmS (v 0) (ginBo (v 0)))) =
    true := by decide +kernel

/-- `Γ : Con, A : Ty Γ, B : Ty (Γ.A), t : Tm (Γ.A) B, u : Tm Γ A`. -/
def ginBetaCtx : Ctx :=
  [Con, Ty (v 0), Ty (ext (v 0) (v 1)), TmS (ext (v 0) (v 1)) (v 2), TmS (v 0) (v 1)]

theorem ginS_beta_c : check giPres
    (ginStepJ ginBetaCtx
      (Examples.TT.aplTm (v 0) (v 1) (v 2) (Examples.TT.lamTm (v 0) (v 1) (v 2) (v 3)) (v 4))
      (tmSub (v 0) (ext (v 0) (v 1)) (v 2) (v 3) (Examples.TT.sgS (v 0) (v 1) (v 4)))
      (TmS (v 0) (tySub (v 0) (ext (v 0) (v 1)) (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4)))))
    (ginStepD ginBetaCtx
      (Examples.TT.aplTm (v 0) (v 1) (v 2) (Examples.TT.lamTm (v 0) (v 1) (v 2) (v 3)) (v 4))
      (tmSub (v 0) (ext (v 0) (v 1)) (v 2) (v 3) (Examples.TT.sgS (v 0) (v 1) (v 4)))
      (TmS (v 0) (tySub (v 0) (ext (v 0) (v 1)) (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4))))) =
    true := by decide +kernel

def ginCtxB : Ctx := [Con, TmS (v 0) (ginBo (v 0))]

/-- The context `Γ : Con, b : Tm Γ Bool, e : Tm Γ (Id Bool true b)`. -/
def ginQ6Ctx : Ctx :=
  [Con, TmS (v 0) (Examples.TT.boolTy (v 0)),
   TmS (v 0) (giIdTy (v 0) (Examples.TT.boolTy (v 0)) (Examples.TT.trueTm (v 0)) (v 1))]

/-- The type of the path variable of `J` over Bool at `⟨y⟩`. -/
theorem ginS_idM_c : check giPres
    (ginStepJ ginCtxB
      (tySub (v 0) (ext (v 0) (ginBo (v 0))) (giIdM (v 0) (ginBo (v 0)) (ginTt (v 0)))
        (Examples.TT.sgS (v 0) (ginBo (v 0)) (v 1)))
      (giIdTy (v 0) (ginBo (v 0)) (ginTt (v 0)) (v 1)) (Ty (v 0)))
    (ginStepD ginCtxB
      (tySub (v 0) (ext (v 0) (ginBo (v 0))) (giIdM (v 0) (ginBo (v 0)) (ginTt (v 0)))
        (Examples.TT.sgS (v 0) (ginBo (v 0)) (v 1)))
      (giIdTy (v 0) (ginBo (v 0)) (ginTt (v 0)) (v 1)) (Ty (v 0))) = true := by decide +kernel

/-- The variable of the `J` motive over Bool at `⟨⟨y⟩, e⟩`. -/
theorem ginS_yJ_c : check giPres
    (ginStepJ ginQ6Ctx
      (tmSub (v 0) (ginJF (v 0)) (ginBo (ginJF (v 0))) (ginJY (v 0))
        (giJS (v 0) (ginBo (v 0)) (ginTt (v 0)) (v 1) (v 2)))
      (v 1) (TmS (v 0) (ginBo (v 0))))
    (ginStepD ginQ6Ctx
      (tmSub (v 0) (ginJF (v 0)) (ginBo (ginJF (v 0))) (ginJY (v 0))
        (giJS (v 0) (ginBo (v 0)) (ginTt (v 0)) (v 1) (v 2)))
      (v 1) (TmS (v 0) (ginBo (v 0)))) = true := by decide +kernel

/-- `Γ : Con, x y : Tm Γ ℕ`. -/
def ginCtxNN : Ctx := [Con, TmS (v 0) (giNatTy (v 0)), TmS (v 0) (giNatTy (v 0))]

theorem ginS_idMN_c : check giPres
    (ginStepJ ginCtxNN
      (tySub (v 0) (ext (v 0) (giNatTy (v 0))) (giIdM (v 0) (giNatTy (v 0)) (v 1))
        (Examples.TT.sgS (v 0) (giNatTy (v 0)) (v 2)))
      (giIdTy (v 0) (giNatTy (v 0)) (v 1) (v 2)) (Ty (v 0)))
    (ginStepD ginCtxNN
      (tySub (v 0) (ext (v 0) (giNatTy (v 0))) (giIdM (v 0) (giNatTy (v 0)) (v 1))
        (Examples.TT.sgS (v 0) (giNatTy (v 0)) (v 2)))
      (giIdTy (v 0) (giNatTy (v 0)) (v 1) (v 2)) (Ty (v 0))) = true := by decide +kernel

/-- `Γ : Con, x y : Tm Γ ℕ, e : Tm Γ (Id ℕ x y)`. -/
def ginCtxNNE : Ctx := ginCtxNN ++ [TmS (v 0) (giIdTy (v 0) (giNatTy (v 0)) (v 1) (v 2))]
/-- The variable `q[p]` of a `J` motive over ℕ, as `GatSelfDemo` writes it. -/
def ginYJN (g x : Tm) : Tm :=
  tmSub (giJE g (giNatTy g) x) (ext g (giNatTy g)) (giNatTy (ext g (giNatTy g))) (qS g (giNatTy g))
    (pS (ext g (giNatTy g)) (giIdM g (giNatTy g) x))

theorem ginS_yJN_c : check giPres
    (ginStepJ ginCtxNNE
      (tmSub (v 0) (giJE (v 0) (giNatTy (v 0)) (v 1)) (giNatTy (giJE (v 0) (giNatTy (v 0)) (v 1)))
        (ginYJN (v 0) (v 1)) (giJS (v 0) (giNatTy (v 0)) (v 1) (v 2) (v 3)))
      (v 2) (TmS (v 0) (giNatTy (v 0))))
    (ginStepD ginCtxNNE
      (tmSub (v 0) (giJE (v 0) (giNatTy (v 0)) (v 1)) (giNatTy (giJE (v 0) (giNatTy (v 0)) (v 1)))
        (ginYJN (v 0) (v 1)) (giJS (v 0) (giNatTy (v 0)) (v 1) (v 2) (v 3)))
      (v 2) (TmS (v 0) (giNatTy (v 0)))) = true := by decide +kernel

/-! ## Congruence of the macros -/

section
variable {g d s n x b y e t u a B : Tm}

theorem ginCongOdd (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (h : GinE n x (TmS g (giNatTy g))) :
    GinE (ginOddI g n) (ginOddI g x) (TmS g (ginBo g)) :=
  ginCongRecC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_false hg)
    (ginT_not (ginT_ext (ginT_NE hg) (ginT_bool (ginT_NE hg))) (ginT_qB (ginT_NE hg))) hn h

theorem ginCongDbl (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g)))
    (h : GinE n x (TmS g (giNatTy g))) :
    GinE (ginDblI g n) (ginDblI g x) (TmS g (giNatTy g)) :=
  ginCongRecC giNatTy ginT_nat ginNatSub hg (ginT_zero hg)
    (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_succ (ginT_NE (ginT_NE hg)) (ginT_qN (ginT_NE hg)))) hn h

theorem ginCongNot (hg : GinT g Con) (hb : GinT b (TmS g (ginBo g)))
    (h : GinE b x (TmS g (ginBo g))) : GinE (giNotI g b) (giNotI g x) (TmS g (ginBo g)) :=
  ginCongIfC Examples.TT.boolTy ginT_bool ginBoolSub hg (ginT_false hg) (ginT_true hg) hb h

/-! ## Instances of the steps -/

theorem ginS_idSubB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hy : GinT y (TmS d (ginBo d))) :
    GinE (tySub g d (giIdTy d (ginBo d) (ginTt d) y) s)
      (giIdTy g (ginBo g) (ginTt g) (tmSub g d (ginBo d) y s)) (Ty g) :=
  ginStepInst ginS_idSubB_c [g, d, s, y]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hy (.argsNil .teleNil)))))

theorem ginS_idSubN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hy : GinT y (TmS d (giNatTy d))) (hu : GinT u (TmS d (giNatTy d))) :
    GinE (tySub g d (giIdTy d (giNatTy d) y u) s)
      (giIdTy g (giNatTy g) (tmSub g d (giNatTy d) y s) (tmSub g d (giNatTy d) u s)) (Ty g) :=
  ginStepInst ginS_idSubN_c [g, d, s, y, u]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hy (.argsCons hu (.argsNil .teleNil))))))

theorem ginS_oddSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginBo d) (ginOddI d n) s) (ginOddI g (tmSub g d (giNatTy d) n s))
      (TmS g (ginBo g)) :=
  ginStepInst ginS_oddSub_c [g, d, s, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hn (.argsNil .teleNil)))))

theorem ginS_dblSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (ginDblI d n) s) (ginDblI g (tmSub g d (giNatTy d) n s))
      (TmS g (giNatTy g)) :=
  ginStepInst ginS_dblSub_c [g, d, s, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hn (.argsNil .teleNil)))))

theorem ginS_notSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hb : GinT b (TmS d (ginBo d))) :
    GinE (tmSub g d (ginBo d) (giNotI d b) s) (giNotI g (tmSub g d (ginBo d) b s))
      (TmS g (ginBo g)) :=
  ginStepInst ginS_notSub_c [g, d, s, b]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hb (.argsNil .teleNil)))))

theorem ginS_qN (hg : GinT g Con) (hu : GinT u (TmS g (giNatTy g))) :
    GinE (tmSub g (giNE g) (giNatTy (giNE g)) (qS g (giNatTy g)) (giSgN g u)) u
      (TmS g (giNatTy g)) :=
  ginStepInst ginS_qN_c [g, u] (.argsCons hg (.argsCons hu (.argsNil .teleNil)))

theorem ginS_qStep (hg : GinT g Con) (hc : GinT t (Ty (giNE g))) :
    GinE (tmSub (ext (giNE g) t) (giNE g) (giNatTy (giNE g)) (qS g (giNatTy g)) (giStepS g t))
      (giSucc (ext (giNE g) t) (giPredV g t)) (TmS (ext (giNE g) t) (giNatTy (ext (giNE g) t))) :=
  ginStepInst ginS_qStep_c [g, t] (.argsCons hg (.argsCons hc (.argsNil .teleNil)))

theorem ginS_dblZero (hg : GinT g Con) :
    GinE (ginDblI g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
  ginStepInst ginS_dblZero_c [g] (.argsCons hg (.argsNil .teleNil))

theorem ginS_dblSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (ginDblI g (giSucc g n)) (giSucc g (giSucc g (ginDblI g n))) (TmS g (giNatTy g)) :=
  ginStepInst ginS_dblSucc_c [g, n] (.argsCons hg (.argsCons hn (.argsNil .teleNil)))

theorem ginS_oddZero (hg : GinT g Con) :
    GinE (ginOddI g (giZero g)) (ginFf g) (TmS g (ginBo g)) :=
  ginStepInst ginS_oddZero_c [g] (.argsCons hg (.argsNil .teleNil))

theorem ginS_oddSucc (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (ginOddI g (giSucc g n)) (giNotI g (ginOddI g n)) (TmS g (ginBo g)) :=
  ginStepInst ginS_oddSucc_c [g, n] (.argsCons hg (.argsCons hn (.argsNil .teleNil)))

theorem ginS_notT (hg : GinT g Con) : GinE (giNotI g (ginTt g)) (ginFf g) (TmS g (ginBo g)) :=
  ginStepInst ginS_notT_c [g] (.argsCons hg (.argsNil .teleNil))

theorem ginS_notF (hg : GinT g Con) : GinE (giNotI g (ginFf g)) (ginTt g) (TmS g (ginBo g)) :=
  ginStepInst ginS_notF_c [g] (.argsCons hg (.argsNil .teleNil))

theorem ginS_beta (hg : GinT g Con) (ha : GinT a (Ty g)) (hB : GinT B (Ty (ext g a)))
    (ht : GinT t (TmS (ext g a) B)) (hu : GinT u (TmS g a)) :
    GinE (Examples.TT.aplTm g a B (Examples.TT.lamTm g a B t) u)
      (tmSub g (ext g a) B t (Examples.TT.sgS g a u))
      (TmS g (tySub g (ext g a) B (Examples.TT.sgS g a u))) :=
  ginStepInst ginS_beta_c [g, a, B, t, u]
    (.argsCons hg (.argsCons ha (.argsCons hB (.argsCons ht (.argsCons hu (.argsNil .teleNil))))))

theorem ginS_idM (hg : GinT g Con) (hy : GinT y (TmS g (ginBo g))) :
    GinE (tySub g (ext g (ginBo g)) (giIdM g (ginBo g) (ginTt g)) (Examples.TT.sgS g (ginBo g) y))
      (giIdTy g (ginBo g) (ginTt g) y) (Ty g) :=
  ginStepInst ginS_idM_c [g, y] (.argsCons hg (.argsCons hy (.argsNil .teleNil)))

theorem ginS_yJ (hg : GinT g Con) (hy : GinT y (TmS g (ginBo g)))
    (he : GinT e (TmS g (giIdTy g (ginBo g) (ginTt g) y))) :
    GinE (tmSub g (ginJF g) (ginBo (ginJF g)) (ginJY g) (giJS g (ginBo g) (ginTt g) y e)) y
      (TmS g (ginBo g)) :=
  ginStepInst ginS_yJ_c [g, y, e] (.argsCons hg (.argsCons hy (.argsCons he (.argsNil .teleNil))))

theorem ginS_idMN (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (hy : GinT y (TmS g (giNatTy g))) :
    GinE (tySub g (ext g (giNatTy g)) (giIdM g (giNatTy g) x) (Examples.TT.sgS g (giNatTy g) y))
      (giIdTy g (giNatTy g) x y) (Ty g) :=
  ginStepInst ginS_idMN_c [g, x, y] (.argsCons hg (.argsCons hx (.argsCons hy (.argsNil .teleNil))))

theorem ginS_yJN (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g)))
    (hy : GinT y (TmS g (giNatTy g))) (he : GinT e (TmS g (giIdTy g (giNatTy g) x y))) :
    GinE (tmSub g (giJE g (giNatTy g) x) (giNatTy (giJE g (giNatTy g) x)) (ginYJN g x)
        (giJS g (giNatTy g) x y e)) y (TmS g (giNatTy g)) :=
  ginStepInst ginS_yJN_c [g, x, y, e]
    (.argsCons hg (.argsCons hx (.argsCons hy (.argsCons he (.argsNil .teleNil)))))


/-! ## Parity of numerals -/

/-- The boolean literal `true` or `false` over `g`. -/
def ginBLit (g : Tm) : Bool → Tm
  | true => Examples.TT.trueTm g
  | false => Examples.TT.falseTm g

theorem ginNotLit (hg : GinT g Con) :
    ∀ c : Bool, GinE (giNotI g (ginBLit g c)) (ginBLit g (!c)) (TmS g (ginBo g))
  | true => ginS_notT hg
  | false => ginS_notF hg

/-- **`isOp k` computes to the parity of `k`** for every numeral `k`: a derivable
equation for each `k`, by induction in Lean. -/
theorem ginOddNum (hg : GinT g Con) :
    ∀ k : Nat, GinE (ginOddI g (giNum g k)) (ginBLit g (giOdd k)) (TmS g (ginBo g))
  | 0 => ginS_oddZero hg
  | k + 1 => .trans (ginS_oddSucc hg (ginT_num hg k))
      (.trans (ginCongNot hg (ginT_odd hg (ginT_num hg k)) (ginOddNum hg k)) (ginNotLit hg (giOdd k)))

/-- β for stage 1's `isOp`: `isOp · u = natrec … u`. -/
theorem ginIsOpBeta (hu : GinT u (TmS Examples.TT.emp (giNatTy Examples.TT.emp))) :
    GinE (giAp1 giIsOpF u) (ginOddI Examples.TT.emp u)
      (TmS Examples.TT.emp (ginBo Examples.TT.emp)) := by
  have hsg := ginT_sgN ginT_emp hu
  have b1 := ginConvEq ginT_emp
    (ginS_beta ginT_emp (ginT_nat ginT_emp) (ginT_bool ginT_G1) (ginT_odd ginT_G1 ginT_V1) hu)
    (ginBoolSub ginT_emp ginT_G1 hsg)
  have b2 := ginS_oddSub ginT_emp ginT_G1 hsg ginT_V1
  have b3 := ginCongOdd ginT_emp
    (ginConv ginT_emp (ginT_tmSub ginT_emp ginT_G1 (ginT_nat ginT_G1) ginT_V1 hsg)
      (ginNatSub ginT_emp ginT_G1 hsg)) (ginS_qN ginT_emp hu)
  exact .trans b1 (.trans b2 b3)

end

end Gat
end TreeCalculus
