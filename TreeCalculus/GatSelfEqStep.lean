/-
# The internal checker, stage 3: one-step equations over variables

The equations from which the internal theorems of `GatSelfEqLib`,
`GatSelfEqDec` and `GatSelfEqVar` (symmetry and the decision property of the
code equality, transport in identity types, the variable rule) are
assembled. Each is a judgement of `giPres` whose subterms are variables of
the GAT context, found by the rewriting elaborator of `GatTTElab`, checked by
`check` in the kernel, and instantiated at closed terms through admissibility
of substitution (`ginStepInst`), as in `GatSelfCheckStep` and `GatSelfSubStep`.
They are all small: substitution and computation steps of single symbols, a
few under one lifting, none under the double lifting of a `natrec` step (the
costly kind in `GatSelfCheckStep`).

With `A`, `B` arbitrary types, `x[p]` the weakening of `x` along a type, `σ↑`
the lifting along `ℕ` (`gslLN`), `⇑` the successor substitution of `natrec`
and `⟨⟨y⟩, e⟩` the substitution of a `J` motive:

* substitution: `(Π ℕ B)[σ] = Π ℕ B[σ↑]`, `(A → B)[σ] = A[σ] → B[σ]` (the arrow
  `A → B` is `Π A B[p]`), `(Id Bool x y)[σ] = Id Bool x[σ] y[σ]`,
  `(if b ct cf)[σ]` at `ℕ` (`gseS_piNSub`, `gseS_arrSub`, `gseS_idSubBB`, `gseS_ifSubN`);
* weakening: `x[p][σ↑] = x[σ][p]`, `x[p][⇑] = x[p][p]`, `B[p][⟨u⟩] = B`,
  `x[p][⟨u⟩] = x` at `ℕ` and `Bool` (`gseS_wkLiftN`, `gseS_wkStepN`, `gseS_tyWkSg`,
  `gseS_wkSgN`, `gseS_wkSgB`);
* the variable of `Bool` at `⟨u⟩`, and `if` on literals at `ℕ` and `Bool`
  (`gseS_qB`, `gseS_ifTrueB`, `gseS_ifTrueN`, `gseS_ifFalseN`);
* `J` with an arbitrary base type `A`: the type of the path variable at `⟨y⟩`,
  `(Id A[p] x[p] q)[⟨y⟩] = Id A x y`, a twice weakened constant and a once
  weakened body at `⟨⟨y⟩, e⟩`, `c[p][p][⟨⟨y⟩, e⟩] = c` and
  `t[p][⟨⟨y⟩, e⟩] = t[⟨y⟩]` (`gseS_idMA`, `gseS_jConstN`, `gseS_jBodyN`, `gseS_jBodyB`).

* `gseWk`, `gseWkN`, `gseWkB`, `gseWN`, `gseAtN`, `gseAtB`, `gseArr`, `gseIfN`
                                  weakening, instantiation `t[⟨u⟩]`, the arrow type,
                                  `if` at `ℕ`
* `gseOK`                         a step over variables, checked

Not proved here. Nothing about the elaborator; every step is checked by
`check`.
-/
import TreeCalculus.GatSelfSubStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## Notation -/

/-- `t[p] : Tm (g.A) (T[p])`, the weakening of `t : Tm g T` along `A`. -/
def gseWk (g A T t : Tm) : Tm := tmSub (ext g A) g T t (pS g A)
/-- Weakening at `ℕ` and at `Bool`. -/
def gseWkN (g A t : Tm) : Tm := gseWk g A (giNatTy g) t
def gseWkB (g A t : Tm) : Tm := gseWk g A (ginBo g) t
/-- `t[p] : Tm (g.ℕ) ℕ`, the weakening along `ℕ`. -/
def gseWN (g t : Tm) : Tm := gseWkN g (giNatTy g) t
/-- `t[⟨u⟩] : Tm g ℕ` (or `Bool`) for `t : Tm (g.A) ℕ` and `u : Tm g A`. -/
def gseAtN (g A t u : Tm) : Tm := tmSub g (ext g A) (giNatTy (ext g A)) t (Examples.TT.sgS g A u)
def gseAtB (g A t u : Tm) : Tm := tmSub g (ext g A) (ginBo (ext g A)) t (Examples.TT.sgS g A u)
/-- **The arrow** `A → B = Π A (B[p])` over `g`. -/
def gseArr (g A B : Tm) : Tm := Examples.TT.piTy g A (tySub (ext g A) g B (pS g A))
/-- `if b then ct else cf` at `ℕ`. -/
def gseIfN (g ct cf b : Tm) : Tm := Examples.TT.ifTm g (giNatTy (Examples.TT.boolE g)) ct cf b

/-- An equation over variables, derived by the elaborator and accepted by `check`. -/
def gseOK (G : Ctx) (l r : Tm) (A : Srt) : Prop := check giPres (ginStepJ G l r A) (ginStepD G l r A) = true

/-! ## Contexts of the steps -/

/-- `Γ Δ : Con, σ : Sub Γ Δ, B : Ty (Δ.ℕ)`. -/
def gseCtxPB : Ctx := ginSubCtx ++ [Ty (giNE (v 1))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, A B : Ty Δ`. -/
def gseCtxAB : Ctx := ginSubCtx ++ [Ty (v 1), Ty (v 1)]
/-- `Γ : Con, A B : Ty Γ, u : Tm Γ A`. -/
def gseCtxWT : Ctx := [Con, Ty (v 0), Ty (v 0), TmS (v 0) (v 1)]
/-- `Γ : Con, A : Ty Γ, x : Tm Γ ℕ` (or `Bool`), `u : Tm Γ A`. -/
def gseCtxWN : Ctx := [Con, Ty (v 0), TmS (v 0) (giNatTy (v 0)), TmS (v 0) (v 1)]
def gseCtxWB : Ctx := [Con, Ty (v 0), TmS (v 0) (ginBo (v 0)), TmS (v 0) (v 1)]
/-- `Γ Δ : Con, σ : Sub Γ Δ, x y : Tm Δ Bool`. -/
def gseCtxBB2 : Ctx := ginSubCtx ++ [TmS (v 1) (ginBo (v 1)), TmS (v 1) (ginBo (v 1))]
/-- `Γ : Con, C : Ty (Γ.ℕ), x : Tm Γ ℕ`. -/
def gseCtxCN : Ctx := [Con, Ty (giNE (v 0)), TmS (v 0) (giNatTy (v 0))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, ct cf : Tm Δ ℕ, b : Tm Δ Bool`. -/
def gseCtxIN : Ctx :=
  ginSubCtx ++ [TmS (v 1) (giNatTy (v 1)), TmS (v 1) (giNatTy (v 1)), TmS (v 1) (ginBo (v 1))]
/-- `Γ : Con, A : Ty Γ, x y : Tm Γ A`. -/
def gseCtxXY : Ctx := [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (v 1)]
/-- `Γ : Con, A : Ty Γ, x : Tm Γ A, c : Tm Γ ℕ, y : Tm Γ A, e : Tm Γ (Id A x y)`. -/
def gseCtxJC : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (giNatTy (v 0)), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]
/-- `Γ : Con, A : Ty Γ, x : Tm Γ A, t : Tm (Γ.A) ℕ` (or `Bool`), `y : Tm Γ A, e : Tm Γ (Id A x y)`. -/
def gseCtxJT : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (ext (v 0) (v 1)) (giNatTy (ext (v 0) (v 1))), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]
def gseCtxJB : Ctx :=
  [Con, Ty (v 0), TmS (v 0) (v 1), TmS (ext (v 0) (v 1)) (ginBo (ext (v 0) (v 1))), TmS (v 0) (v 1),
   TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 4))]

/-- The weakenings in a `J` motive over `Γ.A.Id(A[p], x[p], q)`. -/
def gseJW (g A x t : Tm) : Tm := gseWkN (ext g A) (giIdM g A x) t
def gseJWB (g A x t : Tm) : Tm := gseWkB (ext g A) (giIdM g A x) t

/-! ## The steps -/

theorem gseS_piNSub_c : gseOK gseCtxPB
    (tySub (v 0) (v 1) (Examples.TT.piTy (v 1) (giNatTy (v 1)) (v 3)) (v 2))
    (Examples.TT.piTy (v 0) (giNatTy (v 0)) (tySub (giNE (v 0)) (giNE (v 1)) (v 3) (gslLN (v 0) (v 1) (v 2))))
    (Ty (v 0)) := by unfold gseOK; decide +kernel

theorem gseS_wkLiftN_c : gseOK ginSubN
    (tmSub (giNE (v 0)) (giNE (v 1)) (giNatTy (giNE (v 1))) (gseWN (v 1) (v 3)) (gslLN (v 0) (v 1) (v 2)))
    (gseWN (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2)))
    (TmS (giNE (v 0)) (giNatTy (giNE (v 0)))) := by unfold gseOK; decide +kernel

theorem gseS_arrSub_c : gseOK gseCtxAB
    (tySub (v 0) (v 1) (gseArr (v 1) (v 3) (v 4)) (v 2))
    (gseArr (v 0) (tySub (v 0) (v 1) (v 3) (v 2)) (tySub (v 0) (v 1) (v 4) (v 2)))
    (Ty (v 0)) := by unfold gseOK; decide +kernel

theorem gseS_tyWkSg_c : gseOK gseCtxWT
    (tySub (v 0) (ext (v 0) (v 1)) (tySub (ext (v 0) (v 1)) (v 0) (v 2) (pS (v 0) (v 1)))
      (Examples.TT.sgS (v 0) (v 1) (v 3)))
    (v 2) (Ty (v 0)) := by unfold gseOK; decide +kernel

theorem gseS_wkSgN_c : gseOK gseCtxWN
    (gseAtN (v 0) (v 1) (gseWkN (v 0) (v 1) (v 2)) (v 3)) (v 2)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_wkSgB_c : gseOK gseCtxWB
    (gseAtB (v 0) (v 1) (gseWkB (v 0) (v 1) (v 2)) (v 3)) (v 2)
    (TmS (v 0) (ginBo (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_idSubBB_c : gseOK gseCtxBB2
    (tySub (v 0) (v 1) (giIdTy (v 1) (ginBo (v 1)) (v 3) (v 4)) (v 2))
    (giIdTy (v 0) (ginBo (v 0)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 3) (v 2))
      (tmSub (v 0) (v 1) (ginBo (v 1)) (v 4) (v 2)))
    (Ty (v 0)) := by unfold gseOK; decide +kernel

theorem gseS_wkStepN_c : gseOK gseCtxCN
    (tmSub ginCE (giNE (v 0)) (giNatTy (giNE (v 0))) (gseWN (v 0) (v 2)) (giStepS (v 0) (v 1)))
    (tmSub ginCE (giNE (v 0)) (giNatTy (giNE (v 0))) (gseWN (v 0) (v 2)) (pS (giNE (v 0)) (v 1)))
    (TmS ginCE (giNatTy ginCE)) := by unfold gseOK; decide +kernel

theorem gseS_ifTrueB_c : gseOK gslCtxBB
    (Examples.TT.ifTm (v 0) (ginBo (Examples.TT.boolE (v 0))) (v 1) (v 2) (ginTt (v 0))) (v 1)
    (TmS (v 0) (ginBo (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_ifSubN_c : gseOK gseCtxIN
    (tmSub (v 0) (v 1) (giNatTy (v 1)) (gseIfN (v 1) (v 3) (v 4) (v 5)) (v 2))
    (gseIfN (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2)) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 4) (v 2))
      (tmSub (v 0) (v 1) (ginBo (v 1)) (v 5) (v 2)))
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_ifTrueN_c : gseOK ginCtxNN (gseIfN (v 0) (v 1) (v 2) (ginTt (v 0))) (v 1)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_ifFalseN_c : gseOK ginCtxNN (gseIfN (v 0) (v 1) (v 2) (ginFf (v 0))) (v 2)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_qB_c : gseOK ginCtxB
    (tmSub (v 0) (Examples.TT.boolE (v 0)) (ginBo (Examples.TT.boolE (v 0))) (qS (v 0) (ginBo (v 0)))
      (Examples.TT.sgB (v 0) (v 1)))
    (v 1) (TmS (v 0) (ginBo (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_idMA_c : gseOK gseCtxXY
    (tySub (v 0) (ext (v 0) (v 1)) (giIdM (v 0) (v 1) (v 2)) (Examples.TT.sgS (v 0) (v 1) (v 3)))
    (giIdTy (v 0) (v 1) (v 2) (v 3)) (Ty (v 0)) := by unfold gseOK; decide +kernel

theorem gseS_jConstN_c : gseOK gseCtxJC
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (giNatTy (giJE (v 0) (v 1) (v 2)))
      (gseJW (v 0) (v 1) (v 2) (gseWkN (v 0) (v 1) (v 3))) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (v 3) (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_jBodyN_c : gseOK gseCtxJT
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (giNatTy (giJE (v 0) (v 1) (v 2)))
      (gseJW (v 0) (v 1) (v 2) (v 3)) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (gseAtN (v 0) (v 1) (v 3) (v 4)) (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_jBodyB_c : gseOK gseCtxJB
    (tmSub (v 0) (giJE (v 0) (v 1) (v 2)) (ginBo (giJE (v 0) (v 1) (v 2)))
      (gseJWB (v 0) (v 1) (v 2) (v 3)) (giJS (v 0) (v 1) (v 2) (v 4) (v 5)))
    (gseAtB (v 0) (v 1) (v 3) (v 4)) (TmS (v 0) (ginBo (v 0))) := by unfold gseOK; decide +kernel

/-! ## Instances at closed terms -/

section
variable {g d s x y u t c e A B ct cf : Tm}

theorem gseS_piNSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hB : GinT B (Ty (giNE d))) :
    GinE (tySub g d (Examples.TT.piTy d (giNatTy d) B) s)
      (Examples.TT.piTy g (giNatTy g) (tySub (giNE g) (giNE d) B (gslLN g d s))) (Ty g) :=
  ginStepInst gseS_piNSub_c [g, d, s, B]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hB (.argsNil .teleNil)))))

theorem gseS_wkLiftN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) :
    GinE (tmSub (giNE g) (giNE d) (giNatTy (giNE d)) (gseWN d x) (gslLN g d s))
      (gseWN g (tmSub g d (giNatTy d) x s)) (TmS (giNE g) (giNatTy (giNE g))) :=
  ginStepInst gseS_wkLiftN_c [g, d, s, x]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hx (.argsNil .teleNil)))))

theorem gseS_arrSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hA : GinT A (Ty d)) (hB : GinT B (Ty d)) :
    GinE (tySub g d (gseArr d A B) s) (gseArr g (tySub g d A s) (tySub g d B s)) (Ty g) :=
  ginStepInst gseS_arrSub_c [g, d, s, A, B]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hA (.argsCons hB (.argsNil .teleNil))))))

theorem gseS_tyWkSg (hg : GinT g Con) (hA : GinT A (Ty g)) (hB : GinT B (Ty g)) (hu : GinT u (TmS g A)) :
    GinE (tySub g (ext g A) (tySub (ext g A) g B (pS g A)) (Examples.TT.sgS g A u)) B (Ty g) :=
  ginStepInst gseS_tyWkSg_c [g, A, B, u]
    (.argsCons hg (.argsCons hA (.argsCons hB (.argsCons hu (.argsNil .teleNil)))))

theorem gseS_wkSgN (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g (giNatTy g)))
    (hu : GinT u (TmS g A)) : GinE (gseAtN g A (gseWkN g A x) u) x (TmS g (giNatTy g)) :=
  ginStepInst gseS_wkSgN_c [g, A, x, u]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hu (.argsNil .teleNil)))))

theorem gseS_wkSgB (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g (ginBo g)))
    (hu : GinT u (TmS g A)) : GinE (gseAtB g A (gseWkB g A x) u) x (TmS g (ginBo g)) :=
  ginStepInst gseS_wkSgB_c [g, A, x, u]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hu (.argsNil .teleNil)))))

theorem gseS_idSubBB (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (ginBo d))) (hy : GinT y (TmS d (ginBo d))) :
    GinE (tySub g d (giIdTy d (ginBo d) x y) s)
      (giIdTy g (ginBo g) (tmSub g d (ginBo d) x s) (tmSub g d (ginBo d) y s)) (Ty g) :=
  ginStepInst gseS_idSubBB_c [g, d, s, x, y]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hx (.argsCons hy (.argsNil .teleNil))))))

theorem gseS_wkStepN (hg : GinT g Con) (hc : GinT c (Ty (giNE g))) (hx : GinT x (TmS g (giNatTy g))) :
    GinE (tmSub (ext (giNE g) c) (giNE g) (giNatTy (giNE g)) (gseWN g x) (giStepS g c))
      (tmSub (ext (giNE g) c) (giNE g) (giNatTy (giNE g)) (gseWN g x) (pS (giNE g) c))
      (TmS (ext (giNE g) c) (giNatTy (ext (giNE g) c))) :=
  ginStepInst gseS_wkStepN_c [g, c, x] (.argsCons hg (.argsCons hc (.argsCons hx (.argsNil .teleNil))))

theorem gseS_ifTrueB (hg : GinT g Con) (hct : GinT ct (TmS g (ginBo g))) (hcf : GinT cf (TmS g (ginBo g))) :
    GinE (Examples.TT.ifTm g (ginBo (Examples.TT.boolE g)) ct cf (ginTt g)) ct (TmS g (ginBo g)) :=
  ginStepInst gseS_ifTrueB_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

theorem gseS_ifSubN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hct : GinT ct (TmS d (giNatTy d))) (hcf : GinT cf (TmS d (giNatTy d))) (hb : GinT x (TmS d (ginBo d))) :
    GinE (tmSub g d (giNatTy d) (gseIfN d ct cf x) s)
      (gseIfN g (tmSub g d (giNatTy d) ct s) (tmSub g d (giNatTy d) cf s) (tmSub g d (ginBo d) x s))
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_ifSubN_c [g, d, s, ct, cf, x]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hct (.argsCons hcf (.argsCons hb
      (.argsNil .teleNil)))))))

theorem gseS_ifTrueN (hg : GinT g Con) (hct : GinT ct (TmS g (giNatTy g))) (hcf : GinT cf (TmS g (giNatTy g))) :
    GinE (gseIfN g ct cf (ginTt g)) ct (TmS g (giNatTy g)) :=
  ginStepInst gseS_ifTrueN_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

theorem gseS_ifFalseN (hg : GinT g Con) (hct : GinT ct (TmS g (giNatTy g))) (hcf : GinT cf (TmS g (giNatTy g))) :
    GinE (gseIfN g ct cf (ginFf g)) cf (TmS g (giNatTy g)) :=
  ginStepInst gseS_ifFalseN_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

theorem gseS_qB (hg : GinT g Con) (hu : GinT u (TmS g (ginBo g))) :
    GinE (tmSub g (Examples.TT.boolE g) (ginBo (Examples.TT.boolE g)) (qS g (ginBo g)) (Examples.TT.sgB g u)) u
      (TmS g (ginBo g)) :=
  ginStepInst gseS_qB_c [g, u] (.argsCons hg (.argsCons hu (.argsNil .teleNil)))

theorem gseS_idMA (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A)) (hy : GinT y (TmS g A)) :
    GinE (tySub g (ext g A) (giIdM g A x) (Examples.TT.sgS g A y)) (giIdTy g A x y) (Ty g) :=
  ginStepInst gseS_idMA_c [g, A, x, y]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hy (.argsNil .teleNil)))))

theorem gseS_jConstN (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (hc : GinT c (TmS g (giNatTy g))) (hy : GinT y (TmS g A)) (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (giNatTy (giJE g A x)) (gseJW g A x (gseWkN g A c)) (giJS g A x y e)) c
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_jConstN_c [g, A, x, c, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons hc (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

theorem gseS_jBodyN (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (ht : GinT t (TmS (ext g A) (giNatTy (ext g A)))) (hy : GinT y (TmS g A))
    (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (giNatTy (giJE g A x)) (gseJW g A x t) (giJS g A x y e)) (gseAtN g A t y)
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_jBodyN_c [g, A, x, t, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons ht (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

theorem gseS_jBodyB (hg : GinT g Con) (hA : GinT A (Ty g)) (hx : GinT x (TmS g A))
    (ht : GinT t (TmS (ext g A) (ginBo (ext g A)))) (hy : GinT y (TmS g A))
    (he : GinT e (TmS g (giIdTy g A x y))) :
    GinE (tmSub g (giJE g A x) (ginBo (giJE g A x)) (gseJWB g A x t) (giJS g A x y e)) (gseAtB g A t y)
      (TmS g (ginBo g)) :=
  ginStepInst gseS_jBodyB_c [g, A, x, t, y, e]
    (.argsCons hg (.argsCons hA (.argsCons hx (.argsCons ht (.argsCons hy (.argsCons he
      (.argsNil .teleNil)))))))

end

end Gat
end TreeCalculus
