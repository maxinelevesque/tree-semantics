/-
# Decoding inside the theory, stage 1: one-step equations over variables

The steps from which `GatSelfEqPair` assembles the substitution laws and the
computation rules of Cantor's pairing and of the unpairing of
`GatSelfCheckSyn`, as judgements of `giPres` over variables, found by the
elaborator, checked by `check` in the kernel and instantiated
(`ginStepInst`), as in `GatSelfEqStep`.

For `natrec` into `ℕ` (addition, triangular numbers) and into `Σ ℕ ℕ`
(unpairing), with `σ↑↑` the lifting of `σ` along `ℕ` and the motive:

* the substitution law of `natrec` at the closed motive, with its step under
  `σ↑↑` (`gseS_recSubN`, `gseS_recSubST`), the typing of `σ↑↑` (`gseT_LLN`,
  `gseT_LLS`), and the variables of the step under it, `r[σ↑↑] = r`,
  `m[σ↑↑] = m` (`gseS_rLiftN`, `gseS_mLiftN`, `gseS_rLiftST`);
* computation: `natrec … 0 = cz`, `natrec … (succ n) = cs[⟨⟨n⟩, natrec … n⟩]`,
  and the variables at that substitution, `r[⟨⟨n⟩, v⟩] = v`, `m[⟨⟨n⟩, v⟩] = n`
  (`gseS_recZeroN`, `gseS_recSuccN`, `gseS_rPairN`, `gseS_mPairN`, `gseS_recZeroST`,
  `gseS_recSuccST`, `gseS_rPairST`);
* pairs in `Σ ℕ ℕ`: `(x, y)[σ] = (x[σ], y[σ])`, `fst (x, y) = x`, `snd (x, y) = y`,
  and `if` at `Σ ℕ ℕ` under substitution and on literals (`gseS_prSubST`,
  `gseS_fstPrST`, `gseS_sndPrST`, `gseS_ifSubST`, `gseS_ifTrueST`, `gseS_ifFalseST`).

* `gseEN`, `gseLLN`, `gseLLS`     the step context of a `natrec` into `ℕ` and the liftings
* `gseOKNE`                       a step found by the elaborator without η for Σ (`gslCfgNE`),
                                  checked against `giPres` itself

Cost. The module takes about 160 seconds to build, almost all of it in three
steps at `Σ ℕ ℕ`: the substitution law of `natrec` (`gseS_recSubST`, about
100 s), its step variable (`gseS_rLiftST`, about 25 s) and `if`
(`gseS_ifSubST`, about 10 s), even with η for Σ left out of the search (with
it, about 145 s for the first). The steps at `ℕ` take a few seconds each.
They could be cut further by assembling the conversions of declaration 82 at
`Σ ℕ ℕ` by hand.

Not proved here. Nothing about the elaborator. The substitution laws of
`fst` and `snd` at `Σ ℕ ℕ` are not here: they are not rewriting rules of the
elaborator, and are derived in `GatSelfEqPair` from `gslFstSub`, `gslSndSub`.
-/
import TreeCalculus.GatSelfEqStep

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `g.ℕ.ℕ`, the step context of a `natrec` into `ℕ`. -/
def gseEN (g : Tm) : Tm := giStepE g (giMotN g)
/-- `σ↑↑ : Sub (g.ℕ.ℕ) (d.ℕ.ℕ)` and `σ↑↑ : Sub (g.ℕ.Σℕℕ) (d.ℕ.Σℕℕ)`. -/
def gseLLN (g d s : Tm) : Tm := Examples.TT.liftS (giNE g) (giNE d) (giMotN d) (gslLN g d s)
def gseLLS (g d s : Tm) : Tm := Examples.TT.liftS (giNE g) (giNE d) (ginST (giNE d)) (gslLN g d s)

/-- `Γ Δ : Con, σ : Sub Γ Δ, cz : Tm Δ ℕ, cs : Tm (Δ.ℕ.ℕ) ℕ, n : Tm Δ ℕ`. -/
def gseCtxRN : Ctx :=
  ginSubCtx ++ [TmS (v 1) (giNatTy (v 1)), TmS (gseEN (v 1)) (giNatTy (gseEN (v 1))), TmS (v 1) (giNatTy (v 1))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, cz : Tm Δ Σℕℕ, cs : Tm (Δ.ℕ.Σℕℕ) Σℕℕ, n : Tm Δ ℕ`. -/
def gseCtxRS : Ctx :=
  ginSubCtx ++ [TmS (v 1) (ginST (v 1)), TmS (ginUH (v 1)) (ginST (ginUH (v 1))), TmS (v 1) (giNatTy (v 1))]
/-- `Γ : Con, cz : Tm Γ ℕ, cs : Tm (Γ.ℕ.ℕ) ℕ` (and `n`), likewise at `Σ ℕ ℕ`. -/
def gseCtxZN : Ctx := [Con, TmS (v 0) (giNatTy (v 0)), TmS (gseEN (v 0)) (giNatTy (gseEN (v 0)))]
def gseCtxSN : Ctx := gseCtxZN ++ [TmS (v 0) (giNatTy (v 0))]
def gseCtxZS : Ctx := [Con, TmS (v 0) (ginST (v 0)), TmS (ginUH (v 0)) (ginST (ginUH (v 0)))]
def gseCtxSS : Ctx := gseCtxZS ++ [TmS (v 0) (giNatTy (v 0))]
/-- `Γ : Con, n v : Tm Γ ℕ` and `Γ : Con, n : Tm Γ ℕ, v : Tm Γ Σℕℕ`. -/
def gseCtxNV : Ctx := [Con, TmS (v 0) (giNatTy (v 0)), TmS (v 0) (giNatTy (v 0))]
def gseCtxNS : Ctx := [Con, TmS (v 0) (giNatTy (v 0)), TmS (v 0) (ginST (v 0))]
/-- `Γ Δ : Con, σ : Sub Γ Δ, ct cf : Tm Δ Σℕℕ, b : Tm Δ Bool`; `Γ : Con, ct cf : Tm Γ Σℕℕ`. -/
def gseCtxIS : Ctx :=
  ginSubCtx ++ [TmS (v 1) (ginST (v 1)), TmS (v 1) (ginST (v 1)), TmS (v 1) (ginBo (v 1))]
def gseCtxSS2 : Ctx := [Con, TmS (v 0) (ginST (v 0)), TmS (v 0) (ginST (v 0))]

/-- The step `⟨⟨n⟩, v⟩ : Sub Γ (Γ.ℕ.C)` of a `natrec` at a closed motive `C`. -/
def gseRP (g c n w : Tm) : Tm := pair g (giNE g) c (giSgN g n) w

/-- A step derived by the elaborator without η for Σ (`gslCfgNE`), accepted by `check`
against `giPres` itself; used where η makes the search slow. -/
def gseOKNE (G : Ctx) (l r : Tm) (A : Srt) : Prop := check giPres (ginStepJ G l r A) (gslStepDNE G l r A) = true

/-! ## `natrec` into `ℕ` -/

theorem gseT_LLN_c : check giPres (.tm ginSubCtx (gseLLN (v 0) (v 1) (v 2)) (Sub (gseEN (v 0)) (gseEN (v 1))))
    (ttTm giCfg ginSubCtx (gseLLN (v 0) (v 1) (v 2)) (Sub (gseEN (v 0)) (gseEN (v 1)))) = true := by
  decide +kernel

theorem gseS_recSubN_c : gseOK gseCtxRN
    (tmSub (v 0) (v 1) (giNatTy (v 1)) (giRec (v 1) (giMotN (v 1)) (v 3) (v 4) (v 5)) (v 2))
    (giRec (v 0) (giMotN (v 0)) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2))
      (tmSub (gseEN (v 0)) (gseEN (v 1)) (giNatTy (gseEN (v 1))) (v 4) (gseLLN (v 0) (v 1) (v 2)))
      (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_rLiftN_c : gseOK ginSubCtx
    (tmSub (gseEN (v 0)) (gseEN (v 1)) (giNatTy (gseEN (v 1))) (giRV (v 1) (giMotN (v 1))) (gseLLN (v 0) (v 1) (v 2)))
    (giRV (v 0) (giMotN (v 0))) (TmS (gseEN (v 0)) (giNatTy (gseEN (v 0)))) := by unfold gseOK; decide +kernel

theorem gseS_mLiftN_c : gseOK ginSubCtx
    (tmSub (gseEN (v 0)) (gseEN (v 1)) (giNatTy (gseEN (v 1))) (giPredV (v 1) (giMotN (v 1))) (gseLLN (v 0) (v 1) (v 2)))
    (giPredV (v 0) (giMotN (v 0))) (TmS (gseEN (v 0)) (giNatTy (gseEN (v 0)))) := by unfold gseOK; decide +kernel

theorem gseS_recZeroN_c : gseOK gseCtxZN (giRec (v 0) (giMotN (v 0)) (v 1) (v 2) (giZero (v 0))) (v 1)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_recSuccN_c : gseOK gseCtxSN (giRec (v 0) (giMotN (v 0)) (v 1) (v 2) (giSucc (v 0) (v 3)))
    (tmSub (v 0) (gseEN (v 0)) (giNatTy (gseEN (v 0))) (v 2)
      (gseRP (v 0) (giMotN (v 0)) (v 3) (giRec (v 0) (giMotN (v 0)) (v 1) (v 2) (v 3))))
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_rPairN_c : gseOK gseCtxNV
    (tmSub (v 0) (gseEN (v 0)) (giNatTy (gseEN (v 0))) (giRV (v 0) (giMotN (v 0))) (gseRP (v 0) (giMotN (v 0)) (v 1) (v 2)))
    (v 2) (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_mPairN_c : gseOK gseCtxNV
    (tmSub (v 0) (gseEN (v 0)) (giNatTy (gseEN (v 0))) (giPredV (v 0) (giMotN (v 0)))
      (gseRP (v 0) (giMotN (v 0)) (v 1) (v 2)))
    (v 1) (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

/-! ## `natrec` into `Σ ℕ ℕ` -/

theorem gseT_LLS_c : check giPres (.tm ginSubCtx (gseLLS (v 0) (v 1) (v 2)) (Sub (ginUH (v 0)) (ginUH (v 1))))
    (ttTm giCfg ginSubCtx (gseLLS (v 0) (v 1) (v 2)) (Sub (ginUH (v 0)) (ginUH (v 1)))) = true := by
  decide +kernel

theorem gseS_recSubST_c : gseOKNE gseCtxRS
    (tmSub (v 0) (v 1) (ginST (v 1)) (giRec (v 1) (ginST (giNE (v 1))) (v 3) (v 4) (v 5)) (v 2))
    (giRec (v 0) (ginST (giNE (v 0))) (tmSub (v 0) (v 1) (ginST (v 1)) (v 3) (v 2))
      (tmSub (ginUH (v 0)) (ginUH (v 1)) (ginST (ginUH (v 1))) (v 4) (gseLLS (v 0) (v 1) (v 2)))
      (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 5) (v 2)))
    (TmS (v 0) (ginST (v 0))) := by unfold gseOKNE; decide +kernel

theorem gseS_rLiftST_c : gseOKNE ginSubCtx
    (tmSub (ginUH (v 0)) (ginUH (v 1)) (ginST (ginUH (v 1))) (ginUR (v 1)) (gseLLS (v 0) (v 1) (v 2)))
    (ginUR (v 0)) (TmS (ginUH (v 0)) (ginST (ginUH (v 0)))) := by unfold gseOKNE; decide +kernel

theorem gseS_recZeroST_c : gseOK gseCtxZS (giRec (v 0) (ginST (giNE (v 0))) (v 1) (v 2) (giZero (v 0))) (v 1)
    (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_recSuccST_c : gseOK gseCtxSS (giRec (v 0) (ginST (giNE (v 0))) (v 1) (v 2) (giSucc (v 0) (v 3)))
    (tmSub (v 0) (ginUH (v 0)) (ginST (ginUH (v 0))) (v 2)
      (gseRP (v 0) (ginST (giNE (v 0))) (v 3) (giRec (v 0) (ginST (giNE (v 0))) (v 1) (v 2) (v 3))))
    (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_rPairST_c : gseOK gseCtxNS
    (tmSub (v 0) (ginUH (v 0)) (ginST (ginUH (v 0))) (ginUR (v 0)) (gseRP (v 0) (ginST (giNE (v 0))) (v 1) (v 2)))
    (v 2) (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

/-! ## Pairs and `if` at `Σ ℕ ℕ` -/

theorem gseS_prSubST_c : gseOK ginSubNN
    (tmSub (v 0) (v 1) (ginST (v 1)) (ginPr (v 1) (v 3) (v 4)) (v 2))
    (ginPr (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 3) (v 2)) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 4) (v 2)))
    (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_fstPrST_c : gseOK ginCtxNN (ginFst (v 0) (ginPr (v 0) (v 1) (v 2))) (v 1)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_sndPrST_c : gseOK ginCtxNN (ginSnd (v 0) (ginPr (v 0) (v 1) (v 2))) (v 2)
    (TmS (v 0) (giNatTy (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_ifSubST_c : gseOKNE gseCtxIS
    (tmSub (v 0) (v 1) (ginST (v 1)) (Examples.TT.ifTm (v 1) (ginST (Examples.TT.boolE (v 1))) (v 3) (v 4) (v 5)) (v 2))
    (Examples.TT.ifTm (v 0) (ginST (Examples.TT.boolE (v 0))) (tmSub (v 0) (v 1) (ginST (v 1)) (v 3) (v 2))
      (tmSub (v 0) (v 1) (ginST (v 1)) (v 4) (v 2)) (tmSub (v 0) (v 1) (ginBo (v 1)) (v 5) (v 2)))
    (TmS (v 0) (ginST (v 0))) := by unfold gseOKNE; decide +kernel

theorem gseS_ifTrueST_c : gseOK gseCtxSS2
    (Examples.TT.ifTm (v 0) (ginST (Examples.TT.boolE (v 0))) (v 1) (v 2) (ginTt (v 0))) (v 1)
    (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

theorem gseS_ifFalseST_c : gseOK gseCtxSS2
    (Examples.TT.ifTm (v 0) (ginST (Examples.TT.boolE (v 0))) (v 1) (v 2) (ginFf (v 0))) (v 2)
    (TmS (v 0) (ginST (v 0))) := by unfold gseOK; decide +kernel

/-! ## Instances -/

section
variable {g d s x y n w cz cs ct cf b : Tm}

theorem gseT_LLN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gseLLN g d s) (Sub (gseEN g) (gseEN d)) :=
  gslTyInst gseT_LLN_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseT_LLS (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinT (gseLLS g d s) (Sub (ginUH g) (ginUH d)) :=
  gslTyInst gseT_LLS_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseS_recSubN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT cz (TmS d (giNatTy d))) (hcs : GinT cs (TmS (gseEN d) (giNatTy (gseEN d))))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (giRec d (giMotN d) cz cs n) s)
      (giRec g (giMotN g) (tmSub g d (giNatTy d) cz s)
        (tmSub (gseEN g) (gseEN d) (giNatTy (gseEN d)) cs (gseLLN g d s)) (tmSub g d (giNatTy d) n s))
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_recSubN_c [g, d, s, cz, cs, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hz (.argsCons hcs (.argsCons hn
      (.argsNil .teleNil)))))))

theorem gseS_rLiftN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (gseEN g) (gseEN d) (giNatTy (gseEN d)) (giRV d (giMotN d)) (gseLLN g d s))
      (giRV g (giMotN g)) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginStepInst gseS_rLiftN_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseS_mLiftN (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (gseEN g) (gseEN d) (giNatTy (gseEN d)) (giPredV d (giMotN d)) (gseLLN g d s))
      (giPredV g (giMotN g)) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginStepInst gseS_mLiftN_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseS_recZeroN (hg : GinT g Con) (hz : GinT cz (TmS g (giNatTy g)))
    (hcs : GinT cs (TmS (gseEN g) (giNatTy (gseEN g)))) :
    GinE (giRec g (giMotN g) cz cs (giZero g)) cz (TmS g (giNatTy g)) :=
  ginStepInst gseS_recZeroN_c [g, cz, cs] (.argsCons hg (.argsCons hz (.argsCons hcs (.argsNil .teleNil))))

theorem gseS_recSuccN (hg : GinT g Con) (hz : GinT cz (TmS g (giNatTy g)))
    (hcs : GinT cs (TmS (gseEN g) (giNatTy (gseEN g)))) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giRec g (giMotN g) cz cs (giSucc g n))
      (tmSub g (gseEN g) (giNatTy (gseEN g)) cs (gseRP g (giMotN g) n (giRec g (giMotN g) cz cs n)))
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_recSuccN_c [g, cz, cs, n]
    (.argsCons hg (.argsCons hz (.argsCons hcs (.argsCons hn (.argsNil .teleNil)))))

theorem gseS_rPairN (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (hw : GinT w (TmS g (giNatTy g))) :
    GinE (tmSub g (gseEN g) (giNatTy (gseEN g)) (giRV g (giMotN g)) (gseRP g (giMotN g) n w)) w
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_rPairN_c [g, n, w] (.argsCons hg (.argsCons hn (.argsCons hw (.argsNil .teleNil))))

theorem gseS_mPairN (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (hw : GinT w (TmS g (giNatTy g))) :
    GinE (tmSub g (gseEN g) (giNatTy (gseEN g)) (giPredV g (giMotN g)) (gseRP g (giMotN g) n w)) n
      (TmS g (giNatTy g)) :=
  ginStepInst gseS_mPairN_c [g, n, w] (.argsCons hg (.argsCons hn (.argsCons hw (.argsNil .teleNil))))

theorem gseS_recSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hz : GinT cz (TmS d (ginST d))) (hcs : GinT cs (TmS (ginUH d) (ginST (ginUH d))))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginST d) (giRec d (ginST (giNE d)) cz cs n) s)
      (giRec g (ginST (giNE g)) (tmSub g d (ginST d) cz s)
        (tmSub (ginUH g) (ginUH d) (ginST (ginUH d)) cs (gseLLS g d s)) (tmSub g d (giNatTy d) n s))
      (TmS g (ginST g)) :=
  gslInstE gseS_recSubST_c [g, d, s, cz, cs, n]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hz (.argsCons hcs (.argsCons hn
      (.argsNil .teleNil)))))))

theorem gseS_rLiftST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub (ginUH g) (ginUH d) (ginST (ginUH d)) (ginUR d) (gseLLS g d s)) (ginUR g)
      (TmS (ginUH g) (ginST (ginUH g))) :=
  gslInstE gseS_rLiftST_c [g, d, s] (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem gseS_recZeroST (hg : GinT g Con) (hz : GinT cz (TmS g (ginST g)))
    (hcs : GinT cs (TmS (ginUH g) (ginST (ginUH g)))) :
    GinE (giRec g (ginST (giNE g)) cz cs (giZero g)) cz (TmS g (ginST g)) :=
  ginStepInst gseS_recZeroST_c [g, cz, cs] (.argsCons hg (.argsCons hz (.argsCons hcs (.argsNil .teleNil))))

theorem gseS_recSuccST (hg : GinT g Con) (hz : GinT cz (TmS g (ginST g)))
    (hcs : GinT cs (TmS (ginUH g) (ginST (ginUH g)))) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (giRec g (ginST (giNE g)) cz cs (giSucc g n))
      (tmSub g (ginUH g) (ginST (ginUH g)) cs (gseRP g (ginST (giNE g)) n (giRec g (ginST (giNE g)) cz cs n)))
      (TmS g (ginST g)) :=
  ginStepInst gseS_recSuccST_c [g, cz, cs, n]
    (.argsCons hg (.argsCons hz (.argsCons hcs (.argsCons hn (.argsNil .teleNil)))))

theorem gseS_rPairST (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (hw : GinT w (TmS g (ginST g))) :
    GinE (tmSub g (ginUH g) (ginST (ginUH g)) (ginUR g) (gseRP g (ginST (giNE g)) n w)) w (TmS g (ginST g)) :=
  ginStepInst gseS_rPairST_c [g, n, w] (.argsCons hg (.argsCons hn (.argsCons hw (.argsNil .teleNil))))

theorem gseS_prSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (hy : GinT y (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginST d) (ginPr d x y) s)
      (ginPr g (tmSub g d (giNatTy d) x s) (tmSub g d (giNatTy d) y s)) (TmS g (ginST g)) :=
  ginStepInst gseS_prSubST_c [g, d, s, x, y]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hx (.argsCons hy (.argsNil .teleNil))))))

theorem gseS_fstPrST (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinE (ginFst g (ginPr g x y)) x (TmS g (giNatTy g)) :=
  ginStepInst gseS_fstPrST_c [g, x, y] (.argsCons hg (.argsCons hx (.argsCons hy (.argsNil .teleNil))))

theorem gseS_sndPrST (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinE (ginSnd g (ginPr g x y)) y (TmS g (giNatTy g)) :=
  ginStepInst gseS_sndPrST_c [g, x, y] (.argsCons hg (.argsCons hx (.argsCons hy (.argsNil .teleNil))))

theorem gseS_ifSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hct : GinT ct (TmS d (ginST d))) (hcf : GinT cf (TmS d (ginST d))) (hb : GinT b (TmS d (ginBo d))) :
    GinE (tmSub g d (ginST d) (Examples.TT.ifTm d (ginST (Examples.TT.boolE d)) ct cf b) s)
      (Examples.TT.ifTm g (ginST (Examples.TT.boolE g)) (tmSub g d (ginST d) ct s) (tmSub g d (ginST d) cf s)
        (tmSub g d (ginBo d) b s)) (TmS g (ginST g)) :=
  gslInstE gseS_ifSubST_c [g, d, s, ct, cf, b]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsCons hct (.argsCons hcf (.argsCons hb
      (.argsNil .teleNil)))))))

theorem gseS_ifTrueST (hg : GinT g Con) (hct : GinT ct (TmS g (ginST g))) (hcf : GinT cf (TmS g (ginST g))) :
    GinE (Examples.TT.ifTm g (ginST (Examples.TT.boolE g)) ct cf (ginTt g)) ct (TmS g (ginST g)) :=
  ginStepInst gseS_ifTrueST_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

theorem gseS_ifFalseST (hg : GinT g Con) (hct : GinT ct (TmS g (ginST g))) (hcf : GinT cf (TmS g (ginST g))) :
    GinE (Examples.TT.ifTm g (ginST (Examples.TT.boolE g)) ct cf (ginFf g)) cf (TmS g (ginST g)) :=
  ginStepInst gseS_ifFalseST_c [g, ct, cf] (.argsCons hg (.argsCons hct (.argsCons hcf (.argsNil .teleNil))))

end

end Gat
end TreeCalculus
