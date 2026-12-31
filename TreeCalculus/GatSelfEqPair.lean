/-
# Decoding inside the theory: pairing inverts unpairing

The unpairing of `GatSelfCheckSyn`, `unpair n = natrec (Σ ℕ ℕ) (0, 0) step n`
with the diagonal step `(0, y) ↦ (y + 1, 0)`, `(x + 1, y) ↦ (x, y + 1)`, is
proved correct **inside** `giPres`, against Cantor's pairing written as a
term of the theory, `⟨x, y⟩ = T (x + y) + y` with the triangular numbers
`T n = natrec ℕ 0 (λ m r. succ (r + m)) n` (the pairing `ginPair` of
`GatSelfCheckCode`):

  **`◇ ⊢ λ n. natrec … : Π (n : ℕ). Id ℕ ⟨fst (unpair n), snd (unpair n)⟩ n`**
  (`gsePU_typed`)

so every number is the pairing of its decoding. This is the direction that
iteration makes natural: by induction on `n`, since `unpair (succ n)` is
`step (unpair n)` judgementally and `unpair n = (fst (unpair n), snd (unpair n))`
by η for Σ, it is enough that `⟨step (x, y)⟩ = succ ⟨x, y⟩` for all `x, y`
(`gseL_rec`), which is a case analysis on `x` (a `natrec` with `y` as a
parameter) and two arithmetic lemmas proved by induction inside the theory,
`0 + y = y` and `(succ x) + y = succ (x + y)` (`gseAZ_rec`, `gseAS_rec`); the
cases close by transport along those (`gseTrL`, a `J`) and by computation.

What the induction needs, all derived here as Lean theorems about
derivability:
* the substitution laws of `fst` and `snd` at `Σ ℕ ℕ` (`gseFstSubST`,
  `gseSndSubST`), from the general derived laws of `GatSelfSub` with the
  annotations converted;
* the substitution laws of the diagonal step, of `unpair`, of `+`, `T` and the
  pairing (`gseStepSub`, `gseUnpairSub`, `gseAddSub`, `gseTriSub`, `gsePairSub`);
* the computation rules on open terms: `unpair 0 = (0, 0)`,
  `unpair (succ n) = step (unpair n)`, `step (0, y) = (succ y, 0)`,
  `step (succ x, y) = (x, succ y)`, `x + 0 = x`, `x + succ y = succ (x + y)`,
  `T 0 = 0`, `T (succ n) = succ (T n + n)` (`gseUnpairZ`, `gseUnpairS`,
  `gseStepZ`, `gseStepS`, `gseAddZ`, `gseAddS`, `gseTriZ`, `gseTriS`).

* `gseTri`, `gsePair`, `gseQ`, `gsePQ`, `gsePU`   the triangular numbers, the pairing,
                                  `step (x, y)`, `⟨step (x, y)⟩`, `⟨unpair n⟩`
* `gseTrL`, `gseT_trL`            transport in `y ↦ Id ℕ (t y) c`
* `gseAZF`, **`gseAZ_rec`**, `gseASF`, **`gseAS_rec`**   `0 + n = n`, `succ x + n = succ (x + n)`,
                                  inside the theory over any context
* `gseLF`, **`gseL_rec`**         `⟨step (x, y)⟩ = succ ⟨x, y⟩`, inside the theory
* `gsePUF`, **`gsePU_rec`**, **`gsePU_typed`**, `gsePUTy_eq`, `gsePU_check`   the theorem

Not proved here (`GatSelfDecPair` proves it). The other direction,
`unpair ⟨a, b⟩ = (a, b)` (the one that
makes `nth` correct on coded lists), and `nth` and `drop` correct on lists
built with `cons`: proved in `GatSelfDecPair` and `GatSelfDecList` by an
induction along diagonals that carries the position as a hypothesis
`Id ℕ m (x + k)`, so no internal order or subtraction is needed. The
pairing here is a term of the theory; that it denotes `ginPair` in the set
model is not stated.
-/
import TreeCalculus.GatSelfEqPairStep
import TreeCalculus.GatSelfEqDec

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- **The triangular numbers** `T n = natrec ℕ 0 (λ m r. succ (r + m)) n` over `g`. -/
def gseTri (g n : Tm) : Tm :=
  giRec g (giMotN g) (giZero g)
    (giSucc (gseEN g) (giAddI (gseEN g) (giRV g (giMotN g)) (giPredV g (giMotN g)))) n
/-- **Cantor's pairing** `⟨x, y⟩ = T (x + y) + y` over `g`. -/
def gsePair (g x y : Tm) : Tm := giAddI g (gseTri g (giAddI g x y)) y
/-- `step (x, y)` and `⟨fst (step (x, y)), snd (step (x, y))⟩`. -/
def gseQ (g x y : Tm) : Tm := ginStepI g (ginPr g x y)
def gsePQ (g x y : Tm) : Tm := gsePair g (ginFst g (gseQ g x y)) (ginSnd g (gseQ g x y))
/-- `⟨fst (unpair n), snd (unpair n)⟩`. -/
def gsePU (g n : Tm) : Tm := gsePair g (ginFst g (ginUnpairI g n)) (ginSnd g (ginUnpairI g n))

section
variable {g d s x y n p p' w x' y' X A c t e : Tm}

/-! ## Typing -/

theorem gseT_EN (hg : GinT g Con) : GinT (gseEN g) Con := ginT_NE (ginT_NE hg)

theorem gseT_rv (hg : GinT g Con) : GinT (giRV g (giMotN g)) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginT_qN (ginT_NE hg)

theorem gseT_mv (hg : GinT g Con) : GinT (giPredV g (giMotN g)) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginT_predV hg (ginT_nat (ginT_NE hg))

theorem gseT_addStep (hg : GinT g Con) :
    GinT (giSucc (gseEN g) (giRV g (giMotN g))) (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginT_succ (gseT_EN hg) (gseT_rv hg)

theorem gseT_triStep (hg : GinT g Con) :
    GinT (giSucc (gseEN g) (giAddI (gseEN g) (giRV g (giMotN g)) (giPredV g (giMotN g))))
      (TmS (gseEN g) (giNatTy (gseEN g))) :=
  ginT_succ (gseT_EN hg) (ginT_add (gseT_EN hg) (gseT_rv hg) (gseT_mv hg))

theorem gseT_tri (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) : GinT (gseTri g n) (TmS g (giNatTy g)) :=
  ginT_recC giNatTy ginT_nat ginNatSub hg (ginT_zero hg) (gseT_triStep hg) hn

theorem gseT_pair (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinT (gsePair g x y) (TmS g (giNatTy g)) :=
  ginT_add hg (gseT_tri hg (ginT_add hg hx hy)) hy

theorem gseT_pr00 (hg : GinT g Con) : GinT (ginPr g (giZero g) (giZero g)) (TmS g (ginST g)) :=
  ginT_prN hg (ginT_zero hg) (ginT_zero hg)

theorem gseT_UR (hg : GinT g Con) : GinT (ginUR g) (TmS (ginUH g) (ginST (ginUH g))) := by
  have hgN := ginT_NE hg
  have hh : GinT (ginUH g) Con := ginT_ext hgN (ginT_ST hgN)
  exact ginConv hh (ginT_q hgN (ginT_ST hgN)) (ginSTSub hh hgN (ginT_p hgN (ginT_ST hgN)))

theorem gseT_UH (hg : GinT g Con) : GinT (ginUH g) Con := ginT_ext (ginT_NE hg) (ginT_ST (ginT_NE hg))

theorem gseT_Q (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinT (gseQ g x y) (TmS g (ginST g)) := ginT_stepI hg (ginT_prN hg hx hy)

theorem gseT_PQ (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinT (gsePQ g x y) (TmS g (giNatTy g)) :=
  gseT_pair hg (ginT_fstN hg (gseT_Q hg hx hy)) (ginT_sndN hg (gseT_Q hg hx hy))

theorem gseT_PU (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) : GinT (gsePU g n) (TmS g (giNatTy g)) :=
  gseT_pair hg (ginT_fstN hg (ginT_unpair hg hn)) (ginT_sndN hg (ginT_unpair hg hn))

/-! ## Congruence -/

theorem gseCongAdd (hg : GinT g Con) (hy : GinT y (TmS g (giNatTy g))) (ex : GinE x x' (TmS g (giNatTy g)))
    (ey : GinE y y' (TmS g (giNatTy g))) : GinE (giAddI g x y) (giAddI g x' y') (TmS g (giNatTy g)) :=
  gslCongRec giNatTy ginT_nat ginNatSub hg ex (.refl (gseT_addStep hg)) ey hy

theorem gseCongTri (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n x (TmS g (giNatTy g))) :
    GinE (gseTri g n) (gseTri g x) (TmS g (giNatTy g)) :=
  ginCongRecC giNatTy ginT_nat ginNatSub hg (ginT_zero hg) (gseT_triStep hg) hn e

theorem gseCongPair (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) (ey : GinE y y' (TmS g (giNatTy g))) :
    GinE (gsePair g x y) (gsePair g x' y') (TmS g (giNatTy g)) :=
  gseCongAdd hg hy (gseCongTri hg (ginT_add hg hx hy) (gseCongAdd hg hy ex ey)) ey

theorem gseCongFst (hg : GinT g Con) (e : GinE p p' (TmS g (ginST g))) :
    GinE (ginFst g p) (ginFst g p') (TmS g (giNatTy g)) :=
  Derivable.opCong (f := 41) (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (B := TmS (v 0) (v 1)) (σ := [g, giNatTy g, giNatTy (giNE g), p]) (τ := [g, giNatTy g, giNatTy (giNE g), p'])
    rfl (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_nat (ginT_NE hg)))
      (.argsEqCons e (.argsEqNil .teleNil)))))

theorem gseCongSnd (hg : GinT g Con) (hp : GinT p (TmS g (ginST g))) (e : GinE p p' (TmS g (ginST g))) :
    GinE (ginSnd g p) (ginSnd g p') (TmS g (giNatTy g)) :=
  ginConvEq hg
    (Derivable.opCong (f := 42) (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
      (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2)
        (Examples.TT.sgS (v 0) (v 1) (Examples.TT.fstTm (v 0) (v 1) (v 2) (v 3)))))
      (σ := [g, giNatTy g, giNatTy (giNE g), p]) (τ := [g, giNatTy g, giNatTy (giNE g), p'])
      rfl (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_nat (ginT_NE hg)))
        (.argsEqCons e (.argsEqNil .teleNil))))))
    (ginNatSub hg (ginT_NE hg) (ginT_sgN hg (ginT_fstN hg hp)))

theorem gseCongPr (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (ex : GinE x x' (TmS g (giNatTy g)))
    (ey : GinE y y' (TmS g (giNatTy g))) : GinE (ginPr g x y) (ginPr g x' y') (TmS g (ginST g)) :=
  Derivable.opCong (f := 40)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (v 1),
      TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 3)))])
    (B := TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))) (σ := [g, giNatTy g, giNatTy (giNE g), x, y])
    (τ := [g, giNatTy g, giNatTy (giNE g), x', y']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl (ginT_nat hg)) (.argsEqCons (.refl (ginT_nat (ginT_NE hg)))
      (.argsEqCons ex (.argsEqCons (ginConvEq hg ey (.symm (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hx))))
        (.argsEqNil .teleNil))))))

theorem gseCongStep (hg : GinT g Con) (hp : GinT p (TmS g (ginST g))) (e : GinE p p' (TmS g (ginST g))) :
    GinE (ginStepI g p) (ginStepI g p') (TmS g (ginST g)) := by
  have hf := ginT_fstN hg hp
  have hsn := ginT_sndN hg hp
  have ef := gseCongFst hg e
  have es := ginCongSucc hg (gseCongSnd hg hp e)
  exact gseCongIfC ginST ginT_ST ginSTSub hg
    (gseCongPr hg (ginT_succ hg hsn) es (.refl (ginT_zero hg)))
    (gseCongPr hg (ginT_pred hg hf) (gslCongPred hg hf ef) es)
    (gslCongIsZero hg hf ef) (ginT_isZero hg hf)

theorem gseCongUnpair (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (e : GinE n x (TmS g (giNatTy g))) :
    GinE (ginUnpairI g n) (ginUnpairI g x) (TmS g (ginST g)) :=
  ginCongRecC ginST ginT_ST ginSTSub hg (gseT_pr00 hg) (ginT_stepI (gseT_UH hg) (gseT_UR hg)) hn e

theorem gseCongQ (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) (ey : GinE y y' (TmS g (giNatTy g))) :
    GinE (gseQ g x y) (gseQ g x' y') (TmS g (ginST g)) :=
  gseCongStep hg (ginT_prN hg hx hy) (gseCongPr hg hx ex ey)

theorem gseCongPQ (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g)))
    (ex : GinE x x' (TmS g (giNatTy g))) (ey : GinE y y' (TmS g (giNatTy g))) :
    GinE (gsePQ g x y) (gsePQ g x' y') (TmS g (giNatTy g)) := by
  have hQ := gseT_Q hg hx hy
  have eQ := gseCongQ hg hx hy ex ey
  exact gseCongPair hg (ginT_fstN hg hQ) (ginT_sndN hg hQ) (gseCongFst hg eQ) (gseCongSnd hg hQ eQ)

/-! ## Substitution laws -/

/-- **`(fst p)[σ] = fst (p[σ])` at `Σ ℕ ℕ`**, from `gslFstSub` with the annotations converted. -/
theorem gseFstSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hp : GinT p (TmS d (ginST d))) :
    GinE (tmSub g d (giNatTy d) (ginFst d p) s) (ginFst g (tmSub g d (ginST d) p s)) (TmS g (giNatTy g)) := by
  have hN := ginT_nat hd
  have hNN := ginT_nat (ginT_NE hd)
  have hA := ginT_tySub hg hd hN hs
  have hgA := ginT_ext hg hA
  have hl := gslT_lift hg hd hN hs
  have eA := ginNatSub hg hd hs
  have eB : GinE (gslBL g d (giNatTy d) (giNatTy (giNE d)) s) (giNatTy (giNE g))
      (Ty (ext g (gslAS g d (giNatTy d) s))) :=
    (ginNatSub hgA (ginT_NE hd) hl).trans
      (Derivable.opCong (f := 73) (Δ := [Con]) (B := Ty (v 0)) (σ := [ext g (gslAS g d (giNatTy d) s)])
        (τ := [giNE g]) rfl (.argsEqCons (gseCongExt hg eA) (.argsEqNil .teleNil)))
  have hpS : GinT (tmSub g d (ginST d) p s)
      (TmS g (Examples.TT.sgTy g (gslAS g d (giNatTy d) s) (gslBL g d (giNatTy d) (giNatTy (giNE d)) s))) :=
    ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hp hs) (gslSgSub hg hd hN hNN hs)
  have e2 := Derivable.opCong (P := giPres) (Γ := []) (f := 41)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (B := TmS (v 0) (v 1))
    (σ := [g, gslAS g d (giNatTy d) s, gslBL g d (giNatTy d) (giNatTy (giNE d)) s, tmSub g d (ginST d) p s])
    (τ := [g, giNatTy g, giNatTy (giNE g), tmSub g d (ginST d) p s]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eA (.argsEqCons eB (.argsEqCons (.refl hpS) (.argsEqNil .teleNil)))))
  exact ginConvEq hg ((gslFstSub hg hd hN hNN hp hs).trans e2) eA

/-- **`(snd p)[σ] = snd (p[σ])` at `Σ ℕ ℕ`**, from `gslSndSub` with the annotations converted. -/
theorem gseSndSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hp : GinT p (TmS d (ginST d))) :
    GinE (tmSub g d (giNatTy d) (ginSnd d p) s) (ginSnd g (tmSub g d (ginST d) p s)) (TmS g (giNatTy g)) := by
  have hN := ginT_nat hd
  have hNN := ginT_nat (ginT_NE hd)
  have hA := ginT_tySub hg hd hN hs
  have hgA := ginT_ext hg hA
  have hl := gslT_lift hg hd hN hs
  have eA := ginNatSub hg hd hs
  have hfp := ginT_fstN hd hp
  -- the annotation of `snd p`: `ℕ = ℕ[⟨fst p⟩]` over `d`
  have eD : GinE (giNatTy d) (gslSndTyD d (giNatTy d) (giNatTy (giNE d)) p) (Ty d) :=
    .symm (ginNatSub hd (ginT_NE hd) (ginT_sgN hd hfp))
  have e1 : GinE (tmSub g d (giNatTy d) (ginSnd d p) s)
      (tmSub g d (gslSndTyD d (giNatTy d) (giNatTy (giNE d)) p) (ginSnd d p) s)
      (TmS g (tySub g d (giNatTy d) s)) :=
    Derivable.opCong (f := 12) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)])
      (B := TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4)))
      (σ := [g, d, giNatTy d, ginSnd d p, s]) (τ := [g, d, gslSndTyD d (giNatTy d) (giNatTy (giNE d)) p, ginSnd d p, s])
      rfl (.argsEqCons (.refl hg) (.argsEqCons (.refl hd) (.argsEqCons eD (.argsEqCons (.refl (ginT_sndN hd hp))
        (.argsEqCons (.refl hs) (.argsEqNil .teleNil))))))
  have eT : GinE (tySub g d (gslSndTyD d (giNatTy d) (giNatTy (giNE d)) p) s) (tySub g d (giNatTy d) s) (Ty g) :=
    gseCongTySub hg hd hs (.symm eD)
  have e2 := ginConvEq hg (gslSndSub hg hd hN hNN hp hs) eT
  -- the annotations of `snd (p[σ])`
  have eB : GinE (gslBL g d (giNatTy d) (giNatTy (giNE d)) s) (giNatTy (giNE g))
      (Ty (ext g (gslAS g d (giNatTy d) s))) :=
    (ginNatSub hgA (ginT_NE hd) hl).trans
      (Derivable.opCong (f := 73) (Δ := [Con]) (B := Ty (v 0)) (σ := [ext g (gslAS g d (giNatTy d) s)])
        (τ := [giNE g]) rfl (.argsEqCons (gseCongExt hg eA) (.argsEqNil .teleNil)))
  have hpS : GinT (tmSub g d (ginST d) p s)
      (TmS g (Examples.TT.sgTy g (gslAS g d (giNatTy d) s) (gslBL g d (giNatTy d) (giNatTy (giNE d)) s))) :=
    ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hp hs) (gslSgSub hg hd hN hNN hs)
  have hfS := ginT_fst hg hA (ginT_tySub hgA (ginT_NE hd) hNN hl) hpS
  have e3 := Derivable.opCong (P := giPres) (Γ := []) (f := 42)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2)
      (Examples.TT.sgS (v 0) (v 1) (Examples.TT.fstTm (v 0) (v 1) (v 2) (v 3)))))
    (σ := [g, gslAS g d (giNatTy d) s, gslBL g d (giNatTy d) (giNatTy (giNE d)) s, tmSub g d (ginST d) p s])
    (τ := [g, giNatTy g, giNatTy (giNE g), tmSub g d (ginST d) p s]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eA (.argsEqCons eB (.argsEqCons (.refl hpS) (.argsEqNil .teleNil)))))
  -- the sort of `e3`: `B[σ↑][⟨fst (p[σ])⟩] = ℕ[σ]`
  have eT3 : GinE (tySub g (ext g (gslAS g d (giNatTy d) s)) (gslBL g d (giNatTy d) (giNatTy (giNE d)) s)
        (Examples.TT.sgS g (gslAS g d (giNatTy d) s)
          (Examples.TT.fstTm g (gslAS g d (giNatTy d) s) (gslBL g d (giNatTy d) (giNatTy (giNE d)) s)
            (tmSub g d (ginST d) p s))))
      (tySub g d (giNatTy d) s) (Ty g) :=
    ((gseCongTySub hg hgA (ginT_sg hg hA hfS) (ginNatSub hgA (ginT_NE hd) hl)).trans
      (ginNatSub hg hgA (ginT_sg hg hA hfS))).trans eA.symm
  exact ginConvEq hg (e1.trans (e2.trans (ginConvEq hg e3 eT3))) eA

theorem gseQSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (ginST d))) :
    GinE (tmSub g d (ginST d) (ginStepI d p) s) (ginStepI g (tmSub g d (ginST d) p s)) (TmS g (ginST g)) := by
  have hf := ginT_fstN hd hp
  have hsn := ginT_sndN hd hp
  have hpS : GinT (tmSub g d (ginST d) p s) (TmS g (ginST g)) :=
    ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hp hs) (ginSTSub hg hd hs)
  have ef := gseFstSubST hg hd hs hp
  have es := gseSndSubST hg hd hs hp
  have eSucc := (ginSuccSub hg hd hsn hs).trans (ginCongSucc hg es)
  have ect := (gseS_prSubST hg hd hs (ginT_succ hd hsn) (ginT_zero hd)).trans
    (gseCongPr hg (gslT_subN hg hd hs (ginT_succ hd hsn)) eSucc (ginZeroSub hg hd hs))
  have ecf := (gseS_prSubST hg hd hs (ginT_pred hd hf) (ginT_succ hd hsn)).trans
    (gseCongPr hg (gslT_subN hg hd hs (ginT_pred hd hf))
      ((gslS_predSub hg hd hs hf).trans (gslCongPred hg (gslT_subN hg hd hs hf) ef)) eSucc)
  have eb := (gslS_isZeroSub hg hd hs hf).trans (gslCongIsZero hg (gslT_subN hg hd hs hf) ef)
  exact (gseS_ifSubST hg hd hs (ginT_prN hd (ginT_succ hd hsn) (ginT_zero hd))
      (ginT_prN hd (ginT_pred hd hf) (ginT_succ hd hsn)) (ginT_isZero hd hf)).trans
    (gseCongIfC ginST ginT_ST ginSTSub hg ect ecf eb (gslT_subB hg hd hs (ginT_isZero hd hf)))

/-- **`(step p)[σ] = step (p[σ])`**. -/
theorem gseStepSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hp : GinT p (TmS d (ginST d))) :
    GinE (tmSub g d (ginST d) (ginStepI d p) s) (ginStepI g (tmSub g d (ginST d) p s)) (TmS g (ginST g)) :=
  gseQSub hg hd hs hp

/-- **`(unpair n)[σ] = unpair (n[σ])`**. -/
theorem gseUnpairSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginST d) (ginUnpairI d n) s) (ginUnpairI g (tmSub g d (giNatTy d) n s)) (TmS g (ginST g)) := by
  have hns := gslT_subN hg hd hs hn
  have hUg := gseT_UH hg
  have hUd := gseT_UH hd
  have hl := gseT_LLS hg hd hs
  have ebase := (gseS_prSubST hg hd hs (ginT_zero hd) (ginT_zero hd)).trans
    (gseCongPr hg (gslT_subN hg hd hs (ginT_zero hd)) (ginZeroSub hg hd hs) (ginZeroSub hg hd hs))
  have hr : GinT (tmSub (ginUH g) (ginUH d) (ginST (ginUH d)) (ginUR d) (gseLLS g d s))
      (TmS (ginUH g) (ginST (ginUH g))) :=
    ginConv hUg (ginT_tmSub hUg hUd (ginT_ST hUd) (gseT_UR hd) hl) (ginSTSub hUg hUd hl)
  have estep := (gseStepSub hUg hUd hl (gseT_UR hd)).trans (gseCongStep hUg hr (gseS_rLiftST hg hd hs))
  exact (gseS_recSubST hg hd hs (gseT_pr00 hd) (ginT_stepI hUd (gseT_UR hd)) hn).trans
    (gslCongRec ginST ginT_ST ginSTSub hg ebase estep (.refl hns) hns)

/-- **`(x + y)[σ] = x[σ] + y[σ]`**. -/
theorem gseAddSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (hy : GinT y (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (giAddI d x y) s)
      (giAddI g (tmSub g d (giNatTy d) x s) (tmSub g d (giNatTy d) y s)) (TmS g (giNatTy g)) := by
  have hys := gslT_subN hg hd hs hy
  have estep := (ginSuccSub (gseT_EN hg) (gseT_EN hd) (gseT_rv hd) (gseT_LLN hg hd hs)).trans
    (ginCongSucc (gseT_EN hg) (gseS_rLiftN hg hd hs))
  exact (gseS_recSubN hg hd hs hx (gseT_addStep hd) hy).trans
    (gslCongRec giNatTy ginT_nat ginNatSub hg (.refl (gslT_subN hg hd hs hx)) estep (.refl hys) hys)

/-- **`(T n)[σ] = T (n[σ])`**. -/
theorem gseTriSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (gseTri d n) s) (gseTri g (tmSub g d (giNatTy d) n s)) (TmS g (giNatTy g)) := by
  have hns := gslT_subN hg hd hs hn
  have hEg := gseT_EN hg
  have hEd := gseT_EN hd
  have hl := gseT_LLN hg hd hs
  have estep := (ginSuccSub hEg hEd (ginT_add hEd (gseT_rv hd) (gseT_mv hd)) hl).trans
    (ginCongSucc hEg ((gseAddSub hEg hEd hl (gseT_rv hd) (gseT_mv hd)).trans
      (gseCongAdd hEg (gslT_subN hEg hEd hl (gseT_mv hd)) (gseS_rLiftN hg hd hs) (gseS_mLiftN hg hd hs))))
  exact (gseS_recSubN hg hd hs (ginT_zero hd) (gseT_triStep hd) hn).trans
    (gslCongRec giNatTy ginT_nat ginNatSub hg (ginZeroSub hg hd hs) estep (.refl hns) hns)

/-- **`⟨x, y⟩[σ] = ⟨x[σ], y[σ]⟩`**. -/
theorem gsePairSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (hy : GinT y (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (gsePair d x y) s)
      (gsePair g (tmSub g d (giNatTy d) x s) (tmSub g d (giNatTy d) y s)) (TmS g (giNatTy g)) := by
  have hxy := ginT_add hd hx hy
  exact (gseAddSub hg hd hs (gseT_tri hd hxy) hy).trans
    (gseCongAdd hg (gslT_subN hg hd hs hy)
      ((gseTriSub hg hd hs hxy).trans (gseCongTri hg (gslT_subN hg hd hs hxy) (gseAddSub hg hd hs hx hy)))
      (.refl (gslT_subN hg hd hs hy)))

theorem gsePQSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (giNatTy d))) (hy : GinT y (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (gsePQ d x y) s)
      (gsePQ g (tmSub g d (giNatTy d) x s) (tmSub g d (giNatTy d) y s)) (TmS g (giNatTy g)) := by
  have hQ := gseT_Q hd hx hy
  have hxs := gslT_subN hg hd hs hx
  have hQS : GinT (tmSub g d (ginST d) (gseQ d x y) s) (TmS g (ginST g)) :=
    ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hQ hs) (ginSTSub hg hd hs)
  have eQ : GinE (tmSub g d (ginST d) (gseQ d x y) s)
      (gseQ g (tmSub g d (giNatTy d) x s) (tmSub g d (giNatTy d) y s)) (TmS g (ginST g)) :=
    (gseQSub hg hd hs (ginT_prN hd hx hy)).trans
      (gseCongStep hg (ginConv hg (ginT_tmSub hg hd (ginT_ST hd) (ginT_prN hd hx hy) hs) (ginSTSub hg hd hs))
        (gseS_prSubST hg hd hs hx hy))
  exact (gsePairSub hg hd hs (ginT_fstN hd hQ) (ginT_sndN hd hQ)).trans
    (gseCongPair hg (gslT_subN hg hd hs (ginT_fstN hd hQ)) (gslT_subN hg hd hs (ginT_sndN hd hQ))
      ((gseFstSubST hg hd hs hQ).trans (gseCongFst hg eQ))
      ((gseSndSubST hg hd hs hQ).trans (gseCongSnd hg hQS eQ)))

theorem gsePUSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (hn : GinT n (TmS d (giNatTy d))) :
    GinE (tmSub g d (giNatTy d) (gsePU d n) s) (gsePU g (tmSub g d (giNatTy d) n s)) (TmS g (giNatTy g)) := by
  have hu := ginT_unpair hd hn
  have huS : GinT (tmSub g d (ginST d) (ginUnpairI d n) s) (TmS g (ginST g)) :=
    ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hu hs) (ginSTSub hg hd hs)
  have eu := gseUnpairSub hg hd hs hn
  exact (gsePairSub hg hd hs (ginT_fstN hd hu) (ginT_sndN hd hu)).trans
    (gseCongPair hg (gslT_subN hg hd hs (ginT_fstN hd hu)) (gslT_subN hg hd hs (ginT_sndN hd hu))
      ((gseFstSubST hg hd hs hu).trans (gseCongFst hg eu))
      ((gseSndSubST hg hd hs hu).trans (gseCongSnd hg huS eu)))

/-! ## Computation rules -/

theorem gseT_RPN (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) (hw : GinT w (TmS g (giNatTy g))) :
    GinT (gseRP g (giMotN g) n w) (Sub g (gseEN g)) :=
  ginT_pair hg (ginT_NE hg) (ginT_nat (ginT_NE hg)) (ginT_sgN hg hn)
    (ginConv hg hw (.symm (ginNatSub hg (ginT_NE hg) (ginT_sgN hg hn))))

theorem gseAddZ (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) :
    GinE (giAddI g x (giZero g)) x (TmS g (giNatTy g)) :=
  gseS_recZeroN hg hx (gseT_addStep hg)

/-- **`x + succ y = succ (x + y)`**. -/
theorem gseAddS (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinE (giAddI g x (giSucc g y)) (giSucc g (giAddI g x y)) (TmS g (giNatTy g)) := by
  have hxy := ginT_add hg hx hy
  exact (gseS_recSuccN hg hx (gseT_addStep hg) hy).trans
    ((ginSuccSub hg (gseT_EN hg) (gseT_rv hg) (gseT_RPN hg hy hxy)).trans
      (ginCongSucc hg (gseS_rPairN hg hy hxy)))

theorem gseTriZ (hg : GinT g Con) : GinE (gseTri g (giZero g)) (giZero g) (TmS g (giNatTy g)) :=
  gseS_recZeroN hg (ginT_zero hg) (gseT_triStep hg)

/-- **`T (succ n) = succ (T n + n)`**. -/
theorem gseTriS (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (gseTri g (giSucc g n)) (giSucc g (giAddI g (gseTri g n) n)) (TmS g (giNatTy g)) := by
  have ht := gseT_tri hg hn
  have hτ := gseT_RPN hg hn ht
  have hEN := gseT_EN hg
  exact (gseS_recSuccN hg (ginT_zero hg) (gseT_triStep hg) hn).trans
    ((ginSuccSub hg hEN (ginT_add hEN (gseT_rv hg) (gseT_mv hg)) hτ).trans
      (ginCongSucc hg ((gseAddSub hg hEN hτ (gseT_rv hg) (gseT_mv hg)).trans
        (gseCongAdd hg (gslT_subN hg hEN hτ (gseT_mv hg)) (gseS_rPairN hg hn ht) (gseS_mPairN hg hn ht)))))

theorem gseUnpairZ (hg : GinT g Con) :
    GinE (ginUnpairI g (giZero g)) (ginPr g (giZero g) (giZero g)) (TmS g (ginST g)) :=
  gseS_recZeroST hg (gseT_pr00 hg) (ginT_stepI (gseT_UH hg) (gseT_UR hg))

/-- **`unpair (succ n) = step (unpair n)`**, judgemental. -/
theorem gseUnpairS (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinE (ginUnpairI g (giSucc g n)) (ginStepI g (ginUnpairI g n)) (TmS g (ginST g)) := by
  have hu := ginT_unpair hg hn
  have hU := gseT_UH hg
  have hτ : GinT (gseRP g (ginST (giNE g)) n (ginUnpairI g n)) (Sub g (ginUH g)) :=
    ginT_pair hg (ginT_NE hg) (ginT_ST (ginT_NE hg)) (ginT_sgN hg hn)
      (ginConv hg hu (.symm (ginSTSub hg (ginT_NE hg) (ginT_sgN hg hn))))
  have hr : GinT (tmSub g (ginUH g) (ginST (ginUH g)) (ginUR g) (gseRP g (ginST (giNE g)) n (ginUnpairI g n)))
      (TmS g (ginST g)) :=
    ginConv hg (ginT_tmSub hg hU (ginT_ST hU) (gseT_UR hg) hτ) (ginSTSub hg hU hτ)
  exact (gseS_recSuccST hg (gseT_pr00 hg) (ginT_stepI hU (gseT_UR hg)) hn).trans
    ((gseStepSub hg hU hτ (gseT_UR hg)).trans (gseCongStep hg hr (gseS_rPairST hg hn hu)))

/-- **`step (0, y) = (succ y, 0)`**. -/
theorem gseStepZ (hg : GinT g Con) (hy : GinT y (TmS g (giNatTy g))) :
    GinE (gseQ g (giZero g) y) (ginPr g (giSucc g y) (giZero g)) (TmS g (ginST g)) := by
  have h0 := ginT_zero hg
  have hp := ginT_prN hg h0 hy
  have hf := ginT_fstN hg hp
  have hsn := ginT_sndN hg hp
  have hct := ginT_prN hg (ginT_succ hg hsn) h0
  have hcf := ginT_prN hg (ginT_pred hg hf) (ginT_succ hg hsn)
  have eb := (gslCongIsZero hg hf (gseS_fstPrST hg h0 hy)).trans (gslS_isZeroZero hg)
  exact (gseCongIfC ginST ginT_ST ginSTSub hg (.refl hct) (.refl hcf) eb (ginT_isZero hg hf)).trans
    ((gseS_ifTrueST hg hct hcf).trans
      (gseCongPr hg (ginT_succ hg hsn) (ginCongSucc hg (gseS_sndPrST hg h0 hy)) (.refl h0)))

/-- **`step (succ x, y) = (x, succ y)`**. -/
theorem gseStepS (hg : GinT g Con) (hx : GinT x (TmS g (giNatTy g))) (hy : GinT y (TmS g (giNatTy g))) :
    GinE (gseQ g (giSucc g x) y) (ginPr g x (giSucc g y)) (TmS g (ginST g)) := by
  have hsx := ginT_succ hg hx
  have hp := ginT_prN hg hsx hy
  have hf := ginT_fstN hg hp
  have hsn := ginT_sndN hg hp
  have hct := ginT_prN hg (ginT_succ hg hsn) (ginT_zero hg)
  have hcf := ginT_prN hg (ginT_pred hg hf) (ginT_succ hg hsn)
  have eb := (gslCongIsZero hg hf (gseS_fstPrST hg hsx hy)).trans (gslS_isZeroSucc hg hx)
  exact (gseCongIfC ginST ginT_ST ginSTSub hg (.refl hct) (.refl hcf) eb (ginT_isZero hg hf)).trans
    ((gseS_ifFalseST hg hct hcf).trans
      (gseCongPr hg (ginT_pred hg hf)
        ((gslCongPred hg hf (gseS_fstPrST hg hsx hy)).trans (gslS_predSucc hg hx))
        (ginCongSucc hg (gseS_sndPrST hg hsx hy))))

/-! ## Transport with the variable on the left, and `ap succ` -/

/-- The motive `Id ℕ (t[p]) (c[p][p])` and transport in `y ↦ Id ℕ (t y) c`. -/
def gseJCL (X A x c t : Tm) : Tm :=
  giIdTy (giJE X A x) (giNatTy (giJE X A x)) (gseJW X A x t) (gseJW X A x (gseWkN X A c))
def gseTrL (X A x c t d y e : Tm) : Tm := giJ X A x (gseJCL X A x c t) d y e

theorem gseJCL_at (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (giNatTy X))) (ht : GinT t (TmS (ext X A) (giNatTy (ext X A))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinE (giJTy X A x (gseJCL X A x c t) y e) (giIdTy X (giNatTy X) (gseAtN X A t y) c) (Ty X) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  exact (ginS_idSubN hX (ginT_ext hXA hI) (gseT_JS hX hA hx hy he) (gseT_wkN hXA hI ht)
      (gseT_wkN hXA hI (gseT_wkN hX hA hc))).trans
    (ginCongId hX (ginT_nat hX) (gseS_jBodyN hX hA hx ht hy he) (gseS_jConstN hX hA hx hc hy he))

/-- **Transport in `y ↦ Id ℕ (t y) c`**: from `d : Id ℕ (t x) c` and `e : Id A x y`, `Id ℕ (t y) c`. -/
theorem gseT_trL (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (giNatTy X))) (ht : GinT t (TmS (ext X A) (giNatTy (ext X A))))
    (hd : GinT d (TmS X (giIdTy X (giNatTy X) (gseAtN X A t x) c)))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinT (gseTrL X A x c t d y e) (TmS X (giIdTy X (giNatTy X) (gseAtN X A t y) c)) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  have hJ := ginT_ext hXA hI
  have hC : GinT (gseJCL X A x c t) (Ty (giJE X A x)) :=
    ginT_id hJ (ginT_nat hJ) (gseT_wkN hXA hI ht) (gseT_wkN hXA hI (gseT_wkN hX hA hc))
  exact ginConv hX
    (ginT_J hX hA hx hC (ginConv hX hd (.symm (gseJCL_at hX hA hx hc ht hx (ginT_refl hX hA hx)))) hy he)
    (gseJCL_at hX hA hx hc ht hy he)

/-- `ap succ e : Id ℕ (succ a) (succ b)` for `e : Id ℕ a b`. -/
def gseApS (X a b e : Tm) : Tm :=
  gseTrN X (giNatTy X) a (gseAtN X (giNatTy X) (gseSq X) a) (gseSq X)
    (giRefl X (giNatTy X) (gseAtN X (giNatTy X) (gseSq X) a)) b e

theorem gseT_apS (hX : GinT X Con) (ha : GinT x (TmS X (giNatTy X))) (hb : GinT y (TmS X (giNatTy X)))
    (he : GinT e (TmS X (gseIdN X x y))) :
    GinT (gseApS X x y e) (TmS X (gseIdN X (giSucc X x) (giSucc X y))) := by
  have hsq := gseT_sq hX
  have hc := gseT_atN hX (ginT_nat hX) hsq ha
  exact ginConv hX (gseT_trN hX (ginT_nat hX) ha hc hsq (ginT_refl hX (ginT_nat hX) hc) hb he)
    (ginCongId hX (ginT_nat hX) (gseAtSucc hX ha) (gseAtSucc hX hb))

end

/-! ## `0 + n = n` and `succ x + n = succ (x + n)`, inside the theory -/

/-- `Id ℕ (0 + n) n`. -/
def gseAZF (g n : Tm) : Tm := gseIdN g (giAddI g (giZero g) n) n
/-- `Id ℕ (succ x + n) (succ (x + n))`. -/
def gseASF (g x n : Tm) : Tm := gseIdN g (giAddI g (giSucc g x) n) (giSucc g (giAddI g x n))

section
variable {g d s x y n G Y : Tm}

theorem gseAZF_fam : GseFam gseAZF where
  ty := fun hg hn => gseIdN_fam.ty hg (ginT_add hg (ginT_zero hg) hn) hn
  sub := fun hg hd hs hn => (gseIdN_fam.sub hg hd hs (ginT_add hd (ginT_zero hd) hn) hn).trans
    (gseIdN_fam.cong hg (gslT_subN hg hd hs (ginT_add hd (ginT_zero hd) hn)) (gslT_subN hg hd hs hn)
      ((gseAddSub hg hd hs (ginT_zero hd) hn).trans
        (gseCongAdd hg (gslT_subN hg hd hs hn) (ginZeroSub hg hd hs) (.refl (gslT_subN hg hd hs hn))))
      (.refl (gslT_subN hg hd hs hn)))
  cong := fun hg hn e => gseIdN_fam.cong hg (ginT_add hg (ginT_zero hg) hn) hn
    (gseCongAdd hg hn (.refl (ginT_zero hg)) e) e

theorem gseASF_fam : GseFam2 gseASF where
  ty := fun hg hx hn => gseIdN_fam.ty hg (ginT_add hg (ginT_succ hg hx) hn) (ginT_succ hg (ginT_add hg hx hn))
  sub := fun hg hd hs hx hn => by
    have hxs := gslT_subN hg hd hs hx
    have hns := gslT_subN hg hd hs hn
    exact (gseIdN_fam.sub hg hd hs (ginT_add hd (ginT_succ hd hx) hn) (ginT_succ hd (ginT_add hd hx hn))).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs (ginT_add hd (ginT_succ hd hx) hn))
        (gslT_subN hg hd hs (ginT_succ hd (ginT_add hd hx hn)))
        ((gseAddSub hg hd hs (ginT_succ hd hx) hn).trans (gseCongAdd hg hns (ginSuccSub hg hd hx hs) (.refl hns)))
        ((ginSuccSub hg hd (ginT_add hd hx hn) hs).trans (ginCongSucc hg (gseAddSub hg hd hs hx hn))))
  cong := fun hg hx hn ex en => gseIdN_fam.cong hg (ginT_add hg (ginT_succ hg hx) hn)
    (ginT_succ hg (ginT_add hg hx hn)) (gseCongAdd hg hn (ginCongSucc hg ex) en)
    (ginCongSucc hg (gseCongAdd hg hn ex en))

/-- The proof of `0 + n = n`: `natrec (Id ℕ (0 + q) q) (refl 0) (ap succ h) n`. -/
def gseAZRec (G n : Tm) : Tm :=
  giRec G (gseM gseAZF G) (giRefl G (giNatTy G) (giZero G))
    (gseApS (gseE gseAZF G) (giAddI (gseE gseAZF G) (giZero (gseE gseAZF G)) (gsePV gseAZF G))
      (gsePV gseAZF G) (qS (giNE G) (gseM gseAZF G))) n

/-- **`0 + n = n`, inside the theory**, over any context. -/
theorem gseAZ_rec (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gseAZRec G n) (TmS G (gseAZF G n)) := by
  have h0 := ginT_zero hG
  have hz : GinT (giRefl G (giNatTy G) (giZero G)) (TmS G (gseAZF G (giZero G))) :=
    ginConv hG (ginT_refl hG (ginT_nat hG) h0)
      (.symm (gseIdN_fam.cong hG (ginT_add hG h0 h0) h0 (gseAddZ hG h0) (.refl h0)))
  have hE := gseT_E gseAZF_fam hG
  have hm := gseT_PV gseAZF_fam hG
  have h0E := ginT_zero hE
  have hap := gseT_apS hE (ginT_add hE h0E hm) hm (gseInd_hyp gseAZF_fam hG)
  have hs := ginConv hE hap
    (.symm (gseIdN_fam.cong hE (ginT_add hE h0E (ginT_succ hE hm)) (ginT_succ hE hm) (gseAddS hE h0E hm)
      (.refl (ginT_succ hE hm))))
  exact gseInd gseAZF_fam hG hz hs hn

/-- The proof of `succ x + n = succ (x + n)`: `natrec … (refl (succ x)) (ap succ h) n`. -/
def gseASRec (Y x n : Tm) : Tm :=
  giRec Y (gseMP gseASF Y x) (giRefl Y (giNatTy Y) (giSucc Y x))
    (gseApS (gseEP gseASF Y x) (giAddI (gseEP gseASF Y x) (giSucc (gseEP gseASF Y x) (gseXW gseASF Y x))
        (gsePVP gseASF Y x))
      (giSucc (gseEP gseASF Y x) (giAddI (gseEP gseASF Y x) (gseXW gseASF Y x) (gsePVP gseASF Y x)))
      (qS (giNE Y) (gseMP gseASF Y x))) n

/-- **`succ x + n = succ (x + n)`, inside the theory**, over any context. -/
theorem gseAS_rec (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) (hn : GinT n (TmS Y (giNatTy Y))) :
    GinT (gseASRec Y x n) (TmS Y (gseASF Y x n)) := by
  have h0 := ginT_zero hY
  have hsx := ginT_succ hY hx
  have hz : GinT (giRefl Y (giNatTy Y) (giSucc Y x)) (TmS Y (gseASF Y x (giZero Y))) :=
    ginConv hY (ginT_refl hY (ginT_nat hY) hsx)
      (.symm (gseIdN_fam.cong hY (ginT_add hY hsx h0) (ginT_succ hY (ginT_add hY hx h0)) (gseAddZ hY hsx)
        (ginCongSucc hY (gseAddZ hY hx))))
  have hE := gseT_EP gseASF_fam hY hx
  have hxw := gseT_XW gseASF_fam hY hx
  have hm := gseT_PVP gseASF_fam hY hx
  have hsxw := ginT_succ hE hxw
  have hap := gseT_apS hE (ginT_add hE hsxw hm) (ginT_succ hE (ginT_add hE hxw hm)) (gseIndP_hyp gseASF_fam hY hx)
  have hs := ginConv hE hap
    (.symm (gseIdN_fam.cong hE (ginT_add hE hsxw (ginT_succ hE hm)) (ginT_succ hE (ginT_add hE hxw (ginT_succ hE hm)))
      (gseAddS hE hsxw hm) (ginCongSucc hE (gseAddS hE hxw hm))))
  exact gseIndP gseASF_fam hY hx hz hs hn

end

/-! ## `⟨step (x, y)⟩ = succ ⟨x, y⟩`, inside the theory -/

/-- `Id ℕ ⟨step (x, y)⟩ (succ ⟨x, y⟩)`, as a family in `y` (first) and `x` (second). -/
def gseLF (g y x : Tm) : Tm := gseIdN g (gsePQ g x y) (giSucc g (gsePair g x y))

/-- `succ (T q + y[p]) : ℕ` over `X.ℕ`, the function transported along. -/
def gseTB (X y : Tm) : Tm :=
  giSucc (giNE X) (giAddI (giNE X) (gseTri (giNE X) (qS X (giNatTy X))) (gseWN X y))

section
variable {g d s x y n Y X : Tm}

theorem gseLF_fam : GseFam2 gseLF where
  ty := fun hg hy hx => gseIdN_fam.ty hg (gseT_PQ hg hx hy) (ginT_succ hg (gseT_pair hg hx hy))
  sub := fun hg hd hs hy hx =>
    (gseIdN_fam.sub hg hd hs (gseT_PQ hd hx hy) (ginT_succ hd (gseT_pair hd hx hy))).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs (gseT_PQ hd hx hy))
        (gslT_subN hg hd hs (ginT_succ hd (gseT_pair hd hx hy))) (gsePQSub hg hd hs hx hy)
        ((ginSuccSub hg hd (gseT_pair hd hx hy) hs).trans (ginCongSucc hg (gsePairSub hg hd hs hx hy))))
  cong := fun hg hy hx ey ex => gseIdN_fam.cong hg (gseT_PQ hg hx hy) (ginT_succ hg (gseT_pair hg hx hy))
    (gseCongPQ hg hx hy ex ey) (ginCongSucc hg (gseCongPair hg hx hy ex ey))

theorem gseT_TB (hX : GinT X Con) (hy : GinT y (TmS X (giNatTy X))) :
    GinT (gseTB X y) (TmS (giNE X) (giNatTy (giNE X))) :=
  ginT_succ (ginT_NE hX) (ginT_add (ginT_NE hX) (gseT_tri (ginT_NE hX) (ginT_qN hX)) (gseT_WN hX hy))

/-- `(succ (T q + y[p]))[⟨u⟩] = succ (T u + y)`. -/
theorem gseTBAt (hX : GinT X Con) (hy : GinT y (TmS X (giNatTy X))) (hu : GinT n (TmS X (giNatTy X))) :
    GinE (gseAtN X (giNatTy X) (gseTB X y) n) (giSucc X (giAddI X (gseTri X n) y)) (TmS X (giNatTy X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  have hq := ginT_qN hX
  have hwy := gseT_WN hX hy
  exact (ginSuccSub hX hXN (ginT_add hXN (gseT_tri hXN hq) hwy) hσ).trans
    (ginCongSucc hX ((gseAddSub hX hXN hσ (gseT_tri hXN hq) hwy).trans
      (gseCongAdd hX (gslT_subN hX hXN hσ hwy)
        ((gseTriSub hX hXN hσ hq).trans (gseCongTri hX (gslT_subN hX hXN hσ hq) (ginS_qN hX hu)))
        (gseS_wkSgN hX (ginT_nat hX) hy hu))))

/-- The case `x = 0`: transport along `0 + y = y`. -/
def gseLZ (Y y : Tm) : Tm :=
  gseTrL Y (giNatTy Y) (giAddI Y (giZero Y) y) (gseAtN Y (giNatTy Y) (gseTB Y y) (giAddI Y (giZero Y) y)) (gseTB Y y)
    (giRefl Y (giNatTy Y) (gseAtN Y (giNatTy Y) (gseTB Y y) (giAddI Y (giZero Y) y))) y (gseAZRec Y y)

/-- The case `x = succ m`: transport along `succ m + y = succ (m + y)`. -/
def gseLS (E y m : Tm) : Tm :=
  gseTrL E (giNatTy E) (giAddI E (giSucc E m) y)
    (gseAtN E (giNatTy E) (gseTB E y) (giAddI E (giSucc E m) y)) (gseTB E y)
    (giRefl E (giNatTy E) (gseAtN E (giNatTy E) (gseTB E y) (giAddI E (giSucc E m) y)))
    (giSucc E (giAddI E m y)) (gseASRec E m y)

/-- **The proof** `natrec … (case 0) (case succ) x` with `y` as a parameter. -/
def gseLRec (Y y x : Tm) : Tm :=
  giRec Y (gseMP gseLF Y y) (gseLZ Y y)
    (gseLS (gseEP gseLF Y y) (gseXW gseLF Y y) (gsePVP gseLF Y y)) x

/-- **`⟨step (x, y)⟩ = succ ⟨x, y⟩`, inside the theory**, over any context. -/
theorem gseL_rec (hY : GinT Y Con) (hy : GinT y (TmS Y (giNatTy Y))) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (gseLRec Y y x) (TmS Y (gseLF Y y x)) := by
  -- the case `x = 0`
  have h0 := ginT_zero hY
  have h0y := ginT_add hY h0 hy
  have hTB := gseT_TB hY hy
  have hc := gseT_atN hY (ginT_nat hY) hTB h0y
  have hz0 := gseT_trL hY (ginT_nat hY) h0y hc hTB (ginT_refl hY (ginT_nat hY) hc) hy (gseAZ_rec hY hy)
  -- `⟨step (0, y)⟩ = succ (T y + y)`
  have hQ := gseT_Q hY h0 hy
  have eQ := gseStepZ hY hy
  have hsy := ginT_succ hY hy
  have ePQ : GinE (gsePQ Y (giZero Y) y) (giSucc Y (giAddI Y (gseTri Y y) y)) (TmS Y (giNatTy Y)) :=
    (gseCongPair hY (ginT_fstN hY hQ) (ginT_sndN hY hQ)
      ((gseCongFst hY eQ).trans (gseS_fstPrST hY hsy h0))
      ((gseCongSnd hY hQ eQ).trans (gseS_sndPrST hY hsy h0))).trans
    ((gseAddZ hY (gseT_tri hY (ginT_add hY hsy h0))).trans
      ((gseCongTri hY (ginT_add hY hsy h0) (gseAddZ hY hsy)).trans (gseTriS hY hy)))
  have hz : GinT (gseLZ Y y) (TmS Y (gseLF Y y (giZero Y))) :=
    ginConv hY hz0
      (ginCongId hY (ginT_nat hY) ((gseTBAt hY hy hy).trans ePQ.symm)
        (gseTBAt hY hy h0y))
  -- the case `x = succ m`
  have hE := gseT_EP gseLF_fam hY hy
  have hyw := gseT_XW gseLF_fam hY hy
  have hm := gseT_PVP gseLF_fam hY hy
  have hsm := ginT_succ hE hm
  have hsmy := ginT_add hE hsm hyw
  have hTBE := gseT_TB hE hyw
  have hcE := gseT_atN hE (ginT_nat hE) hTBE hsmy
  have hs0 := gseT_trL hE (ginT_nat hE) hsmy hcE hTBE (ginT_refl hE (ginT_nat hE) hcE)
    (ginT_succ hE (ginT_add hE hm hyw)) (gseAS_rec hE hm hyw)
  -- `⟨step (succ m, y)⟩ = succ (T (m + y) + (m + y)) + y` computed two ways
  have hQE := gseT_Q hE hsm hyw
  have eQE := gseStepS hE hm hyw
  have hsyw := ginT_succ hE hyw
  have hmy := ginT_add hE hm hyw
  have hmsy := ginT_add hE hm hsyw
  have ePQE : GinE (gsePQ (gseEP gseLF Y y) (giSucc (gseEP gseLF Y y) (gsePVP gseLF Y y)) (gseXW gseLF Y y))
      (giSucc (gseEP gseLF Y y) (giAddI (gseEP gseLF Y y) (gseTri (gseEP gseLF Y y) (giSucc (gseEP gseLF Y y)
        (giAddI (gseEP gseLF Y y) (gsePVP gseLF Y y) (gseXW gseLF Y y)))) (gseXW gseLF Y y)))
      (TmS (gseEP gseLF Y y) (giNatTy (gseEP gseLF Y y))) :=
    (gseCongPair hE (ginT_fstN hE hQE) (ginT_sndN hE hQE)
      ((gseCongFst hE eQE).trans (gseS_fstPrST hE hm hsyw))
      ((gseCongSnd hE hQE eQE).trans (gseS_sndPrST hE hm hsyw))).trans
    ((gseAddS hE (gseT_tri hE hmsy) hyw).trans
      (ginCongSucc hE (gseCongAdd hE hyw (gseCongTri hE hmsy (gseAddS hE hm hyw)) (.refl hyw))))
  have hs : GinT (gseLS (gseEP gseLF Y y) (gseXW gseLF Y y) (gsePVP gseLF Y y))
      (TmS (gseEP gseLF Y y) (gseLF (gseEP gseLF Y y) (gseXW gseLF Y y) (giSucc (gseEP gseLF Y y) (gsePVP gseLF Y y)))) :=
    ginConv hE hs0
      (ginCongId hE (ginT_nat hE) ((gseTBAt hE hyw (ginT_succ hE hmy)).trans ePQE.symm)
        (gseTBAt hE hyw hsmy))
  exact gseIndP gseLF_fam hY hy hz hs hx

end

/-! ## Pairing inverts unpairing, inside the theory -/

/-- `Id ℕ ⟨fst (unpair n), snd (unpair n)⟩ n`. -/
def gsePUF (g n : Tm) : Tm := gseIdN g (gsePU g n) n

/-- The step: `trans (L (fst u) (snd u)) (ap succ h)` in `G.ℕ.M`, with `u = unpair m`. -/
def gsePUStep (E m h : Tm) : Tm :=
  gseTrnN E (gsePQ E (ginFst E (ginUnpairI E m)) (ginSnd E (ginUnpairI E m))) (giSucc E (gsePU E m)) (giSucc E m)
    (gseLRec E (ginSnd E (ginUnpairI E m)) (ginFst E (ginUnpairI E m))) (gseApS E (gsePU E m) m h)

/-- **The proof term** `λ n. natrec (Id ℕ ⟨unpair q⟩ q) (refl 0) (trans (L …) (ap succ h)) n`. -/
def gsePURec (G n : Tm) : Tm :=
  giRec G (gseM gsePUF G) (giRefl G (giNatTy G) (giZero G))
    (gsePUStep (gseE gsePUF G) (gsePV gsePUF G) (qS (giNE G) (gseM gsePUF G))) n
def gsePUPf (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gsePUF (giNE G) (qS G (giNatTy G))) (gsePURec (giNE G) (qS G (giNatTy G)))
def gsePUTy (G : Tm) : Tm := Examples.TT.piTy G (giNatTy G) (gsePUF (giNE G) (qS G (giNatTy G)))

section
variable {g d s n G : Tm}

theorem gsePUF_fam : GseFam gsePUF where
  ty := fun hg hn => gseIdN_fam.ty hg (gseT_PU hg hn) hn
  sub := fun hg hd hs hn => (gseIdN_fam.sub hg hd hs (gseT_PU hd hn) hn).trans
    (gseIdN_fam.cong hg (gslT_subN hg hd hs (gseT_PU hd hn)) (gslT_subN hg hd hs hn) (gsePUSub hg hd hs hn)
      (.refl (gslT_subN hg hd hs hn)))
  cong := fun hg hn e => by
    have hu := ginT_unpair hg hn
    have eu := gseCongUnpair hg hn e
    exact gseIdN_fam.cong hg (gseT_PU hg hn) hn
      (gseCongPair hg (ginT_fstN hg hu) (ginT_sndN hg hu) (gseCongFst hg eu) (gseCongSnd hg hu eu)) e

/-- **Pairing inverts unpairing, over any context**: `Γ ⊢ natrec … n : Id ℕ ⟨unpair n⟩ n`. -/
theorem gsePU_rec (hG : GinT G Con) (hn : GinT n (TmS G (giNatTy G))) :
    GinT (gsePURec G n) (TmS G (gsePUF G n)) := by
  -- the base: `⟨unpair 0⟩ = ⟨0, 0⟩ = T (0 + 0) + 0 = 0`
  have h0 := ginT_zero hG
  have hu0 := ginT_unpair hG h0
  have eu0 := gseUnpairZ hG
  have e00 : GinE (gsePU G (giZero G)) (giZero G) (TmS G (giNatTy G)) :=
    (gseCongPair hG (ginT_fstN hG hu0) (ginT_sndN hG hu0)
      ((gseCongFst hG eu0).trans (gseS_fstPrST hG h0 h0))
      ((gseCongSnd hG hu0 eu0).trans (gseS_sndPrST hG h0 h0))).trans
    ((gseAddZ hG (gseT_tri hG (ginT_add hG h0 h0))).trans
      ((gseCongTri hG (ginT_add hG h0 h0) (gseAddZ hG h0)).trans (gseTriZ hG)))
  have hz : GinT (giRefl G (giNatTy G) (giZero G)) (TmS G (gsePUF G (giZero G))) :=
    ginConv hG (ginT_refl hG (ginT_nat hG) h0) (.symm (gseIdN_fam.cong hG (gseT_PU hG h0) h0 e00 (.refl h0)))
  -- the step
  have hE := gseT_E gsePUF_fam hG
  have hm := gseT_PV gsePUF_fam hG
  have hh := gseInd_hyp gsePUF_fam hG
  have hu := ginT_unpair hE hm
  have hfu := ginT_fstN hE hu
  have hsu := ginT_sndN hE hu
  have hL := gseL_rec hE hsu hfu
  have hap := gseT_apS hE (gseT_PU hE hm) hm hh
  have htr := gseT_trnN hE (gseT_PQ hE hfu hsu) (ginT_succ hE (gseT_PU hE hm)) (ginT_succ hE hm) hL hap
  -- `⟨unpair (succ m)⟩ = ⟨step (fst u, snd u)⟩`
  have eη := gslSgEta hE (ginT_nat hE) (ginT_nat (ginT_NE hE)) hu
  have eS : GinE (ginUnpairI (gseE gsePUF G) (giSucc (gseE gsePUF G) (gsePV gsePUF G)))
      (gseQ (gseE gsePUF G) (ginFst (gseE gsePUF G) (ginUnpairI (gseE gsePUF G) (gsePV gsePUF G)))
        (ginSnd (gseE gsePUF G) (ginUnpairI (gseE gsePUF G) (gsePV gsePUF G))))
      (TmS (gseE gsePUF G) (ginST (gseE gsePUF G))) :=
    (gseUnpairS hE hm).trans (gseCongStep hE hu eη)
  have husm := ginT_unpair hE (ginT_succ hE hm)
  have ePU : GinE (gsePU (gseE gsePUF G) (giSucc (gseE gsePUF G) (gsePV gsePUF G)))
      (gsePQ (gseE gsePUF G) (ginFst (gseE gsePUF G) (ginUnpairI (gseE gsePUF G) (gsePV gsePUF G)))
        (ginSnd (gseE gsePUF G) (ginUnpairI (gseE gsePUF G) (gsePV gsePUF G))))
      (TmS (gseE gsePUF G) (giNatTy (gseE gsePUF G))) :=
    gseCongPair hE (ginT_fstN hE husm) (ginT_sndN hE husm) (gseCongFst hE eS) (gseCongSnd hE husm eS)
  have hs : GinT (gsePUStep (gseE gsePUF G) (gsePV gsePUF G) (qS (giNE G) (gseM gsePUF G)))
      (TmS (gseE gsePUF G) (gsePUF (gseE gsePUF G) (giSucc (gseE gsePUF G) (gsePV gsePUF G)))) :=
    ginConv hE htr (.symm (gseIdN_fam.cong hE (gseT_PU hE (ginT_succ hE hm)) (ginT_succ hE hm) ePU
      (.refl (ginT_succ hE hm))))
  exact gseInd gsePUF_fam hG hz hs hn

theorem gsePUPf_typedG (hG : GinT G Con) : GinT (gsePUPf G) (TmS G (gsePUTy G)) :=
  ginT_lam hG (ginT_nat hG) (gsePUF_fam.ty (ginT_NE hG) (ginT_qN hG)) (gsePU_rec (ginT_NE hG) (ginT_qN hG))

end

/-- **Pairing inverts unpairing, inside the theory**:
`◇ ⊢ λ n. natrec … : Π (n : ℕ). Id ℕ ⟨fst (unpair n), snd (unpair n)⟩ n`. -/
theorem gsePU_typed : GinT (gsePUPf Examples.TT.emp) (TmS Examples.TT.emp (gsePUTy Examples.TT.emp)) :=
  gsePUPf_typedG ginT_emp

/-- The type, spelled out: the unpairing is the one of `ginUnpairF`'s body. -/
theorem gsePUTy_eq : gsePUTy Examples.TT.emp =
    Examples.TT.piTy Examples.TT.emp giN0
      (giIdTy giG1 giN1 (gsePair giG1 (ginFst giG1 (ginUnpairI giG1 giV1)) (ginSnd giG1 (ginUnpairI giG1 giV1)))
        giV1) := rfl

theorem gsePU_check :
    ∃ d, check giPres (.tm [] (gsePUPf Examples.TT.emp) (TmS Examples.TT.emp (gsePUTy Examples.TT.emp))) d = true :=
  check_complete gsePU_typed

end Gat
end TreeCalculus
