/-
# Decoding inside the theory: unpairing inverts pairing

`GatSelfEqPair` proved inside `giPres` that pairing inverts the unpairing of
`GatSelfCheckSyn` (`⟨unpair n⟩ = n`). Here is the other direction, the one that
makes `nth` and `drop` correct on coded lists: for Cantor's pairing written in
the theory, `⟨a, b⟩ = T (a + b) + b` (`gsePair`), and the unpairing
`unpair n = natrec (Σ ℕ ℕ) (0, 0) step n`,

  **`◇ ⊢ λ a b. … : Π (a b : ℕ). Id (Σ ℕ ℕ) (unpair ⟨a, b⟩) (a, b)`** (`gsiUP_typed`)

and its two projections, `Id ℕ (fst (unpair ⟨a, b⟩)) a` and
`Id ℕ (snd (unpair ⟨a, b⟩)) b` (`gsiUPFst_typed`, `gsiUPSnd_typed`).

No internal order or subtraction is needed: the induction along a diagonal
carries the position on it as a hypothesis `Id ℕ m (x + k)` instead of the
difference `m ∸ k`. Two inductions, each a `natrec` into a family of types:

* **along the diagonal `m`** (`gsiT_LRec`), given `h : Id (Σ ℕ ℕ) (unpair (T m)) (m, 0)`,
  by induction on `k`:
  `L m h k : Π (x : ℕ). Id ℕ m (x + k) → Id (Σ ℕ ℕ) (unpair (T m + k)) (x, k)`.
  At `k = 0` the hypothesis is `Id ℕ m x` (as `x + 0` computes to `x`) and
  `h` is transported along it in the first component (`gsiT_trPr`). At
  `succ k`, from `Id ℕ m (x + succ k)` and `succ x + k = succ (x + k)`
  (`gseAS_rec`), the induction hypothesis at `succ x` gives
  `Id (Σ ℕ ℕ) (unpair (T m + k)) (succ x, k)`, and `ap step` (`gsiT_apStep`)
  gives the claim, since `unpair (T m + succ k)` computes to
  `step (unpair (T m + k))` and `step (succ x, k)` to `(x, succ k)`;
* **over the diagonals** (`gsiT_ARec`): `A m : Id (Σ ℕ ℕ) (unpair (T m)) (m, 0)`
  by induction on `m`: `unpair (T 0)` computes to `(0, 0)`; at `succ m`,
  `L m (A m) m 0` with `Id ℕ m (0 + m)` (`gseAZ_rec`, symmetric) gives
  `Id (Σ ℕ ℕ) (unpair (T m + m)) (0, m)`, and `ap step` gives
  `unpair (T (succ m)) = step (unpair (T m + m)) = step (0, m) = (succ m, 0)`.

Then `L (a + b) (A (a + b)) b a (refl (a + b))` is the theorem: its type is
`Id (Σ ℕ ℕ) (unpair (T (a + b) + b)) (a, b)`, and `T (a + b) + b` is `⟨a, b⟩`
(`gsiT_UPBody`).

* `gsiHypF`, `gsiUTk`, `gsiConF`, `gsiF3`, `gsiLf`, `gsiAF`, `gsiUPF`, `gsiUPFstF`, `gsiUPSndF`
                                  the families, natural (`…_fam`)
* `gsiLBase`, `gsiLStep`, `gsiLZ`, `gsiLS`, `gsiLRec`, **`gsiT_LRec`**   along a diagonal
* `gsiAStep`, `gsiARec`, **`gsiT_ARec`**   over the diagonals
* `gsiUPBody`, **`gsiT_UPBody`**, `gsiUPFstBody`, `gsiUPSndBody`, `gsiT_UPFstBody`,
  `gsiT_UPSndBody`                over any context, for all terms `a b : ℕ`
* **`gsiUP_typed`**, **`gsiUPFst_typed`**, **`gsiUPSnd_typed`**, `gsiUPTy_eq`, `gsiUP_check`
                                  the closed theorems

Not proved here. That the internal pairing `gsePair` denotes `ginPair` in the
set model (it is the same recursion, `T (s + 1) = T s + s + 1`, but the
evaluation is not stated); injectivity of the pairing as an internal theorem
(it follows from this one by `ap`, not written out). Statements are about the
terms `unpair` and `gsePair` applied to terms, not about the closed function
`ginUnpairF` applied (that needs β and the substitution law of `unpair`, which
`GatSelfEqPair` provides, under binders).
-/
import TreeCalculus.GatSelfDecLib

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-! ## The families -/

/-- `Id ℕ m (x + k)`, the position on the diagonal `m`. -/
def gsiHypF (g m k x : Tm) : Tm := gseIdN g m (giAddI g x k)
/-- `unpair (T m + k)`. -/
def gsiUTk (g m k : Tm) : Tm := ginUnpairI g (giAddI g (gseTri g m) k)
/-- `Id (Σ ℕ ℕ) (unpair (T m + k)) (x, k)`. -/
def gsiConF (g m k x : Tm) : Tm := gsiIdS g (gsiUTk g m k) (ginPr g x k)
/-- `Id ℕ m (x + k) → Id (Σ ℕ ℕ) (unpair (T m + k)) (x, k)`. -/
abbrev gsiF3 : Tm → Tm → Tm → Tm → Tm := gsiArrF3 gsiHypF gsiConF
/-- **The motive along a diagonal**: `Π (x : ℕ). Id ℕ m (x + k) → Id (Σ ℕ ℕ) (unpair (T m + k)) (x, k)`. -/
abbrev gsiLf : Tm → Tm → Tm → Tm := gsiPi3 gsiF3
/-- **The motive over the diagonals**: `Id (Σ ℕ ℕ) (unpair (T m)) (m, 0)`. -/
def gsiAF (g m : Tm) : Tm := gsiIdS g (ginUnpairI g (gseTri g m)) (ginPr g m (giZero g))
/-- **The statement**: `Id (Σ ℕ ℕ) (unpair ⟨a, b⟩) (a, b)`, and its projections. -/
def gsiUPF (g a b : Tm) : Tm := gsiIdS g (ginUnpairI g (gsePair g a b)) (ginPr g a b)
def gsiUPFstF (g a b : Tm) : Tm := gseIdN g (ginFst g (ginUnpairI g (gsePair g a b))) a
def gsiUPSndF (g a b : Tm) : Tm := gseIdN g (ginSnd g (ginUnpairI g (gsePair g a b))) b

section
variable {g d s m k x a b m' k' : Tm}

theorem gsiT_UTk (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g))) (hk : GinT k (TmS g (giNatTy g))) :
    GinT (gsiUTk g m k) (TmS g (ginST g)) :=
  ginT_unpair hg (ginT_add hg (gseT_tri hg hm) hk)

theorem gsiUTkSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hm : GinT m (TmS d (giNatTy d))) (hk : GinT k (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginST d) (gsiUTk d m k) s)
      (gsiUTk g (tmSub g d (giNatTy d) m s) (tmSub g d (giNatTy d) k s)) (TmS g (ginST g)) := by
  have hTk := ginT_add hd (gseT_tri hd hm) hk
  exact (gseUnpairSub hg hd hs hTk).trans
    (gseCongUnpair hg (gslT_subN hg hd hs hTk)
      ((gseAddSub hg hd hs (gseT_tri hd hm) hk).trans
        (gseCongAdd hg (gslT_subN hg hd hs hk) (gseTriSub hg hd hs hm) (.refl (gslT_subN hg hd hs hk)))))

theorem gsiCongUTk (hg : GinT g Con) (hm : GinT m (TmS g (giNatTy g))) (hk : GinT k (TmS g (giNatTy g)))
    (em : GinE m m' (TmS g (giNatTy g))) (ek : GinE k k' (TmS g (giNatTy g))) :
    GinE (gsiUTk g m k) (gsiUTk g m' k') (TmS g (ginST g)) :=
  gseCongUnpair hg (ginT_add hg (gseT_tri hg hm) hk) (gseCongAdd hg hk (gseCongTri hg hm em) ek)

/-- `unpair ⟨a, b⟩` substituted. -/
theorem gsiUPairSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (ha : GinT a (TmS d (giNatTy d))) (hb : GinT b (TmS d (giNatTy d))) :
    GinE (tmSub g d (ginST d) (ginUnpairI d (gsePair d a b)) s)
      (ginUnpairI g (gsePair g (tmSub g d (giNatTy d) a s) (tmSub g d (giNatTy d) b s))) (TmS g (ginST g)) :=
  (gseUnpairSub hg hd hs (gseT_pair hd ha hb)).trans
    (gseCongUnpair hg (gslT_subN hg hd hs (gseT_pair hd ha hb)) (gsePairSub hg hd hs ha hb))

theorem gsiCongUPair (hg : GinT g Con) (ha : GinT a (TmS g (giNatTy g))) (hb : GinT b (TmS g (giNatTy g)))
    (ea : GinE a m (TmS g (giNatTy g))) (eb : GinE b k (TmS g (giNatTy g))) :
    GinE (ginUnpairI g (gsePair g a b)) (ginUnpairI g (gsePair g m k)) (TmS g (ginST g)) :=
  gseCongUnpair hg (gseT_pair hg ha hb) (gseCongPair hg ha hb ea eb)

end

theorem gsiHypF_fam : GsiFam3 gsiHypF where
  ty := fun hg hm hk hx => gseIdN_fam.ty hg hm (ginT_add hg hx hk)
  sub := fun hg hd hs hm hk hx => (gseIdN_fam.sub hg hd hs hm (ginT_add hd hx hk)).trans
    (gseIdN_fam.cong hg (gslT_subN hg hd hs hm) (gslT_subN hg hd hs (ginT_add hd hx hk))
      (.refl (gslT_subN hg hd hs hm)) (gseAddSub hg hd hs hx hk))
  cong := fun hg hm hk hx em ek ex => gseIdN_fam.cong hg hm (ginT_add hg hx hk) em (gseCongAdd hg hk ex ek)

theorem gsiConF_fam : GsiFam3 gsiConF where
  ty := fun hg hm hk hx => gsiT_idS hg (gsiT_UTk hg hm hk) (ginT_prN hg hx hk)
  sub := fun hg hd hs hm hk hx => (gsiS_idSubST hg hd hs (gsiT_UTk hd hm hk) (ginT_prN hd hx hk)).trans
    (gsiCongIdS hg (gsiUTkSub hg hd hs hm hk) (gseS_prSubST hg hd hs hx hk))
  cong := fun hg hm hk hx em ek ex => gsiCongIdS hg (gsiCongUTk hg hm hk em ek) (gseCongPr hg hx ex ek)

theorem gsiF3_fam : GsiFam3 gsiF3 := gsiArrF3_fam gsiHypF_fam gsiConF_fam
theorem gsiLf_fam : GseFam2 gsiLf := gsiPi3_fam gsiF3_fam

theorem gsiAF_fam : GseFam gsiAF where
  ty := fun hg hm => gsiT_idS hg (ginT_unpair hg (gseT_tri hg hm)) (ginT_prN hg hm (ginT_zero hg))
  sub := fun hg hd hs hm =>
    (gsiS_idSubST hg hd hs (ginT_unpair hd (gseT_tri hd hm)) (ginT_prN hd hm (ginT_zero hd))).trans
      (gsiCongIdS hg
        ((gseUnpairSub hg hd hs (gseT_tri hd hm)).trans
          (gseCongUnpair hg (gslT_subN hg hd hs (gseT_tri hd hm)) (gseTriSub hg hd hs hm)))
        ((gseS_prSubST hg hd hs hm (ginT_zero hd)).trans
          (gseCongPr hg (gslT_subN hg hd hs hm) (.refl (gslT_subN hg hd hs hm)) (ginZeroSub hg hd hs))))
  cong := fun hg hm em => gsiCongIdS hg (gseCongUnpair hg (gseT_tri hg hm) (gseCongTri hg hm em))
    (gseCongPr hg hm em (.refl (ginT_zero hg)))

theorem gsiUPF_fam : GseFam2 gsiUPF where
  ty := fun hg ha hb => gsiT_idS hg (ginT_unpair hg (gseT_pair hg ha hb)) (ginT_prN hg ha hb)
  sub := fun hg hd hs ha hb =>
    (gsiS_idSubST hg hd hs (ginT_unpair hd (gseT_pair hd ha hb)) (ginT_prN hd ha hb)).trans
      (gsiCongIdS hg (gsiUPairSub hg hd hs ha hb) (gseS_prSubST hg hd hs ha hb))
  cong := fun hg ha hb ea eb => gsiCongIdS hg (gsiCongUPair hg ha hb ea eb) (gseCongPr hg ha ea eb)

theorem gsiUPFstF_fam : GseFam2 gsiUPFstF where
  ty := fun hg ha hb => gseIdN_fam.ty hg (ginT_fstN hg (ginT_unpair hg (gseT_pair hg ha hb))) ha
  sub := fun hg hd hs ha hb => by
    have hu := ginT_unpair hd (gseT_pair hd ha hb)
    have hf := ginT_fstN hd hu
    exact (gseIdN_fam.sub hg hd hs hf ha).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs hf) (gslT_subN hg hd hs ha)
        ((gseFstSubST hg hd hs hu).trans (gseCongFst hg (gsiUPairSub hg hd hs ha hb)))
        (.refl (gslT_subN hg hd hs ha)))
  cong := fun hg ha hb ea eb =>
    gseIdN_fam.cong hg (ginT_fstN hg (ginT_unpair hg (gseT_pair hg ha hb))) ha
      (gseCongFst hg (gsiCongUPair hg ha hb ea eb)) ea

theorem gsiUPSndF_fam : GseFam2 gsiUPSndF where
  ty := fun hg ha hb => gseIdN_fam.ty hg (ginT_sndN hg (ginT_unpair hg (gseT_pair hg ha hb))) hb
  sub := fun hg hd hs ha hb => by
    have hu := ginT_unpair hd (gseT_pair hd ha hb)
    have hf := ginT_sndN hd hu
    exact (gseIdN_fam.sub hg hd hs hf hb).trans
      (gseIdN_fam.cong hg (gslT_subN hg hd hs hf) (gslT_subN hg hd hs hb)
        ((gseSndSubST hg hd hs hu).trans
          (gseCongSnd hg (gsiT_subS hg hd hs hu) (gsiUPairSub hg hd hs ha hb)))
        (.refl (gslT_subN hg hd hs hb)))
  cong := fun hg ha hb ea eb =>
    gseIdN_fam.cong hg (ginT_sndN hg (ginT_unpair hg (gseT_pair hg ha hb))) hb
      (gseCongSnd hg (ginT_unpair hg (gseT_pair hg ha hb)) (gsiCongUPair hg ha hb ea eb)) eb

/-! ## Along a diagonal -/

/-- The case `k = 0`: `λ e. ` transport of `h` along `e : Id ℕ m x`. -/
def gsiLBase (X m x h : Tm) : Tm :=
  let D := gsiHypF X m (giZero X) x
  let W := ext X D
  gseLamA X D (gsiConF X m (giZero X) x)
    (gsiTrPr W (gseWkN X D m) (gseWkN X D x) (giZero W)
      (ginUnpairI W (gseTri W (gseWkN X D m))) (gseWk X D (gsiAF X m) h) (qS X D))

/-- The case `succ k`: `λ e. ap step (ih · (succ x) · (trans e (symm (succ x + k = succ (x + k)))))`. -/
def gsiLStep (X m k x ih : Tm) : Tm :=
  let D := gsiHypF X m (giSucc X k) x
  let W := ext X D
  let m' := gseWkN X D m
  let k' := gseWkN X D k
  let x' := gseWkN X D x
  let e' := gseTrnN W m' (giSucc W (giAddI W x' k')) (giAddI W (giSucc W x') k') (qS X D)
    (gsiSymN W (giAddI W (giSucc W x') k') (giSucc W (giAddI W x' k')) (gseASRec W x' k'))
  let r := gseAplA W (gsiHypF W m' k' (giSucc W x')) (gsiConF W m' k' (giSucc W x'))
    (gsiApl3 gsiF3 W m' k' (gseWk X D (gsiLf X m k) ih) (giSucc W x')) e'
  gseLamA X D (gsiConF X m (giSucc X k) x) (gsiApStep W (gsiUTk W m' k') (ginPr W (giSucc W x') k') r)

section
variable {X m k x h ih : Tm}

theorem gsiT_LBase (hX : GinT X Con) (hm : GinT m (TmS X (giNatTy X))) (hx : GinT x (TmS X (giNatTy X)))
    (hh : GinT h (TmS X (gsiAF X m))) : GinT (gsiLBase X m x h) (TmS X (gsiF3 X m (giZero X) x)) := by
  have h0 := ginT_zero hX
  have hD := gsiHypF_fam.ty hX hm h0 hx
  have hW := ginT_ext hX hD
  have hp := ginT_p hX hD
  have hm' := gseT_wkN hX hD hm
  have hx' := gseT_wkN hX hD hx
  have h0' := gseT_wkN hX hD h0
  have h0W := ginT_zero hW
  have e0 : GinE (gseWkN X (gsiHypF X m (giZero X) x) (giZero X)) (giZero (ext X (gsiHypF X m (giZero X) x)))
      (TmS (ext X (gsiHypF X m (giZero X) x)) (giNatTy (ext X (gsiHypF X m (giZero X) x)))) :=
    ginZeroSub hW hX hp
  have hh' := gseT_wkF gsiAF_fam hX hD hm hh
  have he0 := ginConv hW (ginT_q hX hD) (gsiHypF_fam.sub hW hX hp hm h0 hx)
  have he : GinT (qS X (gsiHypF X m (giZero X) x))
      (TmS (ext X (gsiHypF X m (giZero X) x))
        (gseIdN (ext X (gsiHypF X m (giZero X) x)) (gseWkN X (gsiHypF X m (giZero X) x) m)
          (gseWkN X (gsiHypF X m (giZero X) x) x))) :=
    ginConv hW he0 (gseIdN_fam.cong hW hm' (ginT_add hW hx' h0') (.refl hm')
      ((gseCongAdd hW h0' (.refl hx') e0).trans (gseAddZ hW hx')))
  have hc := ginT_unpair hW (gseT_tri hW hm')
  have htr := gsiT_trPr hW hm' hx' h0W hc hh' he
  have hT := gseT_tri hW hm'
  have eC : GinE (gsiConF (ext X (gsiHypF X m (giZero X) x)) (gseWkN X (gsiHypF X m (giZero X) x) m)
        (gseWkN X (gsiHypF X m (giZero X) x) (giZero X)) (gseWkN X (gsiHypF X m (giZero X) x) x))
      (gsiIdS (ext X (gsiHypF X m (giZero X) x))
        (ginUnpairI (ext X (gsiHypF X m (giZero X) x)) (gseTri (ext X (gsiHypF X m (giZero X) x))
          (gseWkN X (gsiHypF X m (giZero X) x) m)))
        (ginPr (ext X (gsiHypF X m (giZero X) x)) (gseWkN X (gsiHypF X m (giZero X) x) x)
          (giZero (ext X (gsiHypF X m (giZero X) x)))))
      (Ty (ext X (gsiHypF X m (giZero X) x))) :=
    gsiCongIdS hW
      (gseCongUnpair hW (ginT_add hW hT h0') ((gseCongAdd hW h0' (.refl hT) e0).trans (gseAddZ hW hT)))
      (gseCongPr hW hx' (.refl hx') e0)
  exact gseT_lamA hX hD (gsiConF_fam.ty hX hm h0 hx)
    (ginConv hW htr (.symm ((gsiConF_fam.sub hW hX hp hm h0 hx).trans eC)))

theorem gsiT_LStep (hX : GinT X Con) (hm : GinT m (TmS X (giNatTy X))) (hk : GinT k (TmS X (giNatTy X)))
    (hx : GinT x (TmS X (giNatTy X))) (hih : GinT ih (TmS X (gsiLf X m k))) :
    GinT (gsiLStep X m k x ih) (TmS X (gsiF3 X m (giSucc X k) x)) := by
  have hsk := ginT_succ hX hk
  have hD := gsiHypF_fam.ty hX hm hsk hx
  have hW := ginT_ext hX hD
  have hp := ginT_p hX hD
  have hm' := gseT_wkN hX hD hm
  have hk' := gseT_wkN hX hD hk
  have hx' := gseT_wkN hX hD hx
  have hsk' := gseT_wkN hX hD hsk
  have hsx' := ginT_succ hW hx'
  have ek := ginSuccSub hW hX hk hp
  have hih' := gsiT_wkF2 gsiLf_fam hX hD hm hk hih
  -- the hypothesis `e : Id ℕ m (x + succ k) = Id ℕ m (succ (x + k))`
  have he0 := ginConv hW (ginT_q hX hD) (gsiHypF_fam.sub hW hX hp hm hsk hx)
  have hxk := ginT_add hW hx' hk'
  have he := ginConv hW he0 (gseIdN_fam.cong hW hm' (ginT_add hW hx' hsk') (.refl hm')
    ((gseCongAdd hW hsk' (.refl hx') ek).trans (gseAddS hW hx' hk')))
  -- `Id ℕ m (succ x + k)`
  have hsxk := ginT_add hW hsx' hk'
  have hsym := gsiT_symN hW hsxk (ginT_succ hW hxk) (gseAS_rec hW hx' hk')
  have he' := gseT_trnN hW hm' (ginT_succ hW hxk) hsxk he hsym
  -- the induction hypothesis at `succ x`
  have hap := gsiApPi3 gsiF3_fam hW hm' hk' hih' hsx'
  have hr := gseT_aplA hW (gsiHypF_fam.ty hW hm' hk' hsx') (gsiConF_fam.ty hW hm' hk' hsx') hap he'
  have hst := gsiT_apStep hW (gsiT_UTk hW hm' hk') (ginT_prN hW hsx' hk') hr
  -- the target
  have hT := gseT_tri hW hm'
  have eU := (gseCongUnpair hW (ginT_add hW hT (ginT_succ hW hk')) (gseAddS hW hT hk')).trans
    (gseUnpairS hW (ginT_add hW hT hk'))
  have eP := (gseStepS hW hx' hk').symm
  have eT := (gsiConF_fam.sub hW hX hp hm hsk hx).trans
    ((gsiConF_fam.cong hW hm' hsk' hx' (.refl hm') ek (.refl hx')).trans (gsiCongIdS hW eU eP))
  exact gseT_lamA hX hD (gsiConF_fam.ty hX hm hsk hx) (ginConv hW hst (.symm eT))

end

/-- The base of the induction along a diagonal, `λ x. gsiLBase …`. -/
def gsiLZ (Y m h : Tm) : Tm :=
  Examples.TT.lamTm Y (giNatTy Y) (gsiF3 (giNE Y) (gseWN Y m) (gseWN Y (giZero Y)) (qS Y (giNatTy Y)))
    (gsiLBase (giNE Y) (gseWN Y m) (qS Y (giNatTy Y)) (gseWk Y (giNatTy Y) (gsiAF Y m) h))

/-- The step of the induction along a diagonal, `λ x. gsiLStep …` over `Y.ℕ.M`. -/
def gsiLS (Y m : Tm) : Tm :=
  Examples.TT.lamTm (gseEP gsiLf Y m) (giNatTy (gseEP gsiLf Y m))
    (gsiF3 (giNE (gseEP gsiLf Y m)) (gseWN (gseEP gsiLf Y m) (gseXW gsiLf Y m))
      (gseWN (gseEP gsiLf Y m) (giSucc (gseEP gsiLf Y m) (gsePVP gsiLf Y m))) (qS (gseEP gsiLf Y m) (giNatTy (gseEP gsiLf Y m))))
    (gsiLStep (giNE (gseEP gsiLf Y m)) (gseWN (gseEP gsiLf Y m) (gseXW gsiLf Y m))
      (gseWN (gseEP gsiLf Y m) (gsePVP gsiLf Y m)) (qS (gseEP gsiLf Y m) (giNatTy (gseEP gsiLf Y m)))
      (gseWk (gseEP gsiLf Y m) (giNatTy (gseEP gsiLf Y m))
        (gsiLf (gseEP gsiLf Y m) (gseXW gsiLf Y m) (gsePVP gsiLf Y m)) (qS (giNE Y) (gseMP gsiLf Y m))))

/-- **The induction along the diagonal `m`**, `natrec … k`. -/
def gsiLRec (Y m h k : Tm) : Tm := giRec Y (gseMP gsiLf Y m) (gsiLZ Y m h) (gsiLS Y m) k

section
variable {Y m h k : Tm}

/-- **Along a diagonal, over any context**: from `h : Id (Σ ℕ ℕ) (unpair (T m)) (m, 0)`,
`Y ⊢ natrec … k : Π (x : ℕ). Id ℕ m (x + k) → Id (Σ ℕ ℕ) (unpair (T m + k)) (x, k)`. -/
theorem gsiT_LRec (hY : GinT Y Con) (hm : GinT m (TmS Y (giNatTy Y))) (hh : GinT h (TmS Y (gsiAF Y m)))
    (hk : GinT k (TmS Y (giNatTy Y))) : GinT (gsiLRec Y m h k) (TmS Y (gsiLf Y m k)) := by
  have hYN := ginT_NE hY
  have hmW := gseT_WN hY hm
  have hq := ginT_qN hY
  -- the base
  have hb := gsiT_LBase hYN hmW hq (gseT_wkF gsiAF_fam hY (ginT_nat hY) hm hh)
  have e0 := ginZeroSub hYN hY (ginT_p hY (ginT_nat hY))
  have hz : GinT (gsiLZ Y m h) (TmS Y (gsiLf Y m (giZero Y))) :=
    ginT_lam hY (ginT_nat hY) (gsiF3_fam.ty hYN hmW (gseT_WN hY (ginT_zero hY)) hq)
      (ginConv hYN hb (gsiF3_fam.cong hYN hmW (ginT_zero hYN) hq (.refl hmW) (.symm e0) (.refl hq)))
  -- the step
  have hE := gseT_EP gsiLf_fam hY hm
  have hsE := gseT_XW gsiLf_fam hY hm
  have hkE := gseT_PVP gsiLf_fam hY hm
  have hIH := gseIndP_hyp gsiLf_fam hY hm
  have hEN := ginT_NE hE
  have hsW := gseT_WN hE hsE
  have hkW := gseT_WN hE hkE
  have hqE := ginT_qN hE
  have hst := gsiT_LStep hEN hsW hkW hqE (gsiT_wkF2 gsiLf_fam hE (ginT_nat hE) hsE hkE hIH)
  have ek := ginSuccSub hEN hE hkE (ginT_p hE (ginT_nat hE))
  have hs : GinT (gsiLS Y m)
      (TmS (gseEP gsiLf Y m) (gsiLf (gseEP gsiLf Y m) (gseXW gsiLf Y m) (giSucc (gseEP gsiLf Y m) (gsePVP gsiLf Y m)))) :=
    ginT_lam hE (ginT_nat hE) (gsiF3_fam.ty hEN hsW (gseT_WN hE (ginT_succ hE hkE)) hqE)
      (ginConv hEN hst (gsiF3_fam.cong hEN hsW (ginT_succ hEN hkW) hqE (.refl hsW) (.symm ek) (.refl hqE)))
  exact gseIndP gsiLf_fam hY hm hz hs hk

end

/-! ## Over the diagonals -/

/-- The step `ap step (L m h m · 0 · (symm (0 + m = m)))`. -/
def gsiAStep (E m h : Tm) : Tm :=
  gsiApStep E (gsiUTk E m m) (ginPr E (giZero E) m)
    (gseAplA E (gsiHypF E m m (giZero E)) (gsiConF E m m (giZero E))
      (gsiApl3 gsiF3 E m m (gsiLRec E m h m) (giZero E))
      (gsiSymN E (giAddI E (giZero E) m) m (gseAZRec E m)))

/-- **The induction over the diagonals**, `natrec (Id (Σ ℕ ℕ) (unpair (T q)) (q, 0)) (refl (0, 0)) step m`. -/
def gsiARec (G m : Tm) : Tm :=
  giRec G (gseM gsiAF G) (giRefl G (ginST G) (ginPr G (giZero G) (giZero G)))
    (gsiAStep (gseE gsiAF G) (gsePV gsiAF G) (qS (giNE G) (gseM gsiAF G))) m

section
variable {E G m h : Tm}

theorem gsiT_AStep (hE : GinT E Con) (hm : GinT m (TmS E (giNatTy E))) (hh : GinT h (TmS E (gsiAF E m))) :
    GinT (gsiAStep E m h) (TmS E (gsiAF E (giSucc E m))) := by
  have h0 := ginT_zero hE
  have hL := gsiT_LRec hE hm hh hm
  have hap := gsiApPi3 gsiF3_fam hE hm hm hL h0
  have hsym := gsiT_symN hE (ginT_add hE h0 hm) hm (gseAZ_rec hE hm)
  have hr := gseT_aplA hE (gsiHypF_fam.ty hE hm hm h0) (gsiConF_fam.ty hE hm hm h0) hap hsym
  have hst := gsiT_apStep hE (gsiT_UTk hE hm hm) (ginT_prN hE h0 hm) hr
  have hsm := ginT_succ hE hm
  have eU := (gseCongUnpair hE (gseT_tri hE hsm) (gseTriS hE hm)).trans
    (gseUnpairS hE (ginT_add hE (gseT_tri hE hm) hm))
  exact ginConv hE hst (.symm (gsiCongIdS hE eU (gseStepZ hE hm).symm))

/-- **Over the diagonals, over any context**: `G ⊢ natrec … m : Id (Σ ℕ ℕ) (unpair (T m)) (m, 0)`. -/
theorem gsiT_ARec (hG : GinT G Con) (hm : GinT m (TmS G (giNatTy G))) :
    GinT (gsiARec G m) (TmS G (gsiAF G m)) := by
  have h0 := ginT_zero hG
  have hP := ginT_prN hG h0 h0
  have eU0 := (gseCongUnpair hG (gseT_tri hG h0) (gseTriZ hG)).trans (gseUnpairZ hG)
  have hz : GinT (giRefl G (ginST G) (ginPr G (giZero G) (giZero G))) (TmS G (gsiAF G (giZero G))) :=
    ginConv hG (ginT_refl hG (ginT_ST hG) hP) (gsiCongIdS hG (.symm eU0) (.refl hP))
  exact gseInd gsiAF_fam hG hz
    (gsiT_AStep (gseT_E gsiAF_fam hG) (gseT_PV gsiAF_fam hG) (gseInd_hyp gsiAF_fam hG)) hm

end

/-! ## Unpairing inverts pairing -/

/-- `L (a + b) (A (a + b)) b · a · refl (a + b)`. -/
def gsiUPBody (X a b : Tm) : Tm :=
  gseAplA X (gsiHypF X (giAddI X a b) b a) (gsiConF X (giAddI X a b) b a)
    (gsiApl3 gsiF3 X (giAddI X a b) b (gsiLRec X (giAddI X a b) (gsiARec X (giAddI X a b)) b) a)
    (giRefl X (giNatTy X) (giAddI X a b))
def gsiUPFstBody (X a b : Tm) : Tm :=
  gsiApFst X (ginUnpairI X (gsePair X a b)) (ginPr X a b) (gsiUPBody X a b)
def gsiUPSndBody (X a b : Tm) : Tm :=
  gsiApSnd X (ginUnpairI X (gsePair X a b)) (ginPr X a b) (gsiUPBody X a b)

section
variable {X a b : Tm}

/-- **Unpairing inverts pairing, over any context**:
`X ⊢ … : Id (Σ ℕ ℕ) (unpair ⟨a, b⟩) (a, b)`. -/
theorem gsiT_UPBody (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X))) :
    GinT (gsiUPBody X a b) (TmS X (gsiUPF X a b)) := by
  have hab := ginT_add hX ha hb
  have hL := gsiT_LRec hX hab (gsiT_ARec hX hab) hb
  have hap := gsiApPi3 gsiF3_fam hX hab hb hL ha
  exact gseT_aplA hX (gsiHypF_fam.ty hX hab hb ha) (gsiConF_fam.ty hX hab hb ha) hap
    (ginT_refl hX (ginT_nat hX) hab)

theorem gsiT_UPFstBody (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X))) :
    GinT (gsiUPFstBody X a b) (TmS X (gsiUPFstF X a b)) := by
  have hU := ginT_unpair hX (gseT_pair hX ha hb)
  exact ginConv hX (gsiT_apFst hX hU (ginT_prN hX ha hb) (gsiT_UPBody hX ha hb))
    (ginCongId hX (ginT_nat hX) (.refl (ginT_fstN hX hU)) (gseS_fstPrST hX ha hb))

theorem gsiT_UPSndBody (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X))) :
    GinT (gsiUPSndBody X a b) (TmS X (gsiUPSndF X a b)) := by
  have hU := ginT_unpair hX (gseT_pair hX ha hb)
  exact ginConv hX (gsiT_apSnd hX hU (ginT_prN hX ha hb) (gsiT_UPBody hX ha hb))
    (ginCongId hX (ginT_nat hX) (.refl (ginT_sndN hX hU)) (gseS_sndPrST hX ha hb))

end

/-! ## The closed theorems -/

/-- **Unpairing inverts pairing, inside the theory**:
`◇ ⊢ λ a b. … : Π (a b : ℕ). Id (Σ ℕ ℕ) (unpair ⟨a, b⟩) (a, b)`. -/
theorem gsiUP_typed :
    GinT (gsiLam2 gsiUPF gsiUPBody Examples.TT.emp) (TmS Examples.TT.emp (gseAll2 gsiUPF Examples.TT.emp)) :=
  gsiLam2_typed gsiUPF_fam.ty ginT_emp (fun hX ha hb => gsiT_UPBody hX ha hb)

/-- **The first component**: `◇ ⊢ … : Π (a b : ℕ). Id ℕ (fst (unpair ⟨a, b⟩)) a`. -/
theorem gsiUPFst_typed :
    GinT (gsiLam2 gsiUPFstF gsiUPFstBody Examples.TT.emp)
      (TmS Examples.TT.emp (gseAll2 gsiUPFstF Examples.TT.emp)) :=
  gsiLam2_typed gsiUPFstF_fam.ty ginT_emp (fun hX ha hb => gsiT_UPFstBody hX ha hb)

/-- **The second component**: `◇ ⊢ … : Π (a b : ℕ). Id ℕ (snd (unpair ⟨a, b⟩)) b`. -/
theorem gsiUPSnd_typed :
    GinT (gsiLam2 gsiUPSndF gsiUPSndBody Examples.TT.emp)
      (TmS Examples.TT.emp (gseAll2 gsiUPSndF Examples.TT.emp)) :=
  gsiLam2_typed gsiUPSndF_fam.ty ginT_emp (fun hX ha hb => gsiT_UPSndBody hX ha hb)

/-- The type, spelled out over `◇.ℕ.ℕ` with `a = q[p]`, `b = q`: the unpairing is
the one of `ginUnpairF`'s body and the pairing is `T (a + b) + b`. -/
theorem gsiUPTy_eq : gseAll2 gsiUPF Examples.TT.emp =
    Examples.TT.piTy Examples.TT.emp giN0 (Examples.TT.piTy giG1 giN1
      (giIdTy giG2 (ginST giG2)
        (ginUnpairI giG2 (giAddI giG2 (gseTri giG2 (giAddI giG2 giVa giVb)) giVb)) (ginPr giG2 giVa giVb))) := rfl

theorem gsiUP_check :
    ∃ d, check giPres (.tm [] (gsiLam2 gsiUPF gsiUPBody Examples.TT.emp)
      (TmS Examples.TT.emp (gseAll2 gsiUPF Examples.TT.emp))) d = true :=
  check_complete gsiUP_typed

end Gat
end TreeCalculus
