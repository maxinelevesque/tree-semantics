/-
# Decoding inside the theory: identity of pairs, three-index families

Lean lemmas assembling derivations of `giPres` for the decoding proofs of
`GatSelfDecPair`, `GatSelfDecList` and `GatSelfDecVar`, in the style of
`GatSelfEqLib`: every statement is for every context and every term, and each
conclusion is a derivable judgement of `giPres`.

**Identity of pairs.** `Id (Σ ℕ ℕ) a b` (`gsiIdS`) is a type, commutes with
substitution (`gsiS_idSubST`, from the substitution axiom of `Id` and
`(Σ ℕ ℕ)[σ] = Σ ℕ ℕ`) and is a congruence. Transport by `J` in the family
`y ↦ Id (Σ ℕ ℕ) c (t y)`, over an arbitrary base type `A` (`gsiT_trS`), gives
`ap step` (`gsiT_apStep`: from `Id (Σ ℕ ℕ) u v`, `Id (Σ ℕ ℕ) (step u) (step v)`
for the diagonal step of the unpairing) and the rewriting of the first
component of a pair along an `Id ℕ` (`gsiT_trPr`). Transport in the family
`y ↦ Id ℕ c (t y)` with base `Σ ℕ ℕ` (`gseTrN` of `GatSelfEqLib`) gives the
projections, `ap fst` and `ap snd` (`gsiT_apFst`, `gsiT_apSnd`). Transport in
`y ↦ Id Bool c (t y)` for a non-literal `c` (`gsiT_trB2`), and symmetry of
`Id ℕ` (`gsiT_symN`, a `J`).

**Three-index families.** A natural family `F Γ a b c` (`GsiFam3`) gives the
natural two-index family `Π (c : ℕ). F (a[p]) (b[p]) c` (`gsiPi3_fam`), with
application (`gsiApPi3`); arrows of natural three-index families are natural
(`gsiArrF3_fam`); terms of a natural two-index family weaken (`gsiT_wkF2`);
and closed `λ a b` and `λ a b c d` are typed by their bodies
(`gsiLam2_typed`, `gsiLam4_typed`).

* `gsiIdS`, `gsiCongIdA`, `gsiCongIdS`, **`gsiS_idSubST`**   identity at `Σ ℕ ℕ`
* `gsiJCS`, `gsiTrS`, **`gsiT_trS`**, `gsiJCB2`, `gsiTrB2`, **`gsiT_trB2`**   transport
* `gsiSymN`, **`gsiT_symN`**       symmetry of `Id ℕ`
* `gsiApStep`, **`gsiT_apStep`**, `gsiApFst`, `gsiT_apFst`, `gsiApSnd`, `gsiT_apSnd`,
  `gsiTrPr`, `gsiT_trPr`          congruences at `Σ ℕ ℕ`
* `GsiFam3`, `gsiPi3`, **`gsiPi3_fam`**, `gsiApl3`, `gsiApPi3`, `gsiArrF3`, `gsiArrF3_fam`,
  `gsiT_wkF2`, `gsiLam2`, `gsiLam2_typed`, `gsiAll4`, `gsiLam4`, `gsiLam4_typed`
                                  families and their terms

Not proved here. The transports are into identity types at `ℕ`, `Bool` and
`Σ ℕ ℕ` only; no general theorem that every type built from natural pieces is
natural.
-/
import TreeCalculus.GatSelfDecStep
import TreeCalculus.GatSelfEqPair

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

/-- `Id (Σ ℕ ℕ) a b` over `g`. -/
def gsiIdS (g a b : Tm) : Tm := giIdTy g (ginST g) a b

section
variable {g d s x y x' y' u v t c e h A A' B X : Tm}

theorem gsiT_idS (hg : GinT g Con) (hx : GinT x (TmS g (ginST g))) (hy : GinT y (TmS g (ginST g))) :
    GinT (gsiIdS g x y) (Ty g) := ginT_id hg (ginT_ST hg) hx hy

/-- Congruence of `Id A x y` in all three arguments. -/
theorem gsiCongIdA (hg : GinT g Con) (eA : GinE A A' (Ty g)) (ex : GinE x x' (TmS g A))
    (ey : GinE y y' (TmS g A)) : GinE (giIdTy g A x y) (giIdTy g A' x' y') (Ty g) :=
  Derivable.opCong (f := 83) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (v 1)]) (B := Ty (v 0))
    (σ := [g, A, x, y]) (τ := [g, A', x', y']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eA (.argsEqCons ex (.argsEqCons ey (.argsEqNil .teleNil)))))

theorem gsiCongIdS (hg : GinT g Con) (ex : GinE x x' (TmS g (ginST g))) (ey : GinE y y' (TmS g (ginST g))) :
    GinE (gsiIdS g x y) (gsiIdS g x' y') (Ty g) :=
  ginCongId hg (ginT_ST hg) ex ey

/-- **`(Id (Σ ℕ ℕ) x y)[σ] = Id (Σ ℕ ℕ) x[σ] y[σ]`**, from the substitution axiom of `Id`. -/
theorem gsiS_idSubST (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (ginST d))) (hy : GinT y (TmS d (ginST d))) :
    GinE (tySub g d (gsiIdS d x y) s)
      (gsiIdS g (tmSub g d (ginST d) x s) (tmSub g d (ginST d) y s)) (Ty g) := by
  have e1 : GinE (tySub g d (giIdTy d (ginST d) x y) s)
      (giIdTy g (tySub g d (ginST d) s) (tmSub g d (ginST d) x s) (tmSub g d (ginST d) y s)) (Ty g) :=
    Derivable.ax (k := 84) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), TmS (v 1) (v 2), Sub (v 0) (v 1)])
      (l := tySub (v 0) (v 1) (giIdTy (v 1) (v 2) (v 3) (v 4)) (v 5))
      (r := giIdTy (v 0) (tySub (v 0) (v 1) (v 2) (v 5)) (tmSub (v 0) (v 1) (v 2) (v 3) (v 5))
        (tmSub (v 0) (v 1) (v 2) (v 4) (v 5)))
      (A := Ty (v 0)) (σ := [g, d, ginST d, x, y, s]) rfl
      (.argsCons hg (.argsCons hd (.argsCons (ginT_ST hd) (.argsCons hx (.argsCons hy (.argsCons hs
        (.argsNil .teleNil)))))))
  exact e1.trans (gsiCongIdA hg (ginSTSub hg hd hs) (.refl (ginT_tmSub hg hd (ginT_ST hd) hx hs))
    (.refl (ginT_tmSub hg hd (ginT_ST hd) hy hs)))

/-- A term of `Σ ℕ ℕ` substituted, at `Σ ℕ ℕ`. -/
theorem gsiT_subS (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hx : GinT x (TmS d (ginST d))) : GinT (tmSub g d (ginST d) x s) (TmS g (ginST g)) :=
  ginConv hg (ginT_tmSub hg hd (ginT_ST hd) hx hs) (ginSTSub hg hd hs)

theorem gsiT_wkS (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS g (ginST g))) :
    GinT (gsiWkS g A t) (TmS (ext g A) (ginST (ext g A))) :=
  gsiT_subS (ginT_ext hg hA) hg (ginT_p hg hA) ht

/-- The variable of `g.(Σ ℕ ℕ)`, at `Σ ℕ ℕ`. -/
theorem gsiT_qS (hg : GinT g Con) : GinT (qS g (ginST g)) (TmS (ext g (ginST g)) (ginST (ext g (ginST g)))) :=
  ginConv (ginT_ext hg (ginT_ST hg)) (ginT_q hg (ginT_ST hg))
    (ginSTSub (ginT_ext hg (ginT_ST hg)) hg (ginT_p hg (ginT_ST hg)))

/-! ## Transport in `y ↦ Id (Σ ℕ ℕ) c (t y)` -/

/-- The motive `Id (Σ ℕ ℕ) (c[p][p]) (t[p])`, and transport in it. -/
def gsiJCS (X A x c t : Tm) : Tm :=
  giIdTy (giJE X A x) (ginST (giJE X A x)) (gsiJWS X A x (gsiWkS X A c)) (gsiJWS X A x t)
def gsiTrS (X A x c t d y e : Tm) : Tm := giJ X A x (gsiJCS X A x c t) d y e

theorem gsiJCS_at (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (ginST X))) (ht : GinT t (TmS (ext X A) (ginST (ext X A))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinE (giJTy X A x (gsiJCS X A x c t) y e) (gsiIdS X c (gsiAtS X A t y)) (Ty X) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  exact (gsiS_idSubST hX (ginT_ext hXA hI) (gseT_JS hX hA hx hy he) (gsiT_wkS hXA hI (gsiT_wkS hX hA hc))
      (gsiT_wkS hXA hI ht)).trans
    (gsiCongIdS hX (gsiS_jConstS hX hA hx hc hy he) (gsiS_jBodyS hX hA hx ht hy he))

/-- **Transport in `y ↦ Id (Σ ℕ ℕ) c (t y)`**: from `d : Id (Σ ℕ ℕ) c (t x)` and
`e : Id A x y`, `J … d y e : Id (Σ ℕ ℕ) c (t y)`. -/
theorem gsiT_trS (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (ginST X))) (ht : GinT t (TmS (ext X A) (ginST (ext X A))))
    (hd : GinT d (TmS X (gsiIdS X c (gsiAtS X A t x))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinT (gsiTrS X A x c t d y e) (TmS X (gsiIdS X c (gsiAtS X A t y))) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  have hJ := ginT_ext hXA hI
  have hC : GinT (gsiJCS X A x c t) (Ty (giJE X A x)) :=
    ginT_id hJ (ginT_ST hJ) (gsiT_wkS hXA hI (gsiT_wkS hX hA hc)) (gsiT_wkS hXA hI ht)
  exact ginConv hX
    (ginT_J hX hA hx hC (ginConv hX hd (.symm (gsiJCS_at hX hA hx hc ht hx (ginT_refl hX hA hx)))) hy he)
    (gsiJCS_at hX hA hx hc ht hy he)

/-! ## Transport in `y ↦ Id Bool c (t y)` -/

/-- The motive `Id Bool (c[p][p]) (t[p])`, and transport in it. -/
def gsiJCB2 (X A x c t : Tm) : Tm :=
  giIdTy (giJE X A x) (ginBo (giJE X A x)) (gseJWB X A x (gseWkB X A c)) (gseJWB X A x t)
def gsiTrB2 (X A x c t d y e : Tm) : Tm := giJ X A x (gsiJCB2 X A x c t) d y e

theorem gsiJCB2_at (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (ginBo X))) (ht : GinT t (TmS (ext X A) (ginBo (ext X A))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinE (giJTy X A x (gsiJCB2 X A x c t) y e) (giIdTy X (ginBo X) c (gseAtB X A t y)) (Ty X) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  exact (gseS_idSubBB hX (ginT_ext hXA hI) (gseT_JS hX hA hx hy he) (gseT_wkB hXA hI (gseT_wkB hX hA hc))
      (gseT_wkB hXA hI ht)).trans
    (ginCongId hX (ginT_bool hX) (gsiS_jConstB hX hA hx hc hy he) (gseS_jBodyB hX hA hx ht hy he))

/-- **Transport in `y ↦ Id Bool c (t y)`**. -/
theorem gsiT_trB2 (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (ginBo X))) (ht : GinT t (TmS (ext X A) (ginBo (ext X A))))
    (hd : GinT d (TmS X (giIdTy X (ginBo X) c (gseAtB X A t x))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinT (gsiTrB2 X A x c t d y e) (TmS X (giIdTy X (ginBo X) c (gseAtB X A t y))) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  have hJ := ginT_ext hXA hI
  have hC : GinT (gsiJCB2 X A x c t) (Ty (giJE X A x)) :=
    ginT_id hJ (ginT_bool hJ) (gseT_wkB hXA hI (gseT_wkB hX hA hc)) (gseT_wkB hXA hI ht)
  exact ginConv hX
    (ginT_J hX hA hx hC (ginConv hX hd (.symm (gsiJCB2_at hX hA hx hc ht hx (ginT_refl hX hA hx)))) hy he)
    (gsiJCB2_at hX hA hx hc ht hy he)

end

/-! ## Symmetry of `Id ℕ`, and congruences at `Σ ℕ ℕ` -/

/-- **Symmetry**: `J` along `e : Id ℕ a b` of `refl a` in `y ↦ Id ℕ y a`. -/
def gsiSymN (X a b e : Tm) : Tm :=
  gseTrL X (giNatTy X) a a (qS X (giNatTy X)) (giRefl X (giNatTy X) a) b e

/-- `fst q`, `snd q` and `step q` over `X.(Σ ℕ ℕ)`. -/
def gsiFstQ (X : Tm) : Tm := ginFst (ext X (ginST X)) (qS X (ginST X))
def gsiSndQ (X : Tm) : Tm := ginSnd (ext X (ginST X)) (qS X (ginST X))
def gsiStepQ (X : Tm) : Tm := ginStepI (ext X (ginST X)) (qS X (ginST X))

/-- `ap step`, `ap fst`, `ap snd` along `h : Id (Σ ℕ ℕ) u v`. -/
def gsiApStep (X u v h : Tm) : Tm :=
  gsiTrS X (ginST X) u (ginStepI X u) (gsiStepQ X) (giRefl X (ginST X) (ginStepI X u)) v h
def gsiApFst (X u v h : Tm) : Tm :=
  gseTrN X (ginST X) u (ginFst X u) (gsiFstQ X) (giRefl X (giNatTy X) (ginFst X u)) v h
def gsiApSnd (X u v h : Tm) : Tm :=
  gseTrN X (ginST X) u (ginSnd X u) (gsiSndQ X) (giRefl X (giNatTy X) (ginSnd X u)) v h

/-- `(q, k[p]) : Σ ℕ ℕ` over `X.ℕ`, and transport of the first component along `e : Id ℕ a b`. -/
def gsiPrQ (X k : Tm) : Tm := ginPr (giNE X) (qS X (giNatTy X)) (gseWN X k)
def gsiTrPr (X a b k c d e : Tm) : Tm := gsiTrS X (giNatTy X) a c (gsiPrQ X k) d b e

section
variable {g d s x y u v t c e h A a b k X : Tm}

theorem gsiT_symN (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (he : GinT e (TmS X (gseIdN X a b))) : GinT (gsiSymN X a b e) (TmS X (gseIdN X b a)) := by
  have hN := ginT_nat hX
  have hd : GinT (giRefl X (giNatTy X) a)
      (TmS X (giIdTy X (giNatTy X) (gseAtN X (giNatTy X) (qS X (giNatTy X)) a) a)) :=
    ginConv hX (ginT_refl hX hN ha) (ginCongId hX hN (.symm (ginS_qN hX ha)) (.refl ha))
  exact ginConv hX (gseT_trL hX hN ha ha (ginT_qN hX) hd hb he) (ginCongId hX hN (ginS_qN hX hb) (.refl ha))

theorem gsiAtStepQ (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) :
    GinE (gsiAtS X (ginST X) (gsiStepQ X) u) (ginStepI X u) (TmS X (ginST X)) := by
  have hXS := ginT_ext hX (ginT_ST hX)
  have hσ := ginT_sg hX (ginT_ST hX) hu
  have hq := gsiT_qS hX
  exact (gseStepSub hX hXS hσ hq).trans (gseCongStep hX (gsiT_subS hX hXS hσ hq) (gsiS_qS hX hu))

theorem gsiAtFstQ (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) :
    GinE (gseAtN X (ginST X) (gsiFstQ X) u) (ginFst X u) (TmS X (giNatTy X)) := by
  have hXS := ginT_ext hX (ginT_ST hX)
  have hσ := ginT_sg hX (ginT_ST hX) hu
  have hq := gsiT_qS hX
  exact (gseFstSubST hX hXS hσ hq).trans (gseCongFst hX (gsiS_qS hX hu))

theorem gsiAtSndQ (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) :
    GinE (gseAtN X (ginST X) (gsiSndQ X) u) (ginSnd X u) (TmS X (giNatTy X)) := by
  have hXS := ginT_ext hX (ginT_ST hX)
  have hσ := ginT_sg hX (ginT_ST hX) hu
  have hq := gsiT_qS hX
  exact (gseSndSubST hX hXS hσ hq).trans (gseCongSnd hX (gsiT_subS hX hXS hσ hq) (gsiS_qS hX hu))

/-- **`ap step`**: from `h : Id (Σ ℕ ℕ) u v`, `Id (Σ ℕ ℕ) (step u) (step v)`. -/
theorem gsiT_apStep (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) (hv : GinT v (TmS X (ginST X)))
    (hh : GinT h (TmS X (gsiIdS X u v))) :
    GinT (gsiApStep X u v h) (TmS X (gsiIdS X (ginStepI X u) (ginStepI X v))) := by
  have hS := ginT_ST hX
  have hXS := ginT_ext hX hS
  have hst : GinT (gsiStepQ X) (TmS (ext X (ginST X)) (ginST (ext X (ginST X)))) := ginT_stepI hXS (gsiT_qS hX)
  have hsu := ginT_stepI hX hu
  have hd : GinT (giRefl X (ginST X) (ginStepI X u))
      (TmS X (gsiIdS X (ginStepI X u) (gsiAtS X (ginST X) (gsiStepQ X) u))) :=
    ginConv hX (ginT_refl hX hS hsu) (gsiCongIdS hX (.refl hsu) (.symm (gsiAtStepQ hX hu)))
  exact ginConv hX (gsiT_trS hX hS hu hsu hst hd hv hh) (gsiCongIdS hX (.refl hsu) (gsiAtStepQ hX hv))

/-- **`ap fst`**: from `h : Id (Σ ℕ ℕ) u v`, `Id ℕ (fst u) (fst v)`. -/
theorem gsiT_apFst (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) (hv : GinT v (TmS X (ginST X)))
    (hh : GinT h (TmS X (gsiIdS X u v))) :
    GinT (gsiApFst X u v h) (TmS X (gseIdN X (ginFst X u) (ginFst X v))) := by
  have hS := ginT_ST hX
  have hXS := ginT_ext hX hS
  have hf : GinT (gsiFstQ X) (TmS (ext X (ginST X)) (giNatTy (ext X (ginST X)))) := ginT_fstN hXS (gsiT_qS hX)
  have hfu := ginT_fstN hX hu
  have hd : GinT (giRefl X (giNatTy X) (ginFst X u))
      (TmS X (giIdTy X (giNatTy X) (ginFst X u) (gseAtN X (ginST X) (gsiFstQ X) u))) :=
    ginConv hX (ginT_refl hX (ginT_nat hX) hfu) (ginCongId hX (ginT_nat hX) (.refl hfu) (.symm (gsiAtFstQ hX hu)))
  exact ginConv hX (gseT_trN hX hS hu hfu hf hd hv hh) (ginCongId hX (ginT_nat hX) (.refl hfu) (gsiAtFstQ hX hv))

/-- **`ap snd`**: from `h : Id (Σ ℕ ℕ) u v`, `Id ℕ (snd u) (snd v)`. -/
theorem gsiT_apSnd (hX : GinT X Con) (hu : GinT u (TmS X (ginST X))) (hv : GinT v (TmS X (ginST X)))
    (hh : GinT h (TmS X (gsiIdS X u v))) :
    GinT (gsiApSnd X u v h) (TmS X (gseIdN X (ginSnd X u) (ginSnd X v))) := by
  have hS := ginT_ST hX
  have hXS := ginT_ext hX hS
  have hf : GinT (gsiSndQ X) (TmS (ext X (ginST X)) (giNatTy (ext X (ginST X)))) := ginT_sndN hXS (gsiT_qS hX)
  have hfu := ginT_sndN hX hu
  have hd : GinT (giRefl X (giNatTy X) (ginSnd X u))
      (TmS X (giIdTy X (giNatTy X) (ginSnd X u) (gseAtN X (ginST X) (gsiSndQ X) u))) :=
    ginConv hX (ginT_refl hX (ginT_nat hX) hfu) (ginCongId hX (ginT_nat hX) (.refl hfu) (.symm (gsiAtSndQ hX hu)))
  exact ginConv hX (gseT_trN hX hS hu hfu hf hd hv hh) (ginCongId hX (ginT_nat hX) (.refl hfu) (gsiAtSndQ hX hv))

theorem gsiT_prQ (hX : GinT X Con) (hk : GinT k (TmS X (giNatTy X))) :
    GinT (gsiPrQ X k) (TmS (giNE X) (ginST (giNE X))) :=
  ginT_prN (ginT_NE hX) (ginT_qN hX) (gseT_WN hX hk)

theorem gsiAtPrQ (hX : GinT X Con) (hk : GinT k (TmS X (giNatTy X))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gsiAtS X (giNatTy X) (gsiPrQ X k) u) (ginPr X u k) (TmS X (ginST X)) := by
  have hXN := ginT_NE hX
  have hσ := ginT_sgN hX hu
  exact (gseS_prSubST hX hXN hσ (ginT_qN hX) (gseT_WN hX hk)).trans
    (gseCongPr hX (gslT_subN hX hXN hσ (ginT_qN hX)) (ginS_qN hX hu) (gseS_wkSgN hX (ginT_nat hX) hk hu))

/-- **Rewriting the first component**: from `d : Id (Σ ℕ ℕ) c (a, k)` and
`e : Id ℕ a b`, `Id (Σ ℕ ℕ) c (b, k)`. -/
theorem gsiT_trPr (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X)))
    (hk : GinT k (TmS X (giNatTy X))) (hc : GinT c (TmS X (ginST X)))
    (hd : GinT d (TmS X (gsiIdS X c (ginPr X a k)))) (he : GinT e (TmS X (gseIdN X a b))) :
    GinT (gsiTrPr X a b k c d e) (TmS X (gsiIdS X c (ginPr X b k))) := by
  have hd' : GinT d (TmS X (gsiIdS X c (gsiAtS X (giNatTy X) (gsiPrQ X k) a))) :=
    ginConv hX hd (gsiCongIdS hX (.refl hc) (.symm (gsiAtPrQ hX hk ha)))
  exact ginConv hX (gsiT_trS hX (ginT_nat hX) ha hc (gsiT_prQ hX hk) hd' hb he)
    (gsiCongIdS hX (.refl hc) (gsiAtPrQ hX hk hb))

end

/-! ## Three-index families -/

section
variable {g d s a b c x y u f h A X G : Tm}
variable {F : Tm → Tm → Tm → Tm → Tm} {F₁ F₂ : Tm → Tm → Tm → Tm → Tm} {F2 : Tm → Tm → Tm → Tm}

/-- **A natural family indexed by three numbers.** -/
structure GsiFam3 (F : Tm → Tm → Tm → Tm → Tm) : Prop where
  ty : ∀ {g a b c : Tm}, GinT g Con → GinT a (TmS g (giNatTy g)) → GinT b (TmS g (giNatTy g)) →
    GinT c (TmS g (giNatTy g)) → GinT (F g a b c) (Ty g)
  sub : ∀ {g d s a b c : Tm}, GinT g Con → GinT d Con → GinT s (Sub g d) → GinT a (TmS d (giNatTy d)) →
    GinT b (TmS d (giNatTy d)) → GinT c (TmS d (giNatTy d)) →
    GinE (tySub g d (F d a b c) s)
      (F g (tmSub g d (giNatTy d) a s) (tmSub g d (giNatTy d) b s) (tmSub g d (giNatTy d) c s)) (Ty g)
  cong : ∀ {g a b c a' b' c' : Tm}, GinT g Con → GinT a (TmS g (giNatTy g)) → GinT b (TmS g (giNatTy g)) →
    GinT c (TmS g (giNatTy g)) → GinE a a' (TmS g (giNatTy g)) → GinE b b' (TmS g (giNatTy g)) →
    GinE c c' (TmS g (giNatTy g)) → GinE (F g a b c) (F g a' b' c') (Ty g)

/-- **`Π (c : ℕ). F (a[p]) (b[p]) c`**, a family in `a` and `b`. -/
def gsiPi3 (F : Tm → Tm → Tm → Tm → Tm) (g a b : Tm) : Tm :=
  Examples.TT.piTy g (giNatTy g) (F (giNE g) (gseWN g a) (gseWN g b) (qS g (giNatTy g)))

/-- The arrow `F₁ g a b c → F₂ g a b c`. -/
def gsiArrF3 (F₁ F₂ : Tm → Tm → Tm → Tm → Tm) (g a b c : Tm) : Tm := gseArr g (F₁ g a b c) (F₂ g a b c)

/-- `f · u` for `f : Π (c : ℕ). F (a[p]) (b[p]) c`. -/
def gsiApl3 (F : Tm → Tm → Tm → Tm → Tm) (X a b f u : Tm) : Tm :=
  Examples.TT.aplTm X (giNatTy X) (F (giNE X) (gseWN X a) (gseWN X b) (qS X (giNatTy X))) f u

theorem gsiPi3_fam (hF : GsiFam3 F) : GseFam2 (gsiPi3 F) where
  ty := fun hg ha hb => ginT_pi hg (ginT_nat hg) (hF.ty (ginT_NE hg) (gseT_WN hg ha) (gseT_WN hg hb) (ginT_qN hg))
  sub := fun {g d s a b} hg hd hs ha hb => by
    have hgN := ginT_NE hg
    have hdN := ginT_NE hd
    have hl := gslT_LN hg hd hs
    have hB := hF.ty hdN (gseT_WN hd ha) (gseT_WN hd hb) (ginT_qN hd)
    exact (gseS_piNSub hg hd hs hB).trans (gseCongPi hg (ginT_nat hg)
      ((hF.sub hgN hdN hl (gseT_WN hd ha) (gseT_WN hd hb) (ginT_qN hd)).trans
        (hF.cong hgN (gslT_subN hgN hdN hl (gseT_WN hd ha)) (gslT_subN hgN hdN hl (gseT_WN hd hb))
          (gslT_subN hgN hdN hl (ginT_qN hd))
          (gseS_wkLiftN hg hd hs ha) (gseS_wkLiftN hg hd hs hb) (gslS_qLift hg hd hs))))
  cong := fun hg ha hb ea eb => gseCongPi hg (ginT_nat hg)
    (hF.cong (ginT_NE hg) (gseT_WN hg ha) (gseT_WN hg hb) (ginT_qN hg) (gseCongWN hg ea) (gseCongWN hg eb)
      (.refl (ginT_qN hg)))

theorem gsiArrF3_fam (h₁ : GsiFam3 F₁) (h₂ : GsiFam3 F₂) : GsiFam3 (gsiArrF3 F₁ F₂) where
  ty := fun hg ha hb hc => gseT_arr hg (h₁.ty hg ha hb hc) (h₂.ty hg ha hb hc)
  sub := fun hg hd hs ha hb hc => (gseS_arrSub hg hd hs (h₁.ty hd ha hb hc) (h₂.ty hd ha hb hc)).trans
    (gseCongArr hg (h₁.sub hg hd hs ha hb hc) (h₂.sub hg hd hs ha hb hc))
  cong := fun hg ha hb hc ea eb ec =>
    gseCongArr hg (h₁.cong hg ha hb hc ea eb ec) (h₂.cong hg ha hb hc ea eb ec)

/-- **Application at a three-index family.** -/
theorem gsiApPi3 (hF : GsiFam3 F) (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X)))
    (hb : GinT b (TmS X (giNatTy X))) (hf : GinT f (TmS X (gsiPi3 F X a b))) (hu : GinT u (TmS X (giNatTy X))) :
    GinT (gsiApl3 F X a b f u) (TmS X (F X a b u)) := by
  have hXN := ginT_NE hX
  have hs := ginT_sgN hX hu
  exact ginConv hX (ginT_apl hX (ginT_nat hX) (hF.ty hXN (gseT_WN hX ha) (gseT_WN hX hb) (ginT_qN hX)) hf hu)
    ((hF.sub hX hXN hs (gseT_WN hX ha) (gseT_WN hX hb) (ginT_qN hX)).trans
      (hF.cong hX (gslT_subN hX hXN hs (gseT_WN hX ha)) (gslT_subN hX hXN hs (gseT_WN hX hb))
        (gslT_subN hX hXN hs (ginT_qN hX))
        (gseS_wkSgN hX (ginT_nat hX) ha hu) (gseS_wkSgN hX (ginT_nat hX) hb hu) (ginS_qN hX hu)))

/-- Weakening a term of a natural two-index family. -/
theorem gsiT_wkF2 (hF : GseFam2 F2) (hX : GinT X Con) (hA : GinT A (Ty X)) (ha : GinT a (TmS X (giNatTy X)))
    (hb : GinT b (TmS X (giNatTy X))) (hh : GinT h (TmS X (F2 X a b))) :
    GinT (gseWk X A (F2 X a b) h) (TmS (ext X A) (F2 (ext X A) (gseWkN X A a) (gseWkN X A b))) :=
  ginConv (ginT_ext hX hA) (gseT_wk hX hA (hF.ty hX ha hb) hh) (hF.sub (ginT_ext hX hA) hX (ginT_p hX hA) ha hb)

/-- `λ a b. t a b : Π (a b : ℕ). F a b` over `G`. -/
def gsiLam2 (F2 : Tm → Tm → Tm → Tm) (bd : Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G) (gsePi F2 (giNE G) (qS G (giNatTy G)))
    (Examples.TT.lamTm (giNE G) (giNatTy (giNE G))
      (F2 (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G))))
      (bd (giNE (giNE G)) (gseWN (giNE G) (qS G (giNatTy G))) (qS (giNE G) (giNatTy (giNE G)))))

theorem gsiLam2_typed {bd : Tm → Tm → Tm → Tm}
    (hT : ∀ {X a b : Tm}, GinT X Con → GinT a (TmS X (giNatTy X)) → GinT b (TmS X (giNatTy X)) →
      GinT (F2 X a b) (Ty X)) (hG : GinT G Con)
    (hb : ∀ {X a b : Tm}, GinT X Con → GinT a (TmS X (giNatTy X)) → GinT b (TmS X (giNatTy X)) →
      GinT (bd X a b) (TmS X (F2 X a b))) :
    GinT (gsiLam2 F2 bd G) (TmS G (gseAll2 F2 G)) := by
  have hG1 := ginT_NE hG
  have hG2 := ginT_NE hG1
  have ha : GinT (gseWN (giNE G) (qS G (giNatTy G))) (TmS (giNE (giNE G)) (giNatTy (giNE (giNE G)))) :=
    gseT_WN hG1 (ginT_qN hG)
  have hb' := ginT_qN hG1
  have hTy := hT hG2 ha hb'
  exact ginT_lam hG (ginT_nat hG) (ginT_pi hG1 (ginT_nat hG1) hTy)
    (ginT_lam hG1 (ginT_nat hG1) hTy (hb hG2 ha hb'))

/-- `Π (a b c d : ℕ). T a b c d` over `G`, with the variables of `G.ℕ.ℕ.ℕ.ℕ`, and `λ a b c d`. -/
def gsiG4 (G : Tm) : Tm := giNE (gseG3 G)
def gsiV4a (G : Tm) : Tm := gseWN (gseG3 G) (gseV3a G)
def gsiV4b (G : Tm) : Tm := gseWN (gseG3 G) (gseV3b G)
def gsiV4c (G : Tm) : Tm := gseWN (gseG3 G) (gseV3c G)
def gsiV4d (G : Tm) : Tm := qS (gseG3 G) (giNatTy (gseG3 G))
def gsiAll4 (T : Tm → Tm → Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.piTy G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G)))
        (Examples.TT.piTy (gseG3 G) (giNatTy (gseG3 G)) (T (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G)))))
def gsiLam4 (T bd : Tm → Tm → Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.lamTm G (giNatTy G)
    (Examples.TT.piTy (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G)))
        (Examples.TT.piTy (gseG3 G) (giNatTy (gseG3 G)) (T (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G)))))
    (Examples.TT.lamTm (giNE G) (giNatTy (giNE G))
      (Examples.TT.piTy (giNE (giNE G)) (giNatTy (giNE (giNE G)))
        (Examples.TT.piTy (gseG3 G) (giNatTy (gseG3 G)) (T (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G))))
      (Examples.TT.lamTm (giNE (giNE G)) (giNatTy (giNE (giNE G)))
        (Examples.TT.piTy (gseG3 G) (giNatTy (gseG3 G)) (T (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G)))
        (Examples.TT.lamTm (gseG3 G) (giNatTy (gseG3 G)) (T (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G))
          (bd (gsiG4 G) (gsiV4a G) (gsiV4b G) (gsiV4c G) (gsiV4d G)))))

theorem gsiLam4_typed {T bd : Tm → Tm → Tm → Tm → Tm → Tm} (hG : GinT G Con)
    (hT : ∀ {X a b c d : Tm}, GinT X Con → GinT a (TmS X (giNatTy X)) → GinT b (TmS X (giNatTy X)) →
      GinT c (TmS X (giNatTy X)) → GinT d (TmS X (giNatTy X)) → GinT (T X a b c d) (Ty X))
    (hb : ∀ {X a b c d : Tm}, GinT X Con → GinT a (TmS X (giNatTy X)) → GinT b (TmS X (giNatTy X)) →
      GinT c (TmS X (giNatTy X)) → GinT d (TmS X (giNatTy X)) → GinT (bd X a b c d) (TmS X (T X a b c d))) :
    GinT (gsiLam4 T bd G) (TmS G (gsiAll4 T G)) := by
  have hG1 := ginT_NE hG
  have hG2 := ginT_NE hG1
  have hG3 : GinT (gseG3 G) Con := ginT_NE hG2
  have hG4 : GinT (gsiG4 G) Con := ginT_NE hG3
  have h3a : GinT (gseV3a G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (gseT_WN hG1 (ginT_qN hG))
  have h3b : GinT (gseV3b G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := gseT_WN hG2 (ginT_qN hG1)
  have h3c : GinT (gseV3c G) (TmS (gseG3 G) (giNatTy (gseG3 G))) := ginT_qN hG2
  have ha : GinT (gsiV4a G) (TmS (gsiG4 G) (giNatTy (gsiG4 G))) := gseT_WN hG3 h3a
  have hb' : GinT (gsiV4b G) (TmS (gsiG4 G) (giNatTy (gsiG4 G))) := gseT_WN hG3 h3b
  have hc : GinT (gsiV4c G) (TmS (gsiG4 G) (giNatTy (gsiG4 G))) := gseT_WN hG3 h3c
  have hd : GinT (gsiV4d G) (TmS (gsiG4 G) (giNatTy (gsiG4 G))) := ginT_qN hG3
  have hT4 := hT hG4 ha hb' hc hd
  have hT3 := ginT_pi hG3 (ginT_nat hG3) hT4
  have hT2 := ginT_pi hG2 (ginT_nat hG2) hT3
  exact ginT_lam hG (ginT_nat hG) (ginT_pi hG1 (ginT_nat hG1) hT2)
    (ginT_lam hG1 (ginT_nat hG1) hT2 (ginT_lam hG2 (ginT_nat hG2) hT3
      (ginT_lam hG3 (ginT_nat hG3) hT4 (hb hG4 ha hb' hc hd))))

end

end Gat
end TreeCalculus
