/-
# The internal checker, stage 3: a library for proofs inside the theory

Lean lemmas that assemble derivations of `giPres` for proofs *inside* the
theory: induction into families of types that depend on numbers, functions
into such families, transport along identity proofs, and ex falso from
`Id Bool false true`. Everything is stated for every context `Γ` and every
term, in the style of `GatSelfCheckLib`; each conclusion is a derivable
judgement of `giPres`.

**Families.** A family `F Γ n : Ty Γ` of types indexed by a number is
*natural* (`GseFam`) when it is a type for every `n : Tm Γ ℕ`, commutes with
substitution, `F Δ n [σ] = F Γ (n[σ])`, and is a congruence in `n`; likewise
for two indices (`GseFam2`). Identity types `Id ℕ a b`, `Id Bool (eq a b) true`
and `Id Bool (eq a b) (eq b a)` are natural (`gseIdN_fam`, `gseEqT_fam`,
`gseSymF_fam`), so are arrows `F₁ → F₂` between natural families
(`gseArrF_fam`), and so is `Π (b : ℕ). F Γ a b` as a family in `a` (`gsePi_fam`):
this is where substitution meets the binder, through `(Π ℕ B)[σ] = Π ℕ B[σ↑]`
and `a[p][σ↑] = a[σ][p]`.

**Induction.** For a natural family the motive `M = F (Γ.ℕ) q` of `natrec`
satisfies `M[⟨n⟩] = F Γ n`, `M[p] = F (Γ.ℕ.M) m` and `M[⇑] = F (Γ.ℕ.M) (succ m)`
for the predecessor `m`, so `natrec M z s n : F Γ n` from `z : F Γ 0` and
`s : F (Γ.ℕ.M) (succ m)`, the hypothesis being the last variable (`gseInd`).
With a parameter `x : Tm Y ℕ` and a two-index family, the motive
`F (Y.ℕ) (x[p]) q` gives `natrec … n : F Y x n` (`gseIndP`); this is the
inner induction (or case analysis) of a double induction.

**Transport.** `J` with an arbitrary base type `A`, in the families
`y ↦ Id ℕ c (t y)` (`gseTrN`) and `y ↦ Id Bool (t y) b` for a literal `b`
(`gseTrB`): from `d : Id ℕ c (t x)` and `e : Id A x y`, a proof of
`Id ℕ c (t y)`. Congruence (`ap`) is the case `d = refl`, transitivity of
`Id ℕ` the case `t = q`. **Ex falso** (`gseExN`): along `e : Id Bool false true`
the function `y ↦ if y then d else c` gives `Id ℕ c d`; and `gseFlip` turns
`Id Bool false true` into `Id Bool true false`.

* `GseFam`, `GseFam2`, `gseIdN`, `gseEqT`, `gseSymF`, `gseArrF`, `gsePi`, and **`gsePi_fam`**,
  `gseArrF_fam`, `gseIdN_fam`, `gseEqT_fam`, `gseSymF_fam`   natural families
* **`gseInd`**, `gseInd_hyp`, **`gseIndP`**   induction into a natural family
* `gseApl`, `gseApPi`, `gseAplA`, `gseT_aplA`, `gseLamA`, `gseT_wkF`   application, abstraction
                                  and weakening at families
* **`gseT_trN`**, **`gseT_trB`**, `gseJCN_at`, `gseJCB_at`   transport by `J`
* **`gseT_exN`**, `gseT_flip`, `gseSelAt`   ex falso
* `gseEqS0`, `gseEqZS`, `gseAtEq`, `gseAtSucc`   `eq (succ a) 0 = false`, `eq 0 (succ a) = false`,
                                  instantiation of `eq` and `succ` bodies
* `gseCongPi`, `gseCongArr`, `gseCongTySub`, `gseCongIfC`, `gseCongWkN`, `gseWkSucc`, `gseWkZero`
                                  congruence and weakening

Not proved here. Only the families listed are shown natural; there is no
general theorem that every type built from natural pieces is natural (each
instance is a Lean proof). Transport is into identity types at `ℕ` and
`Bool` only, the cases used by `GatSelfEqSym`, `GatSelfEqDec` and
`GatSelfEqVar`.
-/
import TreeCalculus.GatSelfEqStep
import TreeCalculus.GatSelfSubNeq

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF

section
variable {g d s x y u t c e a b h z A B A' B' T n m f X Y ct cf : Tm}

/-! ## Typing of the notation -/

theorem gseT_wk (hg : GinT g Con) (hA : GinT A (Ty g)) (hT : GinT T (Ty g)) (ht : GinT t (TmS g T)) :
    GinT (gseWk g A T t) (TmS (ext g A) (tySub (ext g A) g T (pS g A))) :=
  ginT_tmSub (ginT_ext hg hA) hg hT ht (ginT_p hg hA)

theorem gseT_wkN (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gseWkN g A t) (TmS (ext g A) (giNatTy (ext g A))) :=
  gslT_subN (ginT_ext hg hA) hg (ginT_p hg hA) ht

theorem gseT_wkB (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS g (ginBo g))) :
    GinT (gseWkB g A t) (TmS (ext g A) (ginBo (ext g A))) :=
  gslT_subB (ginT_ext hg hA) hg (ginT_p hg hA) ht

theorem gseT_WN (hg : GinT g Con) (ht : GinT t (TmS g (giNatTy g))) :
    GinT (gseWN g t) (TmS (giNE g) (giNatTy (giNE g))) :=
  gseT_wkN hg (ginT_nat hg) ht

theorem gseT_atN (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS (ext g A) (giNatTy (ext g A))))
    (hu : GinT u (TmS g A)) : GinT (gseAtN g A t u) (TmS g (giNatTy g)) :=
  gslT_subN hg (ginT_ext hg hA) (ginT_sg hg hA hu) ht

theorem gseT_atB (hg : GinT g Con) (hA : GinT A (Ty g)) (ht : GinT t (TmS (ext g A) (ginBo (ext g A))))
    (hu : GinT u (TmS g A)) : GinT (gseAtB g A t u) (TmS g (ginBo g)) :=
  gslT_subB hg (ginT_ext hg hA) (ginT_sg hg hA hu) ht

theorem gseT_arr (hg : GinT g Con) (hA : GinT A (Ty g)) (hB : GinT B (Ty g)) : GinT (gseArr g A B) (Ty g) :=
  ginT_pi hg hA (ginT_tySub (ginT_ext hg hA) hg hB (ginT_p hg hA))

theorem gseT_ifN (hg : GinT g Con) (hct : GinT ct (TmS g (giNatTy g))) (hcf : GinT cf (TmS g (giNatTy g)))
    (hb : GinT b (TmS g (ginBo g))) : GinT (gseIfN g ct cf b) (TmS g (giNatTy g)) :=
  ginT_ifC giNatTy ginT_nat ginNatSub hg hct hcf hb

theorem gseT_bLit (hg : GinT g Con) (bl : Bool) : GinT (ginBLit g bl) (TmS g (ginBo g)) := by
  cases bl
  · exact ginT_false hg
  · exact ginT_true hg

/-! ## Congruence -/

theorem gseCongPi (hg : GinT g Con) (hA : GinT A (Ty g)) (e : GinE B B' (Ty (ext g A))) :
    GinE (Examples.TT.piTy g A B) (Examples.TT.piTy g A B') (Ty g) :=
  Derivable.opCong (f := 26) (Δ := Examples.TT.piCtx) (B := Ty (v 0)) (σ := [g, A, B]) (τ := [g, A, B']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl hA) (.argsEqCons e (.argsEqNil .teleNil))))

theorem gseCongExt (hg : GinT g Con) (e : GinE A A' (Ty g)) : GinE (ext g A) (ext g A') Con :=
  Derivable.opCong (f := 14) (Δ := [Con, Ty (v 0)]) (B := Con) (σ := [g, A]) (τ := [g, A']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons e (.argsEqNil .teleNil)))

theorem gseCongP (hg : GinT g Con) (e : GinE A A' (Ty g)) : GinE (pS g A) (pS g A') (Sub (ext g A) g) :=
  Derivable.opCong (f := 15) (Δ := [Con, Ty (v 0)]) (B := Sub (ext (v 0) (v 1)) (v 0)) (σ := [g, A])
    (τ := [g, A']) rfl (.argsEqCons (.refl hg) (.argsEqCons e (.argsEqNil .teleNil)))

/-- Congruence of `B[σ]` in all but the target context. -/
theorem gseCongTySub4 {g' s' : Tm} (hd : GinT d Con) (eg : GinE g g' Con) (eB : GinE B B' (Ty d))
    (es : GinE s s' (Sub g d)) : GinE (tySub g d B s) (tySub g' d B' s') (Ty g) :=
  Derivable.opCong (f := 9) (Δ := [Con, Con, Ty (v 1), Sub (v 0) (v 1)]) (B := Ty (v 0))
    (σ := [g, d, B, s]) (τ := [g', d, B', s']) rfl
    (.argsEqCons eg (.argsEqCons (.refl hd) (.argsEqCons eB (.argsEqCons es (.argsEqNil .teleNil)))))

theorem gseCongTySub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) (eB : GinE B B' (Ty d)) :
    GinE (tySub g d B s) (tySub g d B' s) (Ty g) :=
  gseCongTySub4 hd (.refl hg) eB (.refl hs)

/-- Congruence of the arrow `A → B` in both types. -/
theorem gseCongArr (hg : GinT g Con) (eA : GinE A A' (Ty g)) (eB : GinE B B' (Ty g)) :
    GinE (gseArr g A B) (gseArr g A' B') (Ty g) :=
  Derivable.opCong (f := 26) (Δ := Examples.TT.piCtx) (B := Ty (v 0))
    (σ := [g, A, tySub (ext g A) g B (pS g A)]) (τ := [g, A', tySub (ext g A') g B' (pS g A')]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eA (.argsEqCons
      (gseCongTySub4 hg (gseCongExt hg eA) eB (gseCongP hg eA)) (.argsEqNil .teleNil))))

/-- Congruence of `if` at a closed type `T`, in all three arguments. -/
theorem gseCongIfC {ct' cf' x' : Tm} (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (ect : GinE ct ct' (TmS g (T g))) (ecf : GinE cf cf' (TmS g (T g)))
    (eb : GinE x x' (TmS g (ginBo g))) (hb : GinT x (TmS g (ginBo g))) :
    GinE (Examples.TT.ifTm g (T (Examples.TT.boolE g)) ct cf x)
      (Examples.TT.ifTm g (T (Examples.TT.boolE g)) ct' cf' x') (TmS g (T g)) := by
  have hgB := ginT_ext hg (ginT_bool hg)
  have hC := hT hgB
  have ect' := ginConvEq hg ect (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_true hg))))
  have ecf' := ginConvEq hg ecf (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_false hg))))
  exact ginConvEq hg
    (Derivable.opCong (f := 54) (Δ := Examples.TT.ifCtx)
      (B := TmS (v 0) (tySub (v 0) (Examples.TT.boolE (v 0)) (v 1) (Examples.TT.sgB (v 0) (v 4))))
      (σ := [g, T (Examples.TT.boolE g), ct, cf, x]) (τ := [g, T (Examples.TT.boolE g), ct', cf', x']) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hC) (.argsEqCons ect'
        (.argsEqCons ecf' (.argsEqCons eb (.argsEqNil .teleNil)))))))
    (hTs hg hgB (ginT_sg hg (ginT_bool hg) hb))

theorem gseCongWkN {t' : Tm} (hg : GinT g Con) (hA : GinT A (Ty g)) (e : GinE t t' (TmS g (giNatTy g))) :
    GinE (gseWkN g A t) (gseWkN g A t') (TmS (ext g A) (giNatTy (ext g A))) :=
  ginConvEq (ginT_ext hg hA) (gslCongTmSub (ginT_ext hg hA) hg (ginT_nat hg) (ginT_p hg hA) e)
    (ginNatSub (ginT_ext hg hA) hg (ginT_p hg hA))

theorem gseCongWN {t' : Tm} (hg : GinT g Con) (e : GinE t t' (TmS g (giNatTy g))) :
    GinE (gseWN g t) (gseWN g t') (TmS (giNE g) (giNatTy (giNE g))) :=
  gseCongWkN hg (ginT_nat hg) e

/-- Weakening commutes with `succ`. -/
theorem gseWkSucc (hg : GinT g Con) (hA : GinT A (Ty g)) (hy : GinT y (TmS g (giNatTy g)))
    (e : GinE x (giSucc g y) (TmS g (giNatTy g))) :
    GinE (gseWkN g A x) (giSucc (ext g A) (gseWkN g A y)) (TmS (ext g A) (giNatTy (ext g A))) :=
  (gseCongWkN hg hA e).trans (ginSuccSub (ginT_ext hg hA) hg hy (ginT_p hg hA))

/-- Weakening fixes `0`. -/
theorem gseWkZero (hg : GinT g Con) (hA : GinT A (Ty g)) (e : GinE x (giZero g) (TmS g (giNatTy g))) :
    GinE (gseWkN g A x) (giZero (ext g A)) (TmS (ext g A) (giNatTy (ext g A))) :=
  (gseCongWkN hg hA e).trans (ginZeroSub (ginT_ext hg hA) hg (ginT_p hg hA))

/-! ## Natural families -/

/-- **A natural family of types indexed by a number**: typed, commuting with
substitution, a congruence. -/
structure GseFam (F : Tm → Tm → Tm) : Prop where
  ty : ∀ {g n : Tm}, GinT g Con → GinT n (TmS g (giNatTy g)) → GinT (F g n) (Ty g)
  sub : ∀ {g d s n : Tm}, GinT g Con → GinT d Con → GinT s (Sub g d) → GinT n (TmS d (giNatTy d)) →
    GinE (tySub g d (F d n) s) (F g (tmSub g d (giNatTy d) n s)) (Ty g)
  cong : ∀ {g n n' : Tm}, GinT g Con → GinT n (TmS g (giNatTy g)) → GinE n n' (TmS g (giNatTy g)) →
    GinE (F g n) (F g n') (Ty g)

/-- **A natural family indexed by two numbers.** -/
structure GseFam2 (F : Tm → Tm → Tm → Tm) : Prop where
  ty : ∀ {g a b : Tm}, GinT g Con → GinT a (TmS g (giNatTy g)) → GinT b (TmS g (giNatTy g)) →
    GinT (F g a b) (Ty g)
  sub : ∀ {g d s a b : Tm}, GinT g Con → GinT d Con → GinT s (Sub g d) → GinT a (TmS d (giNatTy d)) →
    GinT b (TmS d (giNatTy d)) →
    GinE (tySub g d (F d a b) s) (F g (tmSub g d (giNatTy d) a s) (tmSub g d (giNatTy d) b s)) (Ty g)
  cong : ∀ {g a b a' b' : Tm}, GinT g Con → GinT a (TmS g (giNatTy g)) → GinT b (TmS g (giNatTy g)) →
    GinE a a' (TmS g (giNatTy g)) → GinE b b' (TmS g (giNatTy g)) → GinE (F g a b) (F g a' b') (Ty g)

end

/-- `Id ℕ a b`, `Id Bool (eq a b) true` and `Id Bool (eq a b) (eq b a)` over `g`. -/
def gseIdN (g a b : Tm) : Tm := giIdTy g (giNatTy g) a b
def gseEqT (g a b : Tm) : Tm := giIdTy g (ginBo g) (ginEqI g a b) (ginTt g)
def gseSymF (g a b : Tm) : Tm := giIdTy g (ginBo g) (ginEqI g a b) (ginEqI g b a)
/-- The arrow `F₁ g a b → F₂ g a b`. -/
def gseArrF (F₁ F₂ : Tm → Tm → Tm → Tm) (g a b : Tm) : Tm := gseArr g (F₁ g a b) (F₂ g a b)
/-- **`Π (b : ℕ). F (g.ℕ) (a[p]) b`**, a family in `a`. -/
def gsePi (F : Tm → Tm → Tm → Tm) (g a : Tm) : Tm :=
  Examples.TT.piTy g (giNatTy g) (F (giNE g) (gseWN g a) (qS g (giNatTy g)))
/-- `Π (a b : ℕ). F a b` over `G`. -/
def gseAll2 (F : Tm → Tm → Tm → Tm) (G : Tm) : Tm :=
  Examples.TT.piTy G (giNatTy G) (gsePi F (giNE G) (qS G (giNatTy G)))

section
variable {g d s x y u t c e a b h z A B T n m f X Y G st : Tm}
variable {F F₁ F₂ : Tm → Tm → Tm → Tm} {F1 : Tm → Tm → Tm}

theorem gseIdN_fam : GseFam2 gseIdN where
  ty := fun hg ha hb => ginT_id hg (ginT_nat hg) ha hb
  sub := fun hg hd hs ha hb => ginS_idSubN hg hd hs ha hb
  cong := fun hg _ _ ea eb => ginCongId hg (ginT_nat hg) ea eb

theorem gseEqT_fam : GseFam2 gseEqT where
  ty := fun hg ha hb => ginT_id hg (ginT_bool hg) (ginT_eq hg ha hb) (ginT_true hg)
  sub := fun hg hd hs ha hb => (gslS_idSubBT hg hd hs (ginT_eq hd ha hb)).trans
    (ginCongId hg (ginT_bool hg) (gslEqSub hg hd hs ha hb) (.refl (ginT_true hg)))
  cong := fun hg ha hb ea eb => ginCongId hg (ginT_bool hg) (gslCongEq hg ha hb ea eb) (.refl (ginT_true hg))

theorem gseSymF_fam : GseFam2 gseSymF where
  ty := fun hg ha hb => ginT_id hg (ginT_bool hg) (ginT_eq hg ha hb) (ginT_eq hg hb ha)
  sub := fun hg hd hs ha hb => (gseS_idSubBB hg hd hs (ginT_eq hd ha hb) (ginT_eq hd hb ha)).trans
    (ginCongId hg (ginT_bool hg) (gslEqSub hg hd hs ha hb) (gslEqSub hg hd hs hb ha))
  cong := fun hg ha hb ea eb =>
    ginCongId hg (ginT_bool hg) (gslCongEq hg ha hb ea eb) (gslCongEq hg hb ha eb ea)

theorem gseArrF_fam (h₁ : GseFam2 F₁) (h₂ : GseFam2 F₂) : GseFam2 (gseArrF F₁ F₂) where
  ty := fun hg ha hb => gseT_arr hg (h₁.ty hg ha hb) (h₂.ty hg ha hb)
  sub := fun hg hd hs ha hb => (gseS_arrSub hg hd hs (h₁.ty hd ha hb) (h₂.ty hd ha hb)).trans
    (gseCongArr hg (h₁.sub hg hd hs ha hb) (h₂.sub hg hd hs ha hb))
  cong := fun hg ha hb ea eb =>
    gseCongArr hg (h₁.cong hg ha hb ea eb) (h₂.cong hg ha hb ea eb)

/-- **`Π (b : ℕ). F a b` is natural in `a`**: substitution passes the binder
by `(Π ℕ B)[σ] = Π ℕ B[σ↑]`, `a[p][σ↑] = a[σ][p]` and `q[σ↑] = q`. -/
theorem gsePi_fam (hF : GseFam2 F) : GseFam (gsePi F) where
  ty := fun hg ha => ginT_pi hg (ginT_nat hg) (hF.ty (ginT_NE hg) (gseT_WN hg ha) (ginT_qN hg))
  sub := fun {g d s a} hg hd hs ha => by
    have hgN := ginT_NE hg
    have hdN := ginT_NE hd
    have hl := gslT_LN hg hd hs
    have hB := hF.ty hdN (gseT_WN hd ha) (ginT_qN hd)
    exact (gseS_piNSub hg hd hs hB).trans (gseCongPi hg (ginT_nat hg)
      ((hF.sub hgN hdN hl (gseT_WN hd ha) (ginT_qN hd)).trans
        (hF.cong hgN (gslT_subN hgN hdN hl (gseT_WN hd ha)) (gslT_subN hgN hdN hl (ginT_qN hd))
          (gseS_wkLiftN hg hd hs ha) (gslS_qLift hg hd hs))))
  cong := fun hg ha e => gseCongPi hg (ginT_nat hg)
    (hF.cong (ginT_NE hg) (gseT_WN hg ha) (ginT_qN hg) (gseCongWN hg e) (.refl (ginT_qN hg)))

/-- `(F X₀ a b)[p₁][p₂] = F X₂ a[p₁][p₂] b[p₁][p₂]` for two weakenings. -/
theorem gseWk2 {A₂ : Tm} (hF : GseFam2 F) (hX : GinT X Con) (hA : GinT A (Ty X))
    (hA₂ : GinT A₂ (Ty (ext X A))) (ha : GinT a (TmS X (giNatTy X))) (hb : GinT b (TmS X (giNatTy X))) :
    GinE (tySub (ext (ext X A) A₂) (ext X A) (tySub (ext X A) X (F X a b) (pS X A)) (pS (ext X A) A₂))
      (F (ext (ext X A) A₂) (gseWkN (ext X A) A₂ (gseWkN X A a)) (gseWkN (ext X A) A₂ (gseWkN X A b)))
      (Ty (ext (ext X A) A₂)) := by
  have hX1 := ginT_ext hX hA
  have hX2 := ginT_ext hX1 hA₂
  exact (gseCongTySub hX2 hX1 (ginT_p hX1 hA₂) (hF.sub hX1 hX (ginT_p hX hA) ha hb)).trans
    (hF.sub hX2 hX1 (ginT_p hX1 hA₂) (gseT_wkN hX hA ha) (gseT_wkN hX hA hb))

/-! ## Induction -/

/-- The motive `F (G.ℕ) q`, the step context `G.ℕ.M`, and the predecessor. -/
def gseM (F1 : Tm → Tm → Tm) (G : Tm) : Tm := F1 (giNE G) (qS G (giNatTy G))
def gseE (F1 : Tm → Tm → Tm) (G : Tm) : Tm := ext (giNE G) (gseM F1 G)
def gsePV (F1 : Tm → Tm → Tm) (G : Tm) : Tm := giPredV G (gseM F1 G)

theorem gseT_M (hF : GseFam F1) (hG : GinT G Con) : GinT (gseM F1 G) (Ty (giNE G)) :=
  hF.ty (ginT_NE hG) (ginT_qN hG)

theorem gseT_E (hF : GseFam F1) (hG : GinT G Con) : GinT (gseE F1 G) Con :=
  ginT_ext (ginT_NE hG) (gseT_M hF hG)

theorem gseT_PV (hF : GseFam F1) (hG : GinT G Con) :
    GinT (gsePV F1 G) (TmS (gseE F1 G) (giNatTy (gseE F1 G))) :=
  ginT_predV hG (gseT_M hF hG)

/-- The induction hypothesis: the last variable of `G.ℕ.M` has type `F m`. -/
theorem gseInd_hyp (hF : GseFam F1) (hG : GinT G Con) :
    GinT (qS (giNE G) (gseM F1 G)) (TmS (gseE F1 G) (F1 (gseE F1 G) (gsePV F1 G))) :=
  ginConv (gseT_E hF hG) (ginT_q (ginT_NE hG) (gseT_M hF hG))
    (hF.sub (gseT_E hF hG) (ginT_NE hG) (ginT_p (ginT_NE hG) (gseT_M hF hG)) (ginT_qN hG))

/-- **Induction into a natural family**: `natrec M z s n : F G n`. -/
theorem gseInd (hF : GseFam F1) (hG : GinT G Con) (hz : GinT z (TmS G (F1 G (giZero G))))
    (hs : GinT st (TmS (gseE F1 G) (F1 (gseE F1 G) (giSucc (gseE F1 G) (gsePV F1 G)))))
    (hn : GinT n (TmS G (giNatTy G))) : GinT (giRec G (gseM F1 G) z st n) (TmS G (F1 G n)) := by
  have hGN := ginT_NE hG
  have hM := gseT_M hF hG
  have hE := gseT_E hF hG
  have q2 : ∀ {u : Tm}, GinT u (TmS G (giNatTy G)) → GinE (giRecTyN G (gseM F1 G) u) (F1 G u) (Ty G) :=
    fun hu => (hF.sub hG hGN (ginT_sgN hG hu) (ginT_qN hG)).trans
      (hF.cong hG (gslT_subN hG hGN (ginT_sgN hG hu) (ginT_qN hG)) (ginS_qN hG hu))
  have q3 : GinE (giRecTyS G (gseM F1 G)) (F1 (gseE F1 G) (giSucc (gseE F1 G) (gsePV F1 G))) (Ty (gseE F1 G)) :=
    (hF.sub hE hGN (ginT_stepS hG hM) (ginT_qN hG)).trans
      (hF.cong hE (gslT_subN hE hGN (ginT_stepS hG hM) (ginT_qN hG)) (ginS_qStep hG hM))
  exact ginConv hG (ginT_rec hG hM (ginConv hG hz (.symm (q2 (ginT_zero hG)))) (ginConv hE hs (.symm q3)) hn)
    (q2 hn)

/-- The motive `F (Y.ℕ) (x[p]) q` of an induction with a parameter `x`, its step
context, the parameter there (`x[p][p]`) and the predecessor. -/
def gseMP (F : Tm → Tm → Tm → Tm) (Y x : Tm) : Tm := F (giNE Y) (gseWN Y x) (qS Y (giNatTy Y))
def gseEP (F : Tm → Tm → Tm → Tm) (Y x : Tm) : Tm := ext (giNE Y) (gseMP F Y x)
def gseXW (F : Tm → Tm → Tm → Tm) (Y x : Tm) : Tm := gseWkN (giNE Y) (gseMP F Y x) (gseWN Y x)
def gsePVP (F : Tm → Tm → Tm → Tm) (Y x : Tm) : Tm := giPredV Y (gseMP F Y x)

theorem gseT_MP (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (gseMP F Y x) (Ty (giNE Y)) := hF.ty (ginT_NE hY) (gseT_WN hY hx) (ginT_qN hY)

theorem gseT_EP (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (gseEP F Y x) Con := ginT_ext (ginT_NE hY) (gseT_MP hF hY hx)

theorem gseT_XW (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (gseXW F Y x) (TmS (gseEP F Y x) (giNatTy (gseEP F Y x))) :=
  gseT_wkN (ginT_NE hY) (gseT_MP hF hY hx) (gseT_WN hY hx)

theorem gseT_PVP (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (gsePVP F Y x) (TmS (gseEP F Y x) (giNatTy (gseEP F Y x))) :=
  ginT_predV hY (gseT_MP hF hY hx)

theorem gseIndP_hyp (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y))) :
    GinT (qS (giNE Y) (gseMP F Y x)) (TmS (gseEP F Y x) (F (gseEP F Y x) (gseXW F Y x) (gsePVP F Y x))) :=
  ginConv (gseT_EP hF hY hx) (ginT_q (ginT_NE hY) (gseT_MP hF hY hx))
    (hF.sub (gseT_EP hF hY hx) (ginT_NE hY) (ginT_p (ginT_NE hY) (gseT_MP hF hY hx)) (gseT_WN hY hx)
      (ginT_qN hY))

/-- **Induction with a parameter**: `natrec (F (Y.ℕ) (x[p]) q) z s n : F Y x n`. -/
theorem gseIndP (hF : GseFam2 F) (hY : GinT Y Con) (hx : GinT x (TmS Y (giNatTy Y)))
    (hz : GinT z (TmS Y (F Y x (giZero Y))))
    (hs : GinT st (TmS (gseEP F Y x) (F (gseEP F Y x) (gseXW F Y x) (giSucc (gseEP F Y x) (gsePVP F Y x)))))
    (hn : GinT n (TmS Y (giNatTy Y))) : GinT (giRec Y (gseMP F Y x) z st n) (TmS Y (F Y x n)) := by
  have hYN := ginT_NE hY
  have hN := gseT_MP hF hY hx
  have hE := gseT_EP hF hY hx
  have hxw := gseT_WN hY hx
  have q2 : ∀ {u : Tm}, GinT u (TmS Y (giNatTy Y)) → GinE (giRecTyN Y (gseMP F Y x) u) (F Y x u) (Ty Y) :=
    fun hu => (hF.sub hY hYN (ginT_sgN hY hu) hxw (ginT_qN hY)).trans
      (hF.cong hY (gslT_subN hY hYN (ginT_sgN hY hu) hxw) (gslT_subN hY hYN (ginT_sgN hY hu) (ginT_qN hY))
        (gseS_wkSgN hY (ginT_nat hY) hx hu) (ginS_qN hY hu))
  have hst := ginT_stepS hY hN
  have q3 : GinE (giRecTyS Y (gseMP F Y x))
      (F (gseEP F Y x) (gseXW F Y x) (giSucc (gseEP F Y x) (gsePVP F Y x))) (Ty (gseEP F Y x)) :=
    (hF.sub hE hYN hst hxw (ginT_qN hY)).trans
      (hF.cong hE (gslT_subN hE hYN hst hxw) (gslT_subN hE hYN hst (ginT_qN hY))
        (gseS_wkStepN hY hN hx) (ginS_qStep hY hN))
  exact ginConv hY (ginT_rec hY hN (ginConv hY hz (.symm (q2 (ginT_zero hY)))) (ginConv hE hs (.symm q3)) hn)
    (q2 hn)

/-! ## Application, abstraction, weakening -/

/-- `f · b` for `f : Π (b : ℕ). F (a[p]) b`. -/
def gseApl (F : Tm → Tm → Tm → Tm) (X a f b : Tm) : Tm :=
  Examples.TT.aplTm X (giNatTy X) (F (giNE X) (gseWN X a) (qS X (giNatTy X))) f b
/-- `f · u` and `λ t` at an arrow `A → B`. -/
def gseAplA (X A B f u : Tm) : Tm := Examples.TT.aplTm X A (tySub (ext X A) X B (pS X A)) f u
def gseLamA (X A B t : Tm) : Tm := Examples.TT.lamTm X A (tySub (ext X A) X B (pS X A)) t

theorem gseApPi (hF : GseFam2 F) (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X)))
    (hf : GinT f (TmS X (gsePi F X a))) (hb : GinT b (TmS X (giNatTy X))) :
    GinT (gseApl F X a f b) (TmS X (F X a b)) := by
  have hXN := ginT_NE hX
  have hs := ginT_sgN hX hb
  exact ginConv hX (ginT_apl hX (ginT_nat hX) (hF.ty hXN (gseT_WN hX ha) (ginT_qN hX)) hf hb)
    ((hF.sub hX hXN hs (gseT_WN hX ha) (ginT_qN hX)).trans
      (hF.cong hX (gslT_subN hX hXN hs (gseT_WN hX ha)) (gslT_subN hX hXN hs (ginT_qN hX))
        (gseS_wkSgN hX (ginT_nat hX) ha hb) (ginS_qN hX hb)))

theorem gseT_aplA (hX : GinT X Con) (hA : GinT A (Ty X)) (hB : GinT B (Ty X))
    (hf : GinT f (TmS X (gseArr X A B))) (hu : GinT u (TmS X A)) : GinT (gseAplA X A B f u) (TmS X B) :=
  ginConv hX (ginT_apl hX hA (ginT_tySub (ginT_ext hX hA) hX hB (ginT_p hX hA)) hf hu)
    (gseS_tyWkSg hX hA hB hu)

theorem gseT_lamA (hX : GinT X Con) (hA : GinT A (Ty X)) (hB : GinT B (Ty X))
    (ht : GinT t (TmS (ext X A) (tySub (ext X A) X B (pS X A)))) : GinT (gseLamA X A B t) (TmS X (gseArr X A B)) :=
  ginT_lam hX hA (ginT_tySub (ginT_ext hX hA) hX hB (ginT_p hX hA)) ht

/-- Weakening a term of a natural family. -/
theorem gseT_wkF (hF : GseFam F1) (hX : GinT X Con) (hA : GinT A (Ty X)) (ha : GinT a (TmS X (giNatTy X)))
    (hh : GinT h (TmS X (F1 X a))) :
    GinT (gseWk X A (F1 X a) h) (TmS (ext X A) (F1 (ext X A) (gseWkN X A a))) :=
  ginConv (ginT_ext hX hA) (gseT_wk hX hA (hF.ty hX ha) hh) (hF.sub (ginT_ext hX hA) hX (ginT_p hX hA) ha)

/-! ## Transport by `J` -/

theorem gseT_IdM (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A)) :
    GinT (giIdM X A x) (Ty (ext X A)) := by
  have hXA := ginT_ext hX hA
  exact ginT_id hXA (ginT_tySub hXA hX hA (ginT_p hX hA)) (ginT_tmSub hXA hX hA hx (ginT_p hX hA))
    (ginT_q hX hA)

theorem gseT_JE (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A)) : GinT (giJE X A x) Con :=
  ginT_ext (ginT_ext hX hA) (gseT_IdM hX hA hx)

theorem gseT_JS (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A)) (hy : GinT y (TmS X A))
    (he : GinT e (TmS X (giIdTy X A x y))) : GinT (giJS X A x y e) (Sub X (giJE X A x)) :=
  ginT_pair hX (ginT_ext hX hA) (gseT_IdM hX hA hx) (ginT_sg hX hA hy)
    (ginConv hX he (.symm (gseS_idMA hX hA hx hy)))

/-- The motive `Id ℕ (c[p][p]) (t[p])` over `X.A.Id(A[p], x[p], q)`, and transport in it. -/
def gseJCN (X A x c t : Tm) : Tm :=
  giIdTy (giJE X A x) (giNatTy (giJE X A x)) (gseJW X A x (gseWkN X A c)) (gseJW X A x t)
def gseTrN (X A x c t d y e : Tm) : Tm := giJ X A x (gseJCN X A x c t) d y e

theorem gseJCN_at (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (giNatTy X))) (ht : GinT t (TmS (ext X A) (giNatTy (ext X A))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinE (giJTy X A x (gseJCN X A x c t) y e) (giIdTy X (giNatTy X) c (gseAtN X A t y)) (Ty X) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  exact (ginS_idSubN hX (ginT_ext hXA hI) (gseT_JS hX hA hx hy he) (gseT_wkN hXA hI (gseT_wkN hX hA hc))
      (gseT_wkN hXA hI ht)).trans
    (ginCongId hX (ginT_nat hX) (gseS_jConstN hX hA hx hc hy he) (gseS_jBodyN hX hA hx ht hy he))

/-- **Transport in `y ↦ Id ℕ c (t y)`**: from `d : Id ℕ c (t x)` and `e : Id A x y`,
`J … d y e : Id ℕ c (t y)`. -/
theorem gseT_trN (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (hc : GinT c (TmS X (giNatTy X))) (ht : GinT t (TmS (ext X A) (giNatTy (ext X A))))
    (hd : GinT d (TmS X (giIdTy X (giNatTy X) c (gseAtN X A t x))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinT (gseTrN X A x c t d y e) (TmS X (giIdTy X (giNatTy X) c (gseAtN X A t y))) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  have hJ := ginT_ext hXA hI
  have hC : GinT (gseJCN X A x c t) (Ty (giJE X A x)) :=
    ginT_id hJ (ginT_nat hJ) (gseT_wkN hXA hI (gseT_wkN hX hA hc)) (gseT_wkN hXA hI ht)
  exact ginConv hX
    (ginT_J hX hA hx hC (ginConv hX hd (.symm (gseJCN_at hX hA hx hc ht hx (ginT_refl hX hA hx)))) hy he)
    (gseJCN_at hX hA hx hc ht hy he)

/-- `(Id Bool y b)[σ] = Id Bool y[σ] b` for a literal `b`. -/
theorem gseIdLitSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d))
    (hy : GinT y (TmS d (ginBo d))) (bl : Bool) :
    GinE (tySub g d (giIdTy d (ginBo d) y (ginBLit d bl)) s)
      (giIdTy g (ginBo g) (tmSub g d (ginBo d) y s) (ginBLit g bl)) (Ty g) := by
  cases bl
  · exact gslS_idSubBF hg hd hs hy
  · exact gslS_idSubBT hg hd hs hy

/-- The motive `Id Bool (t[p]) b` for a literal `b`, and transport in it. -/
def gseJCB (X A x t : Tm) (bl : Bool) : Tm :=
  giIdTy (giJE X A x) (ginBo (giJE X A x)) (gseJWB X A x t) (ginBLit (giJE X A x) bl)
def gseTrB (X A x t : Tm) (bl : Bool) (d y e : Tm) : Tm := giJ X A x (gseJCB X A x t bl) d y e

theorem gseJCB_at (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (ht : GinT t (TmS (ext X A) (ginBo (ext X A)))) (bl : Bool)
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinE (giJTy X A x (gseJCB X A x t bl) y e) (giIdTy X (ginBo X) (gseAtB X A t y) (ginBLit X bl)) (Ty X) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  exact (gseIdLitSub hX (ginT_ext hXA hI) (gseT_JS hX hA hx hy he) (gseT_wkB hXA hI ht) bl).trans
    (ginCongId hX (ginT_bool hX) (gseS_jBodyB hX hA hx ht hy he) (.refl (gseT_bLit hX bl)))

/-- **Transport in `y ↦ Id Bool (t y) b`**. -/
theorem gseT_trB (hX : GinT X Con) (hA : GinT A (Ty X)) (hx : GinT x (TmS X A))
    (ht : GinT t (TmS (ext X A) (ginBo (ext X A)))) (bl : Bool)
    (hd : GinT d (TmS X (giIdTy X (ginBo X) (gseAtB X A t x) (ginBLit X bl))))
    (hy : GinT y (TmS X A)) (he : GinT e (TmS X (giIdTy X A x y))) :
    GinT (gseTrB X A x t bl d y e) (TmS X (giIdTy X (ginBo X) (gseAtB X A t y) (ginBLit X bl))) := by
  have hXA := ginT_ext hX hA
  have hI := gseT_IdM hX hA hx
  have hJ := ginT_ext hXA hI
  have hC : GinT (gseJCB X A x t bl) (Ty (giJE X A x)) :=
    ginT_id hJ (ginT_bool hJ) (gseT_wkB hXA hI ht) (gseT_bLit hJ bl)
  exact ginConv hX
    (ginT_J hX hA hx hC (ginConv hX hd (.symm (gseJCB_at hX hA hx ht bl hx (ginT_refl hX hA hx)))) hy he)
    (gseJCB_at hX hA hx ht bl hy he)

/-! ## Ex falso -/

/-- `if q then d[p] else c[p] : ℕ` over `X.Bool`, and its value at `false`. -/
def gseSel (X c d : Tm) : Tm :=
  gseIfN (Examples.TT.boolE X) (gseWkN X (ginBo X) d) (gseWkN X (ginBo X) c) (qS X (ginBo X))
def gseSelF (X c d : Tm) : Tm := gseAtN X (ginBo X) (gseSel X c d) (ginFf X)
/-- **Ex falso**: from `e : Id Bool false true`, `J` gives `Id ℕ c d`. -/
def gseExN (X c d e : Tm) : Tm :=
  gseTrN X (ginBo X) (ginFf X) (gseSelF X c d) (gseSel X c d) (giRefl X (giNatTy X) (gseSelF X c d))
    (ginTt X) e

theorem gseT_sel (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hd : GinT d (TmS X (giNatTy X))) :
    GinT (gseSel X c d) (TmS (Examples.TT.boolE X) (giNatTy (Examples.TT.boolE X))) :=
  gseT_ifN (ginT_ext hX (ginT_bool hX)) (gseT_wkN hX (ginT_bool hX) hd) (gseT_wkN hX (ginT_bool hX) hc)
    (ginT_qB hX)

/-- `(if q then d[p] else c[p])[⟨u⟩] = if u then d else c`. -/
theorem gseSelAt (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hd : GinT d (TmS X (giNatTy X)))
    (hu : GinT u (TmS X (ginBo X))) :
    GinE (gseAtN X (ginBo X) (gseSel X c d) u) (gseIfN X d c u) (TmS X (giNatTy X)) := by
  have hB := ginT_bool hX
  have hXB : GinT (Examples.TT.boolE X) Con := ginT_ext hX hB
  have hs := ginT_sg hX hB hu
  exact (gseS_ifSubN hX hXB hs (gseT_wkN hX hB hd) (gseT_wkN hX hB hc) (ginT_qB hX)).trans
    (gseCongIfC giNatTy ginT_nat ginNatSub hX (gseS_wkSgN hX hB hd hu) (gseS_wkSgN hX hB hc hu)
      (gseS_qB hX hu) (gslT_subB hX hXB hs (ginT_qB hX)))

theorem gseT_exN (hX : GinT X Con) (hc : GinT c (TmS X (giNatTy X))) (hd : GinT d (TmS X (giNatTy X)))
    (he : GinT e (TmS X (giIdTy X (ginBo X) (ginFf X) (ginTt X)))) :
    GinT (gseExN X c d e) (TmS X (giIdTy X (giNatTy X) c d)) := by
  have hB := ginT_bool hX
  have hSel := gseT_sel hX hc hd
  have hF := gseT_atN hX hB hSel (ginT_false hX)
  have h1 := gseT_trN hX hB (ginT_false hX) hF hSel (ginT_refl hX (ginT_nat hX) hF) (ginT_true hX) he
  have eF := (gseSelAt hX hc hd (ginT_false hX)).trans (gseS_ifFalseN hX hd hc)
  have eT := (gseSelAt hX hc hd (ginT_true hX)).trans (gseS_ifTrueN hX hd hc)
  exact ginConv hX h1 (ginCongId hX (ginT_nat hX) eF eT)

/-- `J` along `e : Id Bool false true` in `y ↦ Id Bool y false`: `Id Bool true false`. -/
def gseFlip (X e : Tm) : Tm :=
  gseTrB X (ginBo X) (ginFf X) (qS X (ginBo X)) false (giRefl X (ginBo X) (ginFf X)) (ginTt X) e

theorem gseT_flip (hX : GinT X Con) (he : GinT e (TmS X (giIdTy X (ginBo X) (ginFf X) (ginTt X)))) :
    GinT (gseFlip X e) (TmS X (giIdTy X (ginBo X) (ginTt X) (ginFf X))) := by
  have hB := ginT_bool hX
  have hq := ginT_qB hX
  have hd : GinT (giRefl X (ginBo X) (ginFf X))
      (TmS X (giIdTy X (ginBo X) (gseAtB X (ginBo X) (qS X (ginBo X)) (ginFf X)) (ginBLit X false))) :=
    ginConv hX (ginT_refl hX hB (ginT_false hX))
      (ginCongId hX hB (.symm (gseS_qB hX (ginT_false hX))) (.refl (ginT_false hX)))
  exact ginConv hX (gseT_trB hX hB (ginT_false hX) hq false hd (ginT_true hX) he)
    (ginCongId hX hB (gseS_qB hX (ginT_true hX)) (.refl (ginT_false hX)))

/-! ## Computation of `eq` and of bodies at a point -/

/-- **`eq (succ a) 0 = false`**, judgemental. -/
theorem gseEqS0 (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) :
    GinE (ginEqI X (giSucc X a) (giZero X)) (ginFf X) (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hF := ginT_eqF hX ha
  have h0 := ginT_zero hX
  have hτ : GinT (pair X (giNE X) (ginNB (giNE X)) (giSgN X a) (ginEqFI X a)) (Sub X (ginEH X)) :=
    ginT_pair hX hXN (ginT_NB hXN) (ginT_sgN hX ha)
      (ginConv hX hF (.symm (ginNBSub hX hXN (ginT_sgN hX ha))))
  have hr : GinT (tmSub X (ginEH X) (ginNB (ginEH X)) (ginER X)
      (pair X (giNE X) (ginNB (giNE X)) (giSgN X a) (ginEqFI X a))) (TmS X (ginNB X)) :=
    ginConv hX (ginT_tmSub hX (gslT_EH hX) (ginT_NB (gslT_EH hX)) (gslT_ER hX) hτ)
      (ginNBSub hX (gslT_EH hX) hτ)
  have hrec := ginT_aplC Examples.TT.boolTy ginBoolSub hX (ginT_bool hXN) hr (ginT_pred hX h0)
  have e1 := gslCongApl hX (gslS_recSucc hX (ginT_eqBase hX) (ginT_eqStep hX) ha) (.refl h0) h0
  have e2 := gslStepApp hX hX hτ h0
  have e3 := gslCongIf hX (.refl (ginT_false hX)) (.refl hrec) (gslS_isZeroZero hX) (ginT_isZero hX h0)
  exact e1.trans (e2.trans (e3.trans (gseS_ifTrueB hX (ginT_false hX) hrec)))

/-- `eq 0 (succ a) = false`. -/
theorem gseEqZS (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) :
    GinE (ginEqI X (giZero X) (giSucc X a)) (ginFf X) (TmS X (ginBo X)) :=
  (gslEqZL hX (ginT_succ hX ha)).trans (gslS_isZeroSucc hX ha)

/-- `eq (a[p]) q : Bool` over `X.ℕ`, and its value at `u`. -/
def gseEqA (X a : Tm) : Tm := ginEqI (giNE X) (gseWN X a) (qS X (giNatTy X))

theorem gseT_eqA (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) :
    GinT (gseEqA X a) (TmS (giNE X) (ginBo (giNE X))) :=
  ginT_eq (ginT_NE hX) (gseT_WN hX ha) (ginT_qN hX)

theorem gseAtEq (hX : GinT X Con) (ha : GinT a (TmS X (giNatTy X))) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtB X (giNatTy X) (gseEqA X a) u) (ginEqI X a u) (TmS X (ginBo X)) := by
  have hXN := ginT_NE hX
  have hs := ginT_sgN hX hu
  exact (gslEqSub hX hXN hs (gseT_WN hX ha) (ginT_qN hX)).trans
    (gslCongEq hX (gslT_subN hX hXN hs (gseT_WN hX ha)) (gslT_subN hX hXN hs (ginT_qN hX))
      (gseS_wkSgN hX (ginT_nat hX) ha hu) (ginS_qN hX hu))

/-- `succ q : ℕ` over `X.ℕ`, and its value at `u`. -/
def gseSq (X : Tm) : Tm := giSucc (giNE X) (qS X (giNatTy X))

theorem gseT_sq (hX : GinT X Con) : GinT (gseSq X) (TmS (giNE X) (giNatTy (giNE X))) :=
  ginT_succ (ginT_NE hX) (ginT_qN hX)

theorem gseAtSucc (hX : GinT X Con) (hu : GinT u (TmS X (giNatTy X))) :
    GinE (gseAtN X (giNatTy X) (gseSq X) u) (giSucc X u) (TmS X (giNatTy X)) :=
  (ginSuccSub hX (ginT_NE hX) (ginT_qN hX) (ginT_sgN hX hu)).trans (ginCongSucc hX (ginS_qN hX hu))

end

end Gat
end TreeCalculus
