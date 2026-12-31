/-
# The self-describing loop, stage 2: typing rules of `giPres` as theorems

Derivations in `giPres` assembled in Lean rather than found by the rewriting
elaborator inside the kernel. Running the elaborator on a whole closed term
under `decide +kernel` costs minutes (`GatSelfDemo`'s typing of the stage 1
functions took 220 to 540 seconds each), because each conversion it inserts
re-types the subterms it rewrites. Here the typing rules of the symbols of
`giPres` are proved once as theorems about `Derivable` (each is one use of a
rule of `Derivable` with its premises), together with the substitution laws
of the "closed" types `ℕ`, `Bool`, `Σ ℕ ℕ`, `Π ℕ Bool` (types that every
substitution fixes). A derivation of a large judgement is then a Lean proof
built from these, which the kernel checks in time linear in its size.

Two of the substitution laws, `(Σ ℕ ℕ)[σ] = Σ ℕ ℕ` and `(Π ℕ Bool)[σ] = Π ℕ Bool`,
are found by the elaborator on a judgement whose context holds variables
(`Γ Δ : Con, σ : Sub Γ Δ`), checked by `check` in the kernel (a few seconds),
and then instantiated: substitution is admissible (`gm_subst_derivable`), so
a judgement derived over variables holds for all terms of the right sorts
(`ginInst`).

* `GinT`, `GinE`                  `[] ⊢ t : A` and `[] ⊢ s = t : A` in `giPres`
* `ginInst`                       instantiating a judgement derived over variables
* `ginT_emp`, `ginT_ext`, `ginT_p`, `ginT_q`, `ginT_tySub`, `ginT_tmSub`, `ginT_comp`,
  `ginT_pair`, `ginT_sg`, `ginT_nat`, `ginT_zero`, `ginT_succ`, `ginT_rec`, `ginT_bool`,
  `ginT_true`, `ginT_false`, `ginT_if`, `ginT_pi`, `ginT_lam`, `ginT_apl`, `ginT_sgTy`,
  `ginT_pr`, `ginT_fst`, `ginT_snd`, `ginT_id`, `ginT_refl`, `ginT_J`
                                  the typing rule of each symbol
* `ginConv`, `ginConvEq`          conversion along an equation of types
* `ginNatSub`, `ginBoolSub`, `ginSTSub`, `ginNBSub`   the closed types are fixed by substitution
* `ginT_stepS`, **`ginT_recC`**, **`ginT_ifC`**, `ginT_aplC`   `natrec`, `if` and application
                                  at a closed type, with the conversions inserted
* `ginT_num`, `ginNumSub`         numerals, fixed by substitution
* `ginCongSucc`, `ginCongId`, `ginCongRecC`, `ginCongIfC`, `ginZeroSub`, `ginSuccSub`
                                  congruence rules and the substitution laws of `0`, `succ`

Not proved here. Nothing about the elaborator; the derivations here do not
use it except for the two substitution laws named above.
-/
import TreeCalculus.GatSelfCheckOdd

namespace TreeCalculus
namespace Gat

open Examples Examples.CwF


/-- `[] ⊢ t : A` in `giPres`. -/
abbrev GinT (t : Tm) (A : Srt) : Prop := Derivable giPres (.tm [] t A)
/-- `[] ⊢ s = t : A` in `giPres`. -/
abbrev GinE (s t : Tm) (A : Srt) : Prop := Derivable giPres (.tmEq [] s t A)

/-- **Instantiation**: a judgement derived over variables holds at every
closed instance whose entries have the right sorts. -/
theorem ginInst {J : Judgement} (h : Derivable giPres J) (hJ : gmSubOK J) (σ : List Tm)
    (hσ : Derivable giPres (.args [] σ σ (gmJCtx J))) : Derivable giPres (gmJSub [] σ J) :=
  gm_subst_derivable giPres_scoped hJ h hσ

/-! ## The typing rules of the symbols -/

section
variable {g d t a b c s u x y e f cz cs n ct cf : Tm}

theorem ginT_emp : GinT Examples.TT.emp Con := giEmp_tm

theorem ginT_ext (hg : GinT g Con) (ha : GinT a (Ty g)) : GinT (ext g a) Con :=
  Derivable.op (f := 14) (Δ := [Con, Ty (v 0)]) (B := Con) (σ := [g, a]) rfl
    (.argsCons hg (.argsCons ha (.argsNil .teleNil)))

theorem ginT_p (hg : GinT g Con) (ha : GinT a (Ty g)) : GinT (pS g a) (Sub (ext g a) g) :=
  Derivable.op (f := 15) (Δ := [Con, Ty (v 0)]) (B := Sub (ext (v 0) (v 1)) (v 0)) (σ := [g, a])
    rfl (.argsCons hg (.argsCons ha (.argsNil .teleNil)))

theorem ginT_q (hg : GinT g Con) (ha : GinT a (Ty g)) :
    GinT (qS g a) (TmS (ext g a) (tySub (ext g a) g a (pS g a))) :=
  Derivable.op (f := 16) (Δ := [Con, Ty (v 0)])
    (B := TmS (ext (v 0) (v 1)) (tySub (ext (v 0) (v 1)) (v 0) (v 1) (pS (v 0) (v 1))))
    (σ := [g, a]) rfl (.argsCons hg (.argsCons ha (.argsNil .teleNil)))

theorem ginT_tySub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d))
    (hs : GinT s (Sub g d)) : GinT (tySub g d a s) (Ty g) :=
  Derivable.op (f := 9) (Δ := [Con, Con, Ty (v 1), Sub (v 0) (v 1)]) (B := Ty (v 0))
    (σ := [g, d, a, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hs (.argsNil .teleNil)))))

theorem ginT_tmSub (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d))
    (ht : GinT t (TmS d a)) (hs : GinT s (Sub g d)) :
    GinT (tmSub g d a t s) (TmS g (tySub g d a s)) :=
  Derivable.op (f := 12) (Δ := [Con, Con, Ty (v 1), TmS (v 1) (v 2), Sub (v 0) (v 1)])
    (B := TmS (v 0) (tySub (v 0) (v 1) (v 2) (v 4))) (σ := [g, d, a, t, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons ht (.argsCons hs (.argsNil .teleNil))))))

theorem ginT_comp (hg : GinT g Con) (hd : GinT d Con) (he : GinT e Con)
    (hs : GinT s (Sub g d)) (hu : GinT u (Sub d e)) : GinT (compS g d e s u) (Sub g e) :=
  Derivable.op (f := 5) (Δ := [Con, Con, Con, Sub (v 0) (v 1), Sub (v 1) (v 2)])
    (B := Sub (v 0) (v 2)) (σ := [g, d, e, s, u]) rfl
    (.argsCons hg (.argsCons hd (.argsCons he (.argsCons hs (.argsCons hu (.argsNil .teleNil))))))

theorem ginT_pair (hg : GinT g Con) (hd : GinT d Con) (ha : GinT a (Ty d))
    (hs : GinT s (Sub g d)) (ht : GinT t (TmS g (tySub g d a s))) :
    GinT (pair g d a s t) (Sub g (ext d a)) :=
  Derivable.op (f := 17) (Δ := pairCtx) (B := Sub (v 0) (ext (v 1) (v 2))) (σ := [g, d, a, s, t])
    rfl
    (.argsCons hg (.argsCons hd (.argsCons ha (.argsCons hs (.argsCons ht (.argsNil .teleNil))))))

theorem ginT_sg (hg : GinT g Con) (ha : GinT a (Ty g)) (hu : GinT u (TmS g a)) :
    GinT (Examples.TT.sgS g a u) (Sub g (ext g a)) :=
  Derivable.op (f := 35) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1)]) (B := Sub (v 0) Examples.TT.e01)
    (σ := [g, a, u]) rfl (.argsCons hg (.argsCons ha (.argsCons hu (.argsNil .teleNil))))

theorem ginT_nat (hg : GinT g Con) : GinT (giNatTy g) (Ty g) :=
  Derivable.op (f := 73) (Δ := [Con]) (B := Ty (v 0)) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem ginT_zero (hg : GinT g Con) : GinT (giZero g) (TmS g (giNatTy g)) :=
  Derivable.op (f := 75) (Δ := [Con]) (B := TmS (v 0) (giNatTy (v 0))) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem ginT_succ (hg : GinT g Con) (hn : GinT n (TmS g (giNatTy g))) :
    GinT (giSucc g n) (TmS g (giNatTy g)) :=
  Derivable.op (f := 76) (Δ := [Con, TmS (v 0) (giNatTy (v 0))]) (B := TmS (v 0) (giNatTy (v 0)))
    (σ := [g, n]) rfl (.argsCons hg (.argsCons hn (.argsNil .teleNil)))

theorem ginT_rec (hg : GinT g Con) (hc : GinT c (Ty (giNE g)))
    (hz : GinT cz (TmS g (giRecTyZ g c))) (hs : GinT cs (TmS (ext (giNE g) c) (giRecTyS g c)))
    (hn : GinT n (TmS g (giNatTy g))) : GinT (giRec g c cz cs n) (TmS g (giRecTyN g c n)) :=
  Derivable.op (f := 79) (Δ := giRecCtx) (B := TmS (v 0) (giRecTyN (v 0) (v 1) (v 4)))
    (σ := [g, c, cz, cs, n]) rfl
    (.argsCons hg (.argsCons hc (.argsCons hz (.argsCons hs (.argsCons hn (.argsNil .teleNil))))))

theorem ginT_bool (hg : GinT g Con) : GinT (Examples.TT.boolTy g) (Ty g) :=
  Derivable.op (f := 48) (Δ := [Con]) (B := Ty (v 0)) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem ginT_true (hg : GinT g Con) : GinT (Examples.TT.trueTm g) (TmS g (Examples.TT.boolTy g)) :=
  Derivable.op (f := 50) (Δ := [Con]) (B := TmS (v 0) (Examples.TT.boolTy (v 0))) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem ginT_false (hg : GinT g Con) : GinT (Examples.TT.falseTm g) (TmS g (Examples.TT.boolTy g)) :=
  Derivable.op (f := 51) (Δ := [Con]) (B := TmS (v 0) (Examples.TT.boolTy (v 0))) (σ := [g]) rfl
    (.argsCons hg (.argsNil .teleNil))

theorem ginT_if (hg : GinT g Con) (hc : GinT c (Ty (Examples.TT.boolE g)))
    (ht : GinT ct (TmS g (tySub g (Examples.TT.boolE g) c (Examples.TT.sgB g (Examples.TT.trueTm g)))))
    (hf : GinT cf (TmS g (tySub g (Examples.TT.boolE g) c (Examples.TT.sgB g (Examples.TT.falseTm g)))))
    (hb : GinT b (TmS g (Examples.TT.boolTy g))) :
    GinT (Examples.TT.ifTm g c ct cf b) (TmS g (tySub g (Examples.TT.boolE g) c (Examples.TT.sgB g b))) :=
  Derivable.op (f := 54) (Δ := Examples.TT.ifCtx)
    (B := TmS (v 0) (tySub (v 0) (Examples.TT.boolE (v 0)) (v 1) (Examples.TT.sgB (v 0) (v 4))))
    (σ := [g, c, ct, cf, b]) rfl
    (.argsCons hg (.argsCons hc (.argsCons ht (.argsCons hf (.argsCons hb (.argsNil .teleNil))))))

theorem ginT_pi (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a))) :
    GinT (Examples.TT.piTy g a b) (Ty g) :=
  Derivable.op (f := 26) (Δ := Examples.TT.piCtx) (B := Ty (v 0)) (σ := [g, a, b]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsNil .teleNil))))

theorem ginT_lam (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (ht : GinT t (TmS (ext g a) b)) :
    GinT (Examples.TT.lamTm g a b t) (TmS g (Examples.TT.piTy g a b)) :=
  Derivable.op (f := 27) (Δ := Examples.TT.piCtx ++ [TmS Examples.TT.e01 (v 2)])
    (B := TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2))) (σ := [g, a, b, t]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons ht (.argsNil .teleNil)))))

theorem ginT_apl (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (hf : GinT f (TmS g (Examples.TT.piTy g a b))) (hu : GinT u (TmS g a)) :
    GinT (Examples.TT.aplTm g a b f u) (TmS g (tySub g (ext g a) b (Examples.TT.sgS g a u))) :=
  Derivable.op (f := 37)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.piTy (v 0) (v 1) (v 2)), TmS (v 0) (v 1)])
    (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 4))))
    (σ := [g, a, b, f, u]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons hf (.argsCons hu (.argsNil .teleNil))))))

theorem ginT_sgTy (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a))) :
    GinT (Examples.TT.sgTy g a b) (Ty g) :=
  Derivable.op (f := 39) (Δ := Examples.TT.piCtx) (B := Ty (v 0)) (σ := [g, a, b]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsNil .teleNil))))

theorem ginT_pr (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (hx : GinT x (TmS g a)) (hy : GinT y (TmS g (tySub g (ext g a) b (Examples.TT.sgS g a x)))) :
    GinT (Examples.TT.prTm g a b x y) (TmS g (Examples.TT.sgTy g a b)) :=
  Derivable.op (f := 40)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (v 1),
      TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2) (Examples.TT.sgS (v 0) (v 1) (v 3)))])
    (B := TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))) (σ := [g, a, b, x, y]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons hx (.argsCons hy (.argsNil .teleNil))))))

theorem ginT_fst (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (ht : GinT t (TmS g (Examples.TT.sgTy g a b))) : GinT (Examples.TT.fstTm g a b t) (TmS g a) :=
  Derivable.op (f := 41)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (B := TmS (v 0) (v 1)) (σ := [g, a, b, t]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons ht (.argsNil .teleNil)))))

theorem ginT_snd (hg : GinT g Con) (ha : GinT a (Ty g)) (hb : GinT b (Ty (ext g a)))
    (ht : GinT t (TmS g (Examples.TT.sgTy g a b))) :
    GinT (Examples.TT.sndTm g a b t)
      (TmS g (tySub g (ext g a) b (Examples.TT.sgS g a (Examples.TT.fstTm g a b t)))) :=
  Derivable.op (f := 42)
    (Δ := Examples.TT.piCtx ++ [TmS (v 0) (Examples.TT.sgTy (v 0) (v 1) (v 2))])
    (B := TmS (v 0) (tySub (v 0) Examples.TT.e01 (v 2)
      (Examples.TT.sgS (v 0) (v 1) (Examples.TT.fstTm (v 0) (v 1) (v 2) (v 3)))))
    (σ := [g, a, b, t]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hb (.argsCons ht (.argsNil .teleNil)))))

theorem ginT_id (hg : GinT g Con) (ha : GinT a (Ty g)) (hx : GinT x (TmS g a))
    (hy : GinT y (TmS g a)) : GinT (giIdTy g a x y) (Ty g) :=
  Derivable.op (f := 83) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (v 1)]) (B := Ty (v 0))
    (σ := [g, a, x, y]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hx (.argsCons hy (.argsNil .teleNil)))))

theorem ginT_refl (hg : GinT g Con) (ha : GinT a (Ty g)) (hx : GinT x (TmS g a)) :
    GinT (giRefl g a x) (TmS g (giIdTy g a x x)) :=
  Derivable.op (f := 85) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1)])
    (B := TmS (v 0) (giIdTy (v 0) (v 1) (v 2) (v 2))) (σ := [g, a, x]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hx (.argsNil .teleNil))))

theorem ginT_J (hg : GinT g Con) (ha : GinT a (Ty g)) (hx : GinT x (TmS g a))
    (hc : GinT c (Ty (giJE g a x))) (hd : GinT d (TmS g (giJTy g a x c x (giRefl g a x))))
    (hy : GinT y (TmS g a)) (he : GinT e (TmS g (giIdTy g a x y))) :
    GinT (giJ g a x c d y e) (TmS g (giJTy g a x c y e)) :=
  Derivable.op (f := 87) (Δ := giJCtx) (B := TmS (v 0) (giJTy (v 0) (v 1) (v 2) (v 3) (v 5) (v 6)))
    (σ := [g, a, x, c, d, y, e]) rfl
    (.argsCons hg (.argsCons ha (.argsCons hx (.argsCons hc (.argsCons hd (.argsCons hy
      (.argsCons he (.argsNil .teleNil))))))))

/-! ## Conversion -/

/-- **Conversion** of a term along an equation of types. -/
theorem ginConv {A B : Tm} (hg : GinT g Con) (h : GinT t (TmS g A)) (eq : GinE A B (Ty g)) :
    GinT t (TmS g B) :=
  .conv h (.sortCong (S := 3) (Δ := [Con, Ty (v 0)]) (σ := [g, A]) (τ := [g, B]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eq (.argsEqNil .teleNil))))

/-- Conversion of an equation along an equation of types. -/
theorem ginConvEq {A B : Tm} (hg : GinT g Con) (h : GinE s t (TmS g A)) (eq : GinE A B (Ty g)) :
    GinE s t (TmS g B) :=
  .convEq h (.sortCong (S := 3) (Δ := [Con, Ty (v 0)]) (σ := [g, A]) (τ := [g, B]) rfl
    (.argsEqCons (.refl hg) (.argsEqCons eq (.argsEqNil .teleNil))))

/-! ## Closed types are fixed by substitution -/

theorem ginNatSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (giNatTy d) s) (giNatTy g) (Ty g) :=
  Derivable.ax (k := 74) (Δ := [Con, Con, Sub (v 0) (v 1)])
    (l := tySub (v 0) (v 1) (giNatTy (v 1)) (v 2)) (r := giNatTy (v 0)) (A := Ty (v 0))
    (σ := [g, d, s]) rfl (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem ginBoolSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (Examples.TT.boolTy d) s) (Examples.TT.boolTy g) (Ty g) :=
  Derivable.ax (k := 49) (Δ := [Con, Con, Sub (v 0) (v 1)])
    (l := tySub (v 0) (v 1) (Examples.TT.boolTy (v 1)) (v 2)) (r := Examples.TT.boolTy (v 0))
    (A := Ty (v 0)) (σ := [g, d, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

end

/-- The context `Γ Δ : Con, σ : Sub Γ Δ` of a substitution law. -/
def ginSubCtx : Ctx := [Con, Con, Sub (v 0) (v 1)]

/-- `(Σ ℕ ℕ)[σ] = Σ ℕ ℕ`, over variables. -/
def ginSTSubJ : Judgement :=
  .tmEq ginSubCtx (tySub (v 0) (v 1) (ginST (v 1)) (v 2)) (ginST (v 0)) (Ty (v 0))
theorem ginSTSubJ_check :
    check giPres ginSTSubJ
      (ttEq giCfg ginSubCtx (tySub (v 0) (v 1) (ginST (v 1)) (v 2)) (ginST (v 0)) (Ty (v 0))) =
      true := by
  decide +kernel

/-- `(Π ℕ Bool)[σ] = Π ℕ Bool`, over variables. -/
def ginNBSubJ : Judgement :=
  .tmEq ginSubCtx (tySub (v 0) (v 1) (ginNB (v 1)) (v 2)) (ginNB (v 0)) (Ty (v 0))
theorem ginNBSubJ_check :
    check giPres ginNBSubJ
      (ttEq giCfg ginSubCtx (tySub (v 0) (v 1) (ginNB (v 1)) (v 2)) (ginNB (v 0)) (Ty (v 0))) =
      true := by
  decide +kernel

section
variable {g d t a b c s u x y e f cz cs n ct cf : Tm}

theorem ginSTSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (ginST d) s) (ginST g) (Ty g) :=
  ginInst (check_sound _ ginSTSubJ_check) trivial [g, d, s]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem ginNBSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tySub g d (ginNB d) s) (ginNB g) (Ty g) :=
  ginInst (check_sound _ ginNBSubJ_check) trivial [g, d, s]
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

/-! ## Derived rules -/

theorem ginT_NE (hg : GinT g Con) : GinT (giNE g) Con := ginT_ext hg (ginT_nat hg)

/-- A variable of `ℕ` at its own type: `q : Tm (g.ℕ) ℕ`. -/
theorem ginT_qN (hg : GinT g Con) : GinT (qS g (giNatTy g)) (TmS (giNE g) (giNatTy (giNE g))) :=
  ginConv (ginT_NE hg) (ginT_q hg (ginT_nat hg))
    (ginNatSub (ginT_NE hg) hg (ginT_p hg (ginT_nat hg)))

/-- A variable of `Bool` at its own type. -/
theorem ginT_qB (hg : GinT g Con) :
    GinT (qS g (Examples.TT.boolTy g)) (TmS (Examples.TT.boolE g) (Examples.TT.boolTy (Examples.TT.boolE g))) :=
  ginConv (ginT_ext hg (ginT_bool hg)) (ginT_q hg (ginT_bool hg))
    (ginBoolSub (ginT_ext hg (ginT_bool hg)) hg (ginT_p hg (ginT_bool hg)))

/-- The predecessor variable `q[p] : Tm (Γ.ℕ.C) ℕ` of a recursion step. -/
theorem ginT_predV (hg : GinT g Con) (hc : GinT c (Ty (giNE g))) :
    GinT (giPredV g c) (TmS (ext (giNE g) c) (giNatTy (ext (giNE g) c))) :=
  ginConv (ginT_ext (ginT_NE hg) hc)
    (ginT_tmSub (ginT_ext (ginT_NE hg) hc) (ginT_NE hg) (ginT_nat (ginT_NE hg)) (ginT_qN hg)
      (ginT_p (ginT_NE hg) hc))
    (ginNatSub (ginT_ext (ginT_NE hg) hc) (ginT_NE hg) (ginT_p (ginT_NE hg) hc))

/-- **The successor substitution** `⇑ : Sub (Γ.ℕ.C) (Γ.ℕ)`. -/
theorem ginT_stepS (hg : GinT g Con) (hc : GinT c (Ty (giNE g))) :
    GinT (giStepS g c) (Sub (ext (giNE g) c) (giNE g)) := by
  have hh := ginT_ext (ginT_NE hg) hc
  have hpp := ginT_comp hh (ginT_NE hg) hg (ginT_p (ginT_NE hg) hc) (ginT_p hg (ginT_nat hg))
  exact ginT_pair hh hg (ginT_nat hg) hpp
    (ginConv hh (ginT_succ hh (ginT_predV hg hc)) (.symm (ginNatSub hh hg hpp)))

/-- `⟨u⟩ : Sub Γ (Γ.ℕ)`. -/
theorem ginT_sgN (hg : GinT g Con) (hu : GinT u (TmS g (giNatTy g))) :
    GinT (giSgN g u) (Sub g (giNE g)) :=
  ginT_sg hg (ginT_nat hg) hu

/-- **`natrec` at a closed type** `T`: base and step at `T`, result at `T`. -/
theorem ginT_recC (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (hz : GinT cz (TmS g (T g)))
    (hs : GinT cs (TmS (ext (giNE g) (T (giNE g))) (T (ext (giNE g) (T (giNE g))))))
    (hn : GinT n (TmS g (giNatTy g))) : GinT (giRec g (T (giNE g)) cz cs n) (TmS g (T g)) := by
  have hgN := ginT_NE hg
  have hC := hT hgN
  have hh := ginT_ext hgN hC
  exact ginConv hg
    (ginT_rec hg hC (ginConv hg hz (.symm (hTs hg hgN (ginT_sgN hg (ginT_zero hg)))))
      (ginConv hh hs (.symm (hTs hh hgN (ginT_stepS hg hC)))) hn)
    (hTs hg hgN (ginT_sgN hg hn))

/-- **`if` at a closed type** `T`. -/
theorem ginT_ifC (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (ht : GinT ct (TmS g (T g))) (hf : GinT cf (TmS g (T g)))
    (hb : GinT b (TmS g (Examples.TT.boolTy g))) :
    GinT (Examples.TT.ifTm g (T (Examples.TT.boolE g)) ct cf b) (TmS g (T g)) := by
  have hgB := ginT_ext hg (ginT_bool hg)
  have hC := hT hgB
  exact ginConv hg
    (ginT_if hg hC
      (ginConv hg ht (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_true hg)))))
      (ginConv hg hf (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_false hg))))) hb)
    (hTs hg hgB (ginT_sg hg (ginT_bool hg) hb))

/-- **Application at a closed codomain** `T`, for `f : Π ℕ T`. -/
theorem ginT_aplC (T : Tm → Tm)
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (hb : GinT (T (giNE g)) (Ty (giNE g)))
    (hf : GinT f (TmS g (Examples.TT.piTy g (giNatTy g) (T (giNE g)))))
    (hu : GinT u (TmS g (giNatTy g))) :
    GinT (Examples.TT.aplTm g (giNatTy g) (T (giNE g)) f u) (TmS g (T g)) :=
  ginConv hg (ginT_apl hg (ginT_nat hg) hb hf hu) (hTs hg (ginT_NE hg) (ginT_sgN hg hu))

/-- Numerals. -/
theorem ginT_num (hg : GinT g Con) : ∀ k : Nat, GinT (giNum g k) (TmS g (giNatTy g))
  | 0 => ginT_zero hg
  | k + 1 => ginT_succ hg (ginT_num hg k)


/-! ## Congruence -/

theorem ginCongSucc (hg : GinT g Con) (e : GinE n x (TmS g (giNatTy g))) :
    GinE (giSucc g n) (giSucc g x) (TmS g (giNatTy g)) :=
  Derivable.opCong (f := 76) (Δ := [Con, TmS (v 0) (giNatTy (v 0))]) (B := TmS (v 0) (giNatTy (v 0)))
    (σ := [g, n]) (τ := [g, x]) rfl (.argsEqCons (.refl hg) (.argsEqCons e (.argsEqNil .teleNil)))

/-- Congruence of `Id A x y` in `x` and `y`. -/
theorem ginCongId {x' y' : Tm} (hg : GinT g Con) (ha : GinT a (Ty g)) (ex : GinE x x' (TmS g a))
    (ey : GinE y y' (TmS g a)) : GinE (giIdTy g a x y) (giIdTy g a x' y') (Ty g) :=
  Derivable.opCong (f := 83) (Δ := [Con, Ty (v 0), TmS (v 0) (v 1), TmS (v 0) (v 1)]) (B := Ty (v 0))
    (σ := [g, a, x, y]) (τ := [g, a, x', y']) rfl
    (.argsEqCons (.refl hg) (.argsEqCons (.refl ha) (.argsEqCons ex (.argsEqCons ey
      (.argsEqNil .teleNil)))))

/-- Congruence of `natrec` at a closed type in its last argument. -/
theorem ginCongRecC (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (hz : GinT cz (TmS g (T g)))
    (hs : GinT cs (TmS (ext (giNE g) (T (giNE g))) (T (ext (giNE g) (T (giNE g))))))
    (hn : GinT n (TmS g (giNatTy g))) (e : GinE n x (TmS g (giNatTy g))) :
    GinE (giRec g (T (giNE g)) cz cs n) (giRec g (T (giNE g)) cz cs x) (TmS g (T g)) := by
  have hgN := ginT_NE hg
  have hC := hT hgN
  have hh := ginT_ext hgN hC
  have hz' := ginConv hg hz (.symm (hTs hg hgN (ginT_sgN hg (ginT_zero hg))))
  have hs' := ginConv hh hs (.symm (hTs hh hgN (ginT_stepS hg hC)))
  exact ginConvEq hg
    (Derivable.opCong (f := 79) (Δ := giRecCtx) (B := TmS (v 0) (giRecTyN (v 0) (v 1) (v 4)))
      (σ := [g, T (giNE g), cz, cs, n]) (τ := [g, T (giNE g), cz, cs, x]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hC) (.argsEqCons (.refl hz')
        (.argsEqCons (.refl hs') (.argsEqCons e (.argsEqNil .teleNil)))))))
    (hTs hg hgN (ginT_sgN hg hn))

/-- Congruence of `if` at a closed type in the scrutinee. -/
theorem ginCongIfC (T : Tm → Tm) (hT : ∀ {g}, GinT g Con → GinT (T g) (Ty g))
    (hTs : ∀ {g d s}, GinT g Con → GinT d Con → GinT s (Sub g d) →
      GinE (tySub g d (T d) s) (T g) (Ty g))
    (hg : GinT g Con) (ht : GinT ct (TmS g (T g))) (hf : GinT cf (TmS g (T g)))
    (hb : GinT b (TmS g (Examples.TT.boolTy g))) (e : GinE b x (TmS g (Examples.TT.boolTy g))) :
    GinE (Examples.TT.ifTm g (T (Examples.TT.boolE g)) ct cf b)
      (Examples.TT.ifTm g (T (Examples.TT.boolE g)) ct cf x) (TmS g (T g)) := by
  have hgB := ginT_ext hg (ginT_bool hg)
  have hC := hT hgB
  have ht' := ginConv hg ht (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_true hg))))
  have hf' := ginConv hg hf (.symm (hTs hg hgB (ginT_sg hg (ginT_bool hg) (ginT_false hg))))
  exact ginConvEq hg
    (Derivable.opCong (f := 54) (Δ := Examples.TT.ifCtx)
      (B := TmS (v 0) (tySub (v 0) (Examples.TT.boolE (v 0)) (v 1) (Examples.TT.sgB (v 0) (v 4))))
      (σ := [g, T (Examples.TT.boolE g), ct, cf, b]) (τ := [g, T (Examples.TT.boolE g), ct, cf, x]) rfl
      (.argsEqCons (.refl hg) (.argsEqCons (.refl hC) (.argsEqCons (.refl ht')
        (.argsEqCons (.refl hf') (.argsEqCons e (.argsEqNil .teleNil)))))))
    (hTs hg hgB (ginT_sg hg (ginT_bool hg) hb))

/-- `0[σ] = 0` and `(succ n)[σ] = succ (n[σ])`. -/
theorem ginZeroSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (giNatTy d) (giZero d) s) (giZero g) (TmS g (giNatTy g)) :=
  Derivable.ax (k := 77) (Δ := [Con, Con, Sub (v 0) (v 1)])
    (l := tmSub (v 0) (v 1) (giNatTy (v 1)) (giZero (v 1)) (v 2)) (r := giZero (v 0))
    (A := TmS (v 0) (giNatTy (v 0))) (σ := [g, d, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons hs (.argsNil .teleNil))))

theorem ginSuccSub (hg : GinT g Con) (hd : GinT d Con) (hn : GinT n (TmS d (giNatTy d)))
    (hs : GinT s (Sub g d)) :
    GinE (tmSub g d (giNatTy d) (giSucc d n) s) (giSucc g (tmSub g d (giNatTy d) n s))
      (TmS g (giNatTy g)) :=
  Derivable.ax (k := 78) (Δ := [Con, Con, TmS (v 1) (giNatTy (v 1)), Sub (v 0) (v 1)])
    (l := tmSub (v 0) (v 1) (giNatTy (v 1)) (giSucc (v 1) (v 2)) (v 3))
    (r := giSucc (v 0) (tmSub (v 0) (v 1) (giNatTy (v 1)) (v 2) (v 3)))
    (A := TmS (v 0) (giNatTy (v 0))) (σ := [g, d, n, s]) rfl
    (.argsCons hg (.argsCons hd (.argsCons hn (.argsCons hs (.argsNil .teleNil)))))

/-- Numerals are fixed by substitution. -/
theorem ginNumSub (hg : GinT g Con) (hd : GinT d Con) (hs : GinT s (Sub g d)) :
    ∀ k : Nat, GinE (tmSub g d (giNatTy d) (giNum d k) s) (giNum g k) (TmS g (giNatTy g))
  | 0 => ginZeroSub hg hd hs
  | k + 1 => .trans (ginSuccSub hg hd (ginT_num hd k) hs) (ginCongSucc hg (ginNumSub hg hd hs k))

end

end Gat
end TreeCalculus
