/-
# Evidence for the type theory: realizers of equations as elements of the common class

`GatEvid` builds, from a PER model whose operations are built by trees, the
realized model in which `w` realizes `x = y` when `x ~ w ~ y`. This module
applies it to the program model `gpModel` of all 73 declarations of
`TT.pres` and says what the realizers are, type by type, and what a checked
derivation yields.

**What evidence is, type by type** (`ghEv S x y w`: `w` is in the class of
`x` and `y` in the PER `S`). Read through the codes of `GatPerCore`, the
definition unfolds to the following, each an equivalence:
* **`Bool`**: `w` realizes `b = b'` iff `b`, `b'` and `w` are one boolean
  (`ghEv_bool`): the evidence is the common boolean;
* **`Σ A B`**: `w` realizes `(x, y) = (x', y')` iff `w = fork wx wy` with
  `wx` realizing `x = x'` in `A` and `wy` realizing `y = y'` in `B x`
  (`ghEv_sg`): the evidence is the pair of the components' evidence;
* **`Π A B`**: `w` realizes `g = g'` iff, whenever `wx` realizes `x = x'` in
  `A`, the program `w` sends `wx` to evidence of `g x = g' x'` in `B x`
  (`ghEv_pi`): the evidence is a program from evidence to evidence;
* **`U`**: `w` realizes `a = b` iff `w`, `a` and `b` are small codes of one PER
  (`ghEv_U`); then `El a` and `El b` have the same elements and the same
  evidence, so the transport between them is the identity (`ghEv_U_el`);
* **terms**: `w` realizes `t = t' : Tm Γ A` iff, whenever `r` realizes
  `ρ = ρ'` in the environments of `Γ`, `w` sends `r` to evidence of
  `t ρ = t' ρ'` in the type `A ρ` (`ghTm_iff`).
Symmetry is realized by `idT` and transitivity by `fstT`, uniformly in every
sort.

**The model and soundness** (`ghTT = ghR TT.pres gpModel gkOpE`). A realized
model of all 73 declarations (`ghTT_isRModel`); forgetting the realizers gives
`gpModel` exactly (`ghTT_toModel`), so consistency carries over
(`ghConsistent`). Every derivation `d` that `check TT.pres` accepts is sent by
`ghRealize` to a tree that, applied to the environment read as evidence,
returns evidence of what `d` derives (`ghRealize_tm`, `ghRealize_tmEq`).

**Extraction.** For closed judgements the environment is `△`, and the
realizer at `△` returns evidence `w` for the sort `Tm ◇ A`, a program on
evidence of the empty environment; run at `△`, it gives evidence in `A`:
* a closed boolean equation `t = u : Bool` yields `w` computing the common
  boolean of `t` and `u` (`ghClosedBool_iff`, `ghBool_tmEq`); `id bool true =
  true` yields `tt` (`ghIdBoolTrue_extract`);
* an equation between closed functions `Bool → Bool` yields a program `e`
  that, applied to the evidence `b` of `b = b`, returns the evidence of the
  pointwise equation (`ghPiBool_closed`); for `id bool = λ x. x` and for the
  β-instance `(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]`, `e` returns `b`
  (`ghIdBool_extract`, `ghBeta_extract`);
* an equation of codes `a = b : U` yields a small code of the same PER
  (`ghU_tmEq`); `fst (bool, true) = bool` yields a code of the booleans
  (`ghFst_extract`), and the transport from `El a` to `El b` is the identity.

**Against `gkTT`** (`GatPerRealTT`, whose realizer of `x = y` is the pair
`fork x y`): the first component of a `gkTT` realizer is a `ghTT` realizer
(`ghTT_of_gkTT`); a `ghTT` realizer depends on the classes of the two sides
only (`ghTT_E_resp`), and is unique up to the PER (`ghTT_E_unique`), so it is
evidence of the equation rather than a record of its two sides.

* `ghEv`, `ghEv_symm`, `ghEv_trans`   evidence in a PER
* **`ghEv_bool`**, **`ghEv_sg`**, **`ghEv_pi`**, **`ghEv_U`**, `ghEv_U_el`, **`ghTm_iff`**
                                  what evidence is, for each type former and for terms
* `ghTT`, **`ghTT_isRModel`**, **`ghTT_toModel`**, `ghTT_E`, `ghTT_E_tm`   the realized model
* `ghRealize`, **`ghRealize_sound`**, `ghRealize_tm`, **`ghRealize_tmEq`**   soundness
* **`ghClosedBool_iff`**, `ghBool_tmEq`, `ghIdBoolTrue_extract`, `ghConsistent`   booleans
* `ghPiBool_dec`, **`ghPiBool_closed`**, `ghIdBool_extract`, `ghBetaTy_eval`,
  `ghBeta_extract`                functions on booleans
* `ghU_tmEq`, `ghFstD`, `ghFst_extract`   codes
* `ghTT_of_gkTT`, `ghTT_E_resp`, `ghTT_E_unique`   the comparison with `gkTT`

Not proved here. **The evidence is the class, and nothing more.** Every
realizer of `x = y` is an element of the PER that `x` and `y` share, so it is
determined up to that PER by `x` (`ghTT_E_unique`), and the realizer that
`realize` builds for `t = u` is, up to the PER, the value of `t` (for the
polymorphic identity it is literally that value, see `GatEvidDemo`); for a
closed boolean equation it is a program for the common boolean, for a
function equation a function. This is equality
evidence in the sense of the realizability topos for modest sets, and the
characterizations above show that it is exactly the structural evidence one
would define type by type (booleans, pairs, programs on evidence); it is not
proof-relevant equality. In particular **the universe carries no
transports**: codes equal in `U` denote one PER, so the transport between
`El a` and `El b` is the identity. Two things block more. `GrModel` reads
dependent sorts the PER way: along an equality of sort arguments the values
stay fixed and only realizers move, so `El a` and `El b` must have the same
elements whenever `a = b`; and its symmetry and transitivity realizers are
single trees for each sort, so evidence whose symmetry or transitivity
depends on the type (inverting or composing transports at `U`, inside `Π`
and `Σ`) would need, for the encodings I can see, programs defined by
recursion on codes. A universe whose
equality is realized by pairs of inverse programs, with element evidence that
is not determined by the classes, is not built. `realize` runs as a Lean
function, not as a tree.
-/
import TreeCalculus.GatEvid
import TreeCalculus.GatPerRealTT

namespace TreeCalculus
namespace Gat

open Tree

/-! ## Evidence in a PER -/

/-- **Evidence for `x = y` in the PER `S`**: an element `w` of the class of
both. -/
def ghEv (S : PER) (x y w : Tree) : Prop := S.rel x w ∧ S.rel w y

/-- Symmetry of evidence is realized by `idT`. -/
theorem ghEv_symm {S : PER} {x y w : Tree} (h : ghEv S x y w) : ghEv S y x w :=
  ⟨S.symm h.2, S.symm h.1⟩

/-- Transitivity of evidence is realized by `fstT`. -/
theorem ghEv_trans {S : PER} {x y z w v : Tree} (h1 : ghEv S x y w) (h2 : ghEv S y z v) :
    ghEv S x z w :=
  ⟨h1.1, S.trans h1.2 (S.trans h2.1 h2.2)⟩

/-- **Evidence of an equation of booleans is the common boolean.** -/
theorem ghEv_bool {b b' w : Tree} :
    ghEv boolPER b b' w ↔ (w = tt ∨ w = ff) ∧ b = w ∧ b' = w := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h2 with ⟨-, rfl⟩ | ⟨h, -⟩
      · exact ⟨.inl rfl, rfl, rfl⟩
      · exact absurd h gpTt_ne_ff
    · rcases h2 with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h.symm gpTt_ne_ff
      · exact ⟨.inr rfl, rfl, rfl⟩
  · rintro ⟨hw, rfl, rfl⟩
    rcases hw with rfl | rfl
    · exact ⟨gpTt, gpTt⟩
    · exact ⟨gpFf, gpFf⟩

/-- **Evidence of an equation of pairs is the pair of the components'
evidence**, the second in the fibre over the first component. -/
theorem ghEv_sg {A : PER} {B : Tree → PER} (hr : ∀ x x', A.rel x x' → B x = B x')
    {p q w : Tree} :
    ghEv (gpSg A B) p q w ↔ ∃ x y x' y' wx wy, p = .fork x y ∧ q = .fork x' y' ∧
      w = .fork wx wy ∧ ghEv A x x' wx ∧ ghEv (B x) y y' wy := by
  constructor
  · rintro ⟨⟨-, x, y, wx, wy, rfl, rfl, hx, hy⟩, ⟨-, wx', wy', x', y', e, rfl, hx', hy'⟩⟩
    injection e with e1 e2
    subst e1 e2
    refine ⟨x, y, x', y', _, _, rfl, rfl, rfl, ⟨hx, hx'⟩, hy, ?_⟩
    rw [hr x _ hx]
    exact hy'
  · rintro ⟨x, y, x', y', wx, wy, rfl, rfl, rfl, ⟨hx, hx'⟩, hy, hy'⟩
    refine ⟨⟨hr, x, y, wx, wy, rfl, rfl, hx, hy⟩, ⟨hr, wx, wy, x', y', rfl, rfl, hx', ?_⟩⟩
    rw [← hr x wx hx]
    exact hy'

/-- **Evidence of an equation of functions is a program from evidence to
evidence**: `w` realizes `g = g'` exactly when it sends every realizer of
`x = x'` to a realizer of `g x = g' x'`. -/
theorem ghEv_pi {A : PER} {B : Tree → PER} (hr : ∀ x x', A.rel x x' → B x = B x')
    {g g' w : Tree} :
    ghEv (gpPi A B) g g' w ↔ ∀ x x' wx, ghEv A x x' wx →
      ∃ y y' v, Eval g x y ∧ Eval g' x' y' ∧ Eval w wx v ∧ ghEv (B x) y y' v := by
  constructor
  · rintro ⟨⟨-, h1⟩, ⟨-, h2⟩⟩ x x' wx ⟨hx, hx'⟩
    obtain ⟨y, v, e1, e2, hy⟩ := h1 x wx hx
    obtain ⟨v', y', f1, f2, hv⟩ := h2 wx x' hx'
    have hvv : v' = v := f1.det e2
    rw [hvv] at hv
    refine ⟨y, y', v, e1, f2, e2, hy, ?_⟩
    rw [hr x wx hx]
    exact hv
  · intro H
    refine ⟨⟨hr, fun x x' hx => ?_⟩, ⟨hr, fun x x' hx => ?_⟩⟩
    · obtain ⟨y, -, v, e1, -, e3, hy, -⟩ := H x x' x' ⟨hx, grRel_right hx⟩
      exact ⟨y, v, e1, e3, hy⟩
    · obtain ⟨-, y', v, -, e2, e3, -, hv⟩ := H x x' x ⟨grRel_left hx, hx⟩
      exact ⟨v, y', e3, e2, hv⟩

/-- **Evidence of an equation of codes is a code of the same PER.** -/
theorem ghEv_U {c c' w : Tree} :
    ghEv gpU c c' w ↔ ∃ S, GpDec none c S ∧ GpDec none w S ∧ GpDec none c' S := by
  constructor
  · rintro ⟨⟨S, d1, d2⟩, ⟨S', d2', d3⟩⟩
    obtain rfl := gpDec_det (gpSame_hu none) d2' d2
    exact ⟨_, d1, d2, d3⟩
  · rintro ⟨S, d1, d2, d3⟩
    exact ⟨⟨S, d1, d2⟩, ⟨S, d2, d3⟩⟩

/-- **The transport along evidence of `a = b : U` is the identity**: `El a`,
`El b` and `El w` denote one PER, so they have the same elements and the same
evidence. -/
theorem ghEv_U_el {c c' w : Tree} (h : ghEv gpU c c' w) {S S' : PER} (hc : GpDec gpL c S)
    (hc' : GpDec gpL c' S') : S = S' ∧ GpDec gpL w S := by
  obtain ⟨T, d1, d2, d3⟩ := ghEv_U.1 h
  have hu : ∀ P P', gpL = some P → (none : Option PER) = some P' → P = P' :=
    fun _ _ _ h => by cases h
  obtain rfl := gpDec_det hu hc d1
  obtain rfl := gpDec_det hu hc' d3
  exact ⟨rfl, gpDec_lift d2⟩

/-- **Evidence of an equation of terms is a program from evidence of
environments to evidence of elements**: for a type `a` over the environments
`R`, `w` is in the class of `t` and `t'` exactly when it sends every realizer
`r` of `ρ = ρ'` to a realizer of `t ρ = t' ρ'` in the PER that `a` denotes at
`ρ`. -/
theorem ghTm_iff {R : PER} {a t t' w : Tree} (ha : gpTyRel R a a) :
    (gpTmRel R a t w ∧ gpTmRel R a w t') ↔
      ∀ ρ ρ' r, ghEv R ρ ρ' r → ∃ S y y' v, gpAt gpL a ρ S ∧ Eval t ρ y ∧ Eval t' ρ' y' ∧
        Eval w r v ∧ ghEv S y y' v := by
  constructor
  · rintro ⟨h1, h2⟩ ρ ρ' r ⟨hρ, hρ'⟩
    obtain ⟨S, y, v, a1, a2, e1, e2, hy⟩ := h1 ρ r hρ
    obtain ⟨S', v', y', b1, -, f1, f2, hv⟩ := h2 r ρ' hρ'
    obtain rfl := gpAt_det b1 a2
    have hvv : v' = v := f1.det e2
    rw [hvv] at hv
    exact ⟨_, y, y', v, a1, e1, f2, e2, hy, hv⟩
  · intro H
    constructor
    · intro x x' hx
      obtain ⟨S, y, -, v, a1, e1, -, e3, hy, -⟩ := H x x' x' ⟨hx, grRel_right hx⟩
      obtain ⟨T, k1, k2, -, -⟩ := gpTyU_pt ha hx
      obtain rfl := gpAt_det k1 a1
      exact ⟨_, y, v, k1, k2, e1, e3, hy⟩
    · intro x x' hx
      obtain ⟨S, -, y', v, a1, -, e2, e3, -, hv⟩ := H x x' x ⟨grRel_left hx, hx⟩
      obtain ⟨T, k1, k2, -, -⟩ := gpTyU_pt ha hx
      obtain rfl := gpAt_det k1 a1
      exact ⟨_, v, y', k1, k2, e3, e2, hv⟩

/-! ## The realized model of the type theory -/

/-- **The modest realized model of the type theory**: `gpModel`, with `w`
realizing `x = y` when it is in the class of both. -/
def ghTT : GrModel Tree := ghR Examples.TT.pres gpModel gkOpE

/-- **A realized model of all 73 declarations of `TT.pres`.** -/
theorem ghTT_isRModel : ghTT.IsRModel Examples.TT.pres :=
  ghR_isRModel Examples.TT.pres_wf gpModel_isModel gkOp_spec

/-- **Forgetting the realizers gives `gpModel`.** -/
theorem ghTT_toModel : ghTT.toModel = gpModel := ghR_toModel gpModel_isModel

/-- A realizer of `x = y` in a sort is evidence in its PER. -/
theorem ghTT_E (S : Nat) (as : List Tree) (x y w : Tree) :
    ghTT.E S as x y w ↔ ghEv (gpSort S as) x y w := Iff.rfl

/-- In the sort `Tm Γ A`: evidence in the PER of terms. -/
theorem ghTT_E_tm (g a t t' w : Tree) :
    ghTT.E 3 [g, a] t t' w ↔ (gpTmRel (gpCtxEl g) a t w ∧ gpTmRel (gpCtxEl g) a w t') := Iff.rfl

/-- **The realizer of a derivation of the type theory.** -/
def ghRealize (J : Judgement) (d : Deriv) : Tree := ghTT.realize Examples.TT.pres J d

/-- **Soundness with evidence for the type theory**: every derivation the
checker accepts is sent to a tree realizing its judgement in `ghTT`. -/
theorem ghRealize_sound {J : Judgement} {d : Deriv} (h : check Examples.TT.pres J d = true) :
    ghTT.RHolds J (ghRealize J d) :=
  GrModel.realize_sound Examples.TT.pres_scoped ghTT_isRModel d h

/-- **A typing derivation computes evidence of its term.** -/
theorem ghRealize_tm {Γ : Ctx} {t : Tm} {A : Srt} {d : Deriv}
    (h : check Examples.TT.pres (.tm Γ t A) d = true) {ρ ρ' : List Tree}
    (hρ : gpModel.envRel Γ ρ ρ') :
    ∃ w, Eval (ghRealize (.tm Γ t A) d) (ghEnvT ρ) w ∧
      gpModel.srel A ρ (gpModel.ev ρ t) w ∧ gpModel.srel A ρ w (gpModel.ev ρ' t) :=
  ghR_realize_tm Examples.TT.pres_wf gpModel_isModel gkOp_spec h hρ

/-- **An equational derivation computes evidence of its equation.** -/
theorem ghRealize_tmEq {Γ : Ctx} {t u : Tm} {A : Srt} {d : Deriv}
    (h : check Examples.TT.pres (.tmEq Γ t u A) d = true) {ρ : List Tree}
    (hρ : gpModel.envRel Γ ρ ρ) :
    ∃ w, Eval (ghRealize (.tmEq Γ t u A) d) (ghEnvT ρ) w ∧
      gpModel.srel A ρ (gpModel.ev ρ t) w ∧ gpModel.srel A ρ w (gpModel.ev ρ u) :=
  ghR_realize_tmEq Examples.TT.pres_wf gpModel_isModel gkOp_spec h hρ

/-! ## Extraction: booleans -/

/-- **Closed boolean evidence is the common boolean**: `w` realizes `x = y` in
`Tm ◇ Bool` exactly when `x`, `y` and `w` all compute, at the empty
environment, one boolean. -/
theorem ghClosedBool_iff {x y w : Tree} :
    ghTT.E 3 [.leaf, .fork .leaf .leaf] x y w ↔
      ∃ v, (v = tt ∨ v = ff) ∧ Eval x .leaf v ∧ Eval y .leaf v ∧ Eval w .leaf v := by
  show gpTmRel grUnit (.fork .leaf .leaf) x w ∧ gpTmRel grUnit (.fork .leaf .leaf) w y ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨v, e1, e2, -, hv⟩ := gpBoolTm h1 (x := .leaf) (x' := .leaf) ⟨rfl, rfl⟩
    obtain ⟨v', f1, f2, -, -⟩ := gpBoolTm h2 (x := .leaf) (x' := .leaf) ⟨rfl, rfl⟩
    have hvv : v' = v := f1.det e2
    rw [hvv] at f2
    exact ⟨v, hv, e1, f2, e2⟩
  · rintro ⟨v, hv, ex, ey, ew⟩
    have hb : boolPER.rel v v := by
      rcases hv with rfl | rfl
      · exact gpTt
      · exact gpFf
    refine ⟨fun z z' hz => ?_, fun z z' hz => ?_⟩
    · obtain ⟨rfl, rfl⟩ := hz
      exact ⟨boolPER, v, v, gpK_at .bool, gpK_at .bool, ex, ew, hb⟩
    · obtain ⟨rfl, rfl⟩ := hz
      exact ⟨boolPER, v, v, gpK_at .bool, gpK_at .bool, ew, ey, hb⟩

/-- **A closed boolean equation yields its boolean**: the realizer of any
accepted derivation of `◇ ⊢ t = u : Bool` returns, at `△`, a program `w` that
computes at `△` the boolean that `t` and `u` both compute. -/
theorem ghBool_tmEq {t u : Tm} {d : Deriv}
    (h : check Examples.TT.pres
      (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d = true) :
    ∃ w v, Eval (ghRealize (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) d)
        .leaf w ∧ Eval w .leaf v ∧ Eval (gpModel.ev [] t) .leaf v ∧
      Eval (gpModel.ev [] u) .leaf v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨w, hw, h1, h2⟩ := ghRealize_tmEq h (ρ := []) trivial
  have hE : ghTT.E 3 [.leaf, .fork .leaf .leaf] (gpModel.ev [] t) (gpModel.ev [] u) w :=
    ⟨h1, h2⟩
  obtain ⟨v, hv, e1, e2, ew⟩ := ghClosedBool_iff.1 hE
  exact ⟨w, v, hw, ew, e1, e2, hv⟩

/-- **`id bool true = true` yields `tt`.** -/
theorem ghIdBoolTrue_extract :
    ∃ w, Eval (ghRealize Examples.TT.idBoolTrueJ Examples.TT.idBoolTrueD) .leaf w ∧
      Eval w .leaf tt := by
  obtain ⟨w, v, hw, ew, -, e2, -⟩ := ghBool_tmEq Examples.TT.idBoolTrue_check
  have hv : v = tt := e2.det (Eval.k _ _)
  subst hv
  exact ⟨w, hw, ew⟩

/-- **Consistency, through the evidence**: a derivation of
`◇ ⊢ true = false : Bool` would yield one boolean equal to `tt` and to `ff`. -/
theorem ghConsistent : ¬ Derivable Examples.TT.pres
    (.tmEq [] (Examples.TT.trueTm Examples.TT.emp) (Examples.TT.falseTm Examples.TT.emp)
      (Examples.CwF.TmS Examples.TT.emp Examples.TT.bool0)) := by
  intro h
  obtain ⟨d, hd⟩ := check_complete h
  obtain ⟨w, v, -, -, e1, e2, -⟩ := ghBool_tmEq hd
  have h1 : v = tt := e1.det (Eval.k _ _)
  have h2 : v = ff := e2.det (Eval.k _ _)
  exact gpTt_ne_ff (h1.symm.trans h2)

/-! ## Extraction: functions on booleans -/

/-- A `π` code whose domain is the booleans and whose family is constantly
the booleans denotes `Π Bool Bool`. -/
theorem ghPiBool_dec {f : Tree} (h1 : Eval f tt .leaf) (h2 : Eval f ff .leaf) :
    GpDec gpL (.fork .leaf (.fork .leaf f)) (gpPi boolPER (fun _ => boolPER)) := by
  refine GpDec.pi GpDec.bool (fun x hx => ?_) (fun x c hx hc => ?_) (fun _ _ _ => rfl)
  · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨_, h1⟩
    · exact ⟨_, h2⟩
  · rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have hc' : c = .leaf := hc.det h1
      subst hc'
      exact GpDec.bool
    · have hc' : c = .leaf := hc.det h2
      subst hc'
      exact GpDec.bool

/-- **A closed equation of functions on booleans yields a program on
evidence**: if the type `T` computes at `△` a code of `Π Bool Bool`, the
realizer of an accepted derivation of `◇ ⊢ t = u : T` returns at `△` a program
`w`, which returns at `△` a program `e`; applied to the evidence `b` of
`b = b`, `e` returns the boolean that `t` and `u` give at `b`, which is the
evidence of `t b = u b`. -/
theorem ghPiBool_closed {T t u : Tm} {d : Deriv} {f : Tree}
    (h : check Examples.TT.pres (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp T)) d = true)
    (hT : Eval (gpModel.ev [] T) .leaf (.fork .leaf (.fork .leaf f)))
    (hf1 : Eval f tt .leaf) (hf2 : Eval f ff .leaf) :
    ∃ w g g' e, Eval (ghRealize (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp T)) d) .leaf w ∧
      Eval (gpModel.ev [] t) .leaf g ∧ Eval (gpModel.ev [] u) .leaf g' ∧ Eval w .leaf e ∧
      ∀ b, (b = tt ∨ b = ff) → ∃ v, Eval g b v ∧ Eval g' b v ∧ Eval e b v ∧ (v = tt ∨ v = ff) := by
  obtain ⟨w, hw, h1, h2⟩ := ghRealize_tmEq h (ρ := []) trivial
  have h1' : gpTmRel grUnit (gpModel.ev [] T) (gpModel.ev [] t) w := h1
  have h2' : gpTmRel grUnit (gpModel.ev [] T) w (gpModel.ev [] u) := h2
  have hS : gpAt gpL (gpModel.ev [] T) .leaf (gpPi boolPER (fun _ => boolPER)) :=
    ⟨_, hT, ghPiBool_dec hf1 hf2⟩
  obtain ⟨S, g, e, a1, -, eg, ee, hge⟩ := h1' .leaf .leaf ⟨rfl, rfl⟩
  obtain ⟨S', e', g', b1, -, ee', eg', hgg⟩ := h2' .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := gpAt_det a1 hS
  obtain rfl := gpAt_det b1 hS
  have hee : e' = e := ee'.det ee
  rw [hee] at hgg
  have hev : ghEv (gpPi boolPER (fun _ => boolPER)) g g' e := ⟨hge, hgg⟩
  have H := (ghEv_pi (A := boolPER) (B := fun _ => boolPER) (fun _ _ _ => rfl)).1 hev
  refine ⟨w, g, g', e, hw, eg, eg', ee, fun b hb => ?_⟩
  have hbb : ghEv boolPER b b b := ghEv_bool.2 ⟨hb, rfl, rfl⟩
  obtain ⟨y, y', v, ey, ey', ev, hyv⟩ := H b b b hbb
  have hyv' : ghEv boolPER y y' v := hyv
  obtain ⟨hv, hy, hy'⟩ := ghEv_bool.1 hyv'
  rw [hy] at ey
  rw [hy'] at ey'
  exact ⟨v, ey, ey', ev, hv⟩

/-- **`id bool = λ x. x` yields the identity on evidence**: the program `e`
extracted from the realizer returns, on the evidence `b` of `b = b`, the
evidence `b` of `id bool b = b`. -/
theorem ghIdBool_extract :
    ∃ w e, Eval (ghRealize Examples.TT.idBoolJ Examples.TT.idBoolD) .leaf w ∧ Eval w .leaf e ∧
      ∀ b, (b = tt ∨ b = ff) → Eval e b b := by
  obtain ⟨w, g, g', e, hw, -, eg', ee, H⟩ :=
    ghPiBool_closed (T := Examples.TT.piTy Examples.TT.emp Examples.TT.bool0 Examples.TT.bool1)
      (f := curryAt (.fork .leaf .leaf) .leaf) Examples.TT.idBool_check
      (show Eval (gpPiP (.fork .leaf .leaf) (.fork .leaf .leaf)) .leaf _ from
        gpPiP_eval (Eval.k _ _))
      ((curry_beta _ _ _ _).2 (Eval.k _ _)) ((curry_beta _ _ _ _).2 (Eval.k _ _))
  have eg'' : Eval (curryT sndT) .leaf g' := eg'
  have hg' : g' = curryAt sndT .leaf := eg''.det (curry_eval sndT .leaf)
  subst hg'
  refine ⟨w, e, hw, ee, fun b hb => ?_⟩
  obtain ⟨v, -, e2, e3, -⟩ := H b hb
  have hvb : v = b := e2.det ((curry_beta _ _ _ _).2 (sndT_eval _ _))
  rw [hvb] at e3
  exact e3

/-- The type of the β-instance, `(Π (x : El A). (El A)[p])[⟨bool⟩]`, computes
at `△` the code `π △ (curryAt (sndT ∘ fstT) (fork △ △))` of `Π Bool Bool`. -/
theorem ghBetaTy_eval :
    Eval (gpModel.ev [] (Examples.CwF.tySub Examples.TT.emp Examples.TT.g1
        (Examples.TT.piTy Examples.TT.g1 Examples.TT.e1 Examples.TT.e1p) Examples.TT.sgBool))
      .leaf (.fork .leaf (.fork .leaf (curryAt (compT sndT fstT) (.fork .leaf .leaf)))) := by
  show Eval (compT (gpPiP sndT (compT sndT fstT)) (pairT idT (.fork .leaf .leaf))) .leaf _
  exact compT_eval (pairT_eval (idT_eval _) (Eval.k _ _)) (gpPiP_eval (sndT_eval _ _))

/-- **The β-instance yields the identity on evidence**: for
`(λ A. λ x. x) · bool = (λ x. x)[⟨bool⟩]`, the extracted program returns, on
the evidence `b` of `b = b`, the evidence `b` of the pointwise equation. -/
theorem ghBeta_extract :
    ∃ w e, Eval (ghRealize Examples.TT.betaJ Examples.TT.betaD) .leaf w ∧ Eval w .leaf e ∧
      ∀ b, (b = tt ∨ b = ff) → Eval e b b := by
  obtain ⟨w, g, g', e, hw, -, eg', ee, H⟩ :=
    ghPiBool_closed
      (T := Examples.CwF.tySub Examples.TT.emp Examples.TT.g1
        (Examples.TT.piTy Examples.TT.g1 Examples.TT.e1 Examples.TT.e1p) Examples.TT.sgBool)
      (t := Examples.TT.idAtBool)
      (u := Examples.CwF.tmSub Examples.TT.emp Examples.TT.g1
        (Examples.TT.piTy Examples.TT.g1 Examples.TT.e1 Examples.TT.e1p) Examples.TT.idInner
        Examples.TT.sgBool)
      Examples.TT.beta_check ghBetaTy_eval
      ((curry_beta _ _ _ _).2 (compT_eval (fstT_eval _ _) (sndT_eval _ _)))
      ((curry_beta _ _ _ _).2 (compT_eval (fstT_eval _ _) (sndT_eval _ _)))
  have eg'' : Eval (compT (curryT sndT) (pairT idT (.fork .leaf .leaf))) .leaf g' := eg'
  have hg' : g' = curryAt sndT (.fork .leaf .leaf) :=
    eg''.det (compT_eval (pairT_eval (idT_eval _) (Eval.k _ _)) (curry_eval _ _))
  subst hg'
  refine ⟨w, e, hw, ee, fun b hb => ?_⟩
  obtain ⟨v, -, e2, e3, -⟩ := H b hb
  have hvb : v = b := e2.det ((curry_beta _ _ _ _).2 (sndT_eval _ _))
  rw [hvb] at e3
  exact e3

/-! ## Extraction: codes -/

/-- **A closed equation of codes yields a code of the same PER**: the
realizer of an accepted derivation of `◇ ⊢ a = b : U` returns at `△` a
program `w` that computes a small code `c` denoting the PER that the codes of
`a` and `b` denote. -/
theorem ghU_tmEq {t u : Tm} {d : Deriv}
    (h : check Examples.TT.pres
      (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.u0)) d = true) :
    ∃ w c a b S, Eval (ghRealize (.tmEq [] t u (Examples.CwF.TmS Examples.TT.emp Examples.TT.u0)) d)
        .leaf w ∧ Eval w .leaf c ∧ Eval (gpModel.ev [] t) .leaf a ∧ Eval (gpModel.ev [] u) .leaf b ∧
      GpDec none a S ∧ GpDec none c S ∧ GpDec none b S := by
  obtain ⟨w, hw, h1, h2⟩ := ghRealize_tmEq h (ρ := []) trivial
  have h1' : gpTmRel grUnit (.fork .leaf (.stem .leaf)) (gpModel.ev [] t) w := h1
  have h2' : gpTmRel grUnit (.fork .leaf (.stem .leaf)) w (gpModel.ev [] u) := h2
  have hS : gpAt gpL (.fork .leaf (.stem .leaf)) .leaf gpU := gpK_at (GpDec.univ rfl)
  obtain ⟨S1, a, c, a1, -, ea, ec, hac⟩ := h1' .leaf .leaf ⟨rfl, rfl⟩
  obtain ⟨S2, c', b, b1, -, ec', eb, hcb⟩ := h2' .leaf .leaf ⟨rfl, rfl⟩
  obtain rfl := gpAt_det a1 hS
  obtain rfl := gpAt_det b1 hS
  have hcc : c' = c := ec'.det ec
  rw [hcc] at hcb
  obtain ⟨S, d1, d2, d3⟩ := ghEv_U.1 ⟨hac, hcb⟩
  exact ⟨w, c, a, b, S, hw, ec, ea, eb, d1, d2, d3⟩

/-- The derivation of `fst (bool, true) = bool : U` found by the elaborator
(the one checked by `TT.fst_check`). -/
def ghFstD : Deriv :=
  ttEq Examples.TT.cfg []
    (Examples.TT.fstTm Examples.TT.emp Examples.TT.u0 Examples.TT.e1 Examples.TT.boolPair)
    (Examples.TT.boolCode Examples.TT.emp) (Examples.CwF.TmS Examples.TT.emp Examples.TT.u0)

/-- **`fst (bool, true) = bool : U` yields a code of the booleans**: the
evidence is a small code `c` denoting `Bool`, and by `ghEv_U_el` the transport
from `El (fst (bool, true))` to `El bool` is the identity. -/
theorem ghFst_extract :
    ∃ w c, Eval (ghRealize Examples.TT.fstJ ghFstD) .leaf w ∧ Eval w .leaf c ∧
      GpDec none c boolPER := by
  obtain ⟨w, c, a, b, S, hw, ec, -, eb, -, dc, db⟩ := ghU_tmEq (d := ghFstD) Examples.TT.fst_check
  have hb : b = .leaf := eb.det (Eval.k _ _)
  subst hb
  have hS : S = boolPER := gpDec_det (gpSame_hu none) db GpDec.bool
  subst hS
  exact ⟨w, c, hw, ec, dc⟩

/-! ## The comparison with `gkTT` -/

/-- **From `gkTT` to `ghTT`**: `fstT` turns a realizer `fork x y` of `gkTT`
into the realizer `x` of `ghTT`. -/
theorem ghTT_of_gkTT {S : Nat} {as : List Tree} {x y a : Tree} (h : gkTT.E S as x y a) :
    Eval fstT a x ∧ ghTT.E S as x y x :=
  ghR_of_gkR gpModel_isModel h

/-- **Evidence depends on the classes only**, unlike the realizers of `gkTT`,
which are the two values. -/
theorem ghTT_E_resp {S : Nat} {as : List Tree} {x x' y y' w : Tree}
    (hx : gpModel.rel S as x x') (hy : gpModel.rel S as y y') :
    ghTT.E S as x y w ↔ ghTT.E S as x' y' w :=
  ghR_E_resp gpModel_isModel hx hy

/-- **Evidence is unique up to the PER.** -/
theorem ghTT_E_unique {S : Nat} {as : List Tree} {x y w w' : Tree}
    (h : ghTT.E S as x y w) (h' : ghTT.E S as x y w') : gpModel.rel S as w w' :=
  ghR_E_unique gpModel_isModel h h'

end Gat
end TreeCalculus
