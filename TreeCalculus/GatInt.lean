/-
# Generalized algebraic theories: an intensional semantics, sorts as objects

The models of `GatModel` compare sorts by their elements: a sort expression
denotes a relation, and a sort equation `Γ ⊢ A = B` holds when the two
relations are equal. `GatHoldsWFSortEq` shows that no such reading makes sort
equations complete (`gw_sortEq_incomplete`: two empty sorts look equal). This
module gives the classical remedy, as in categories with families and
Cartmell's contextual categories: a model interprets each sort, at argument
values, as an *object* (a "type") in a set of its own, with its own equality of
types, and the elements are given over each type.

**Intensional models** (`GyModel V T`). Elements lie in `V`, sort-objects in
`T`. A model gives the object `ty S as : T` of each sort symbol `S` at argument
values `as`, an equality of objects `tyEq`, for each object `a` a relation
`el a` on `V` (the equality of its elements; its domain is the set of
elements), and the operations. Terms evaluate as before, through the
underlying extensional model `toModel` (whose relation at `S`, `as` is
`el (ty S as)`), and a sort expression `A` at an environment `ρ` denotes the
object `sty A ρ`. `I.IsIModel P` asks:
* `tyEq` is symmetric and transitive; each `el (ty S as)` is symmetric and
  transitive;
* *transport*: equal objects have the same element relation;
* every declaration holds (`DeclHoldsI`): a sort symbol sends related
  arguments to equal objects, an operation sends related arguments to related
  results, an axiom relates its two sides, and a **sort axiom equates the two
  objects** (`tyEq`), not merely their element relations.
Transport goes one way only: equal objects have equal elements, and objects
with equal elements need not be equal. That is the whole difference from the
extensional reading.

**The reading** (`HoldsI P I`), with presuppositions, as `HoldsWF` in
`GatHoldsWF`. A sort `Γ ⊢ A` is well formed when its symbol is a sort symbol,
its arguments map related environments of `Γ` to related environments of the
symbol's argument context, and its object is stable (`gyTyStable`: related
environments give equal objects); contexts and telescopes ask this entry by
entry. Typings, equations and argument lists ask what `HoldsWF` asks, with
sorts well formed in this sense. **A sort equation `Γ ⊢ A = B` asks that the
objects of `A` and `B` be equal (`tyEq`) at every environment of `Γ`.**

**Results.**
* Soundness for every judgement form (`gy_sound`), from `Model.sound` for the
  element-level content and an induction on derivations for the object-level
  content (`gy_ty_sound`: derivable sorts have stable objects, derivable sort
  equations equal objects).
* Every intensional model has an extensional model under it
  (`gy_toModel_isModel`), and `HoldsI` implies `HoldsWF` there
  (`gy_holdsI_WF`); on every judgement form other than sort equations they
  agree (`gy_holdsI_iff_WF`).
* **The extensional semantics is a special case** (`Model.gyOfModel`): a model
  `M` with sort-objects the relations of `M` and with equality of objects the
  equality of relations is an intensional model (`gyOfModel_isIModel`), and
  `HoldsI` there is exactly `HoldsWF` for `M`, for every judgement form
  including sort equations (`gy_ofModel_holdsI`).
* Validity (`gyValid`: `HoldsI` in every intensional model over universes in
  `Type`) implies `gwValid` for every form, and is equivalent to it for every
  form but sort equations (`gyValid_gw`, `gwValid_gy`). Completeness, with the
  intensional term model, is in `GatIntTerm`; homomorphisms and initiality in
  `GatIntInit`.

* `GyModel`, `GyModel.toModel`, `GyModel.sty`, `GyModel.DeclHoldsI`, **`GyModel.IsIModel`**
* `GyModel.gyTyStable`, `GyModel.gySortCore`, `GyModel.gyCtx`, `GyModel.gySortWF`
* **`GyModel.HoldsI`**             the intensional reading, with presuppositions
* **`GyModel.gy_toModel_isModel`**   **`I.IsIModel P → I.toModel.IsModel P`**
* `GyModel.gyTyM`, **`GyModel.gy_ty_sound`**   derivable sort equations give equal objects
* **`GyModel.gy_sound`**           **`P.WF → I.IsIModel P → Derivable P J → I.HoldsI P J`**
* `GyModel.gy_sortCore_iff`, `GyModel.gy_ctx_iff`, `GyModel.gy_sortWF_iff`
* **`GyModel.gy_holdsI_iff_WF`**   **`J` not a sort equation → (`I.HoldsI P J ↔ I.toModel.HoldsWF P J`)**
* `GyModel.gy_holdsI_WF`           `I.HoldsI P J → I.toModel.HoldsWF P J`, every form
* `Model.gyOfModel`, `Model.gyOfModel_toModel`, **`Model.gyOfModel_isIModel`**
* **`Model.gy_ofModel_holdsI`**    **`M.gyOfModel.HoldsI P J ↔ M.HoldsWF P J`**, every form
* `gyValid`, **`gyValid_gw`**, **`gwValid_gy`**, `gy_sound_valid`

Not proved here. The models are untyped and "set-level": elements of every
sort lie in one type `V`, objects of every sort in one type `T`, and a model is
not organized as a category with families (no substitution action on types,
no context comprehension as an operation of the model; contexts are read as
sets of environments, as in `GatModel`). So this is not Cartmell's
correspondence between GATs and contextual categories, which needs contextual
categories as a category and an equivalence of categories; that is not
attempted. Element relations are asked to be partial equivalence relations
only at objects of the form `ty S as`, and `tyEq` need not be reflexive.
-/
import TreeCalculus.GatHoldsWFScope

namespace TreeCalculus
namespace Gat

universe u v

/-! ## Intensional models -/

/-- **An intensional model** over elements `V` and sort-objects `T`: each sort
symbol `S` at argument values `as` is an object `ty S as : T`; objects carry
an equality `tyEq` of their own; each object `a` carries the relation
`el a` on `V` (the equality of its elements); each operation symbol is a
function on lists of values. -/
structure GyModel (V : Type u) (T : Type v) where
  ty : Nat → List V → T
  tyEq : T → T → Prop
  el : T → V → V → Prop
  op : Nat → List V → V

namespace GyModel

variable {V : Type u} {T : Type v}

/-- **The underlying extensional model**: the relation of `S` at `as` is the
element relation of the object `ty S as`. -/
def toModel (I : GyModel V T) : Model V where
  rel S as := I.el (I.ty S as)
  op := I.op

variable [Inhabited V]

/-- The object of a sort expression at an environment. -/
def sty (I : GyModel V T) (A : Srt) (ρ : List V) : T := I.ty A.sym (I.toModel.evL ρ A.args)

theorem gy_srel (I : GyModel V T) (A : Srt) (ρ : List V) :
    I.toModel.srel A ρ = I.el (I.sty A ρ) := rfl

/-- Substitution is evaluation at the values of the substitution, for objects. -/
theorem gy_sty_subst (I : GyModel V T) (ρ : List V) (σ : List Tm) (A : Srt)
    (h : A.scoped σ.length = true) : I.sty (A.subst σ) ρ = I.sty A (I.toModel.evL ρ σ) := by
  simp only [sty, Srt.subst]
  rw [I.toModel.evL_substL ρ σ A.args h]

/-- What a declaration asks of an intensional model, the `k`-th declaration
being `D`: a sort symbol sends related arguments to equal objects; an
operation sends related arguments to related results; an axiom relates its two
sides; a sort axiom makes the two objects equal. -/
def DeclHoldsI (I : GyModel V T) (k : Nat) : Decl → Prop
  | .sort Δ => ∀ ρ ρ', I.toModel.envRel Δ ρ ρ' → I.tyEq (I.ty k ρ) (I.ty k ρ')
  | .op Δ B => ∀ ρ ρ', I.toModel.envRel Δ ρ ρ' → I.el (I.sty B ρ) (I.op k ρ) (I.op k ρ')
  | .ax Δ l r A => ∀ ρ, I.toModel.envRel Δ ρ ρ →
      I.el (I.sty A ρ) (I.toModel.ev ρ l) (I.toModel.ev ρ r)
  | .sortAx Δ A B => ∀ ρ, I.toModel.envRel Δ ρ ρ → I.tyEq (I.sty A ρ) (I.sty B ρ)

/-- **`I` is an intensional model of `P`**: equality of objects is symmetric
and transitive, the element relations of the sort symbols are partial
equivalence relations, equal objects have the same elements (transport), and
every declaration holds. -/
structure IsIModel (P : Pres) (I : GyModel V T) : Prop where
  tySymm : ∀ a b, I.tyEq a b → I.tyEq b a
  tyTrans : ∀ a b c, I.tyEq a b → I.tyEq b c → I.tyEq a c
  elSymm : ∀ S as x y, I.el (I.ty S as) x y → I.el (I.ty S as) y x
  elTrans : ∀ S as x y z, I.el (I.ty S as) x y → I.el (I.ty S as) y z → I.el (I.ty S as) x z
  transport : ∀ a b, I.tyEq a b → ∀ x y, I.el a x y ↔ I.el b x y
  decl : ∀ k D, P[k]? = some D → I.DeclHoldsI k D

/-- **The underlying extensional model of an intensional model is a model.** -/
theorem gy_toModel_isModel {P : Pres} {I : GyModel V T} (hI : I.IsIModel P) :
    I.toModel.IsModel P where
  symm := hI.elSymm
  trans := hI.elTrans
  decl := by
    intro k D hk
    have h := hI.decl k D hk
    cases D with
    | sort Δ =>
      intro ρ ρ' hρ x y
      exact hI.transport _ _ (h ρ ρ' hρ) x y
    | op Δ B => exact h
    | ax Δ l r A => exact h
    | sortAx Δ A B =>
      intro ρ hρ x y
      exact hI.transport _ _ (h ρ hρ) x y

/-! ## The intensional reading of judgements -/

/-- The object of `A` is stable: related environments of `Γ` give equal
objects. -/
def gyTyStable (I : GyModel V T) (Γ : Ctx) (A : Srt) : Prop :=
  ∀ ρ ρ', I.toModel.envRel Γ ρ ρ' → I.tyEq (I.sty A ρ) (I.sty A ρ')

/-- A well-formed sort expression in `Γ`: well-formed arguments
(`Model.gwArgsOK`, of the underlying model) and a stable object. -/
def gySortCore (P : Pres) (I : GyModel V T) (Γ : Ctx) (A : Srt) : Prop :=
  I.toModel.gwArgsOK P Γ A ∧ I.gyTyStable Γ A

/-- A well-formed context: each entry is a well-formed sort over the entries
before it. -/
def gyCtx (P : Pres) (I : GyModel V T) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (A : Srt), Γ[i]? = some A → I.gySortCore P (Γ.take i) A

/-- A sort judgement with its presupposition. -/
def gySortWF (P : Pres) (I : GyModel V T) (Γ : Ctx) (A : Srt) : Prop :=
  I.gyCtx P Γ ∧ I.gySortCore P Γ A

/-- **What a judgement says in an intensional model**, with its
presuppositions. As `Model.HoldsWF`, except that sorts are well formed when
their objects are stable, and **a sort equation says that the two objects are
equal** at every environment of the context. -/
def HoldsI (P : Pres) (I : GyModel V T) : Judgement → Prop
  | .tele Γ Δ => ∀ (i : Nat) (A : Srt), Δ[i]? = some A → I.gySortWF P (Γ ++ Δ.take i) A
  | .sort Γ A => I.gySortWF P Γ A
  | .tm Γ t A => I.gySortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A)
  | .tmEq Γ t u A => I.gySortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A) ∧
      I.toModel.Holds (.tm Γ u A) ∧ I.toModel.Holds (.tmEq Γ t u A)
  | .sortEq Γ A B => I.gySortWF P Γ A ∧ I.gySortWF P Γ B ∧
      ∀ ρ, I.toModel.envRel Γ ρ ρ → I.tyEq (I.sty A ρ) (I.sty B ρ)
  | .args Γ σ ts Δ => I.gyCtx P Γ ∧ (∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧
      I.toModel.Holds (.args Γ σ ts Δ)
  | .argsEq Γ σ ss ts Δ => I.gyCtx P Γ ∧ (∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧
      I.toModel.Holds (.args Γ σ ss Δ) ∧ I.toModel.Holds (.args Γ σ ts Δ) ∧
      I.toModel.Holds (.argsEq Γ σ ss ts Δ)

/-! ## Soundness -/

/-- The object-level content of a judgement: stability of a sort's object,
equality of the objects of a sort equation. -/
def gyTyM (I : GyModel V T) : Judgement → Prop
  | .sort Γ A => I.gyTyStable Γ A
  | .sortEq Γ A B => ∀ ρ, I.toModel.envRel Γ ρ ρ → I.tyEq (I.sty A ρ) (I.sty B ρ)
  | _ => True

/-- **Soundness at the level of objects**: in a scoped presentation, a
derivable sort has a stable object and a derivable sort equation equates
objects, in every intensional model. -/
theorem gy_ty_sound {P : Pres} (hP : P.scoped = true) {I : GyModel V T} (hI : I.IsIModel P)
    {J : Judgement} (h : Derivable P J) : I.gyTyM J := by
  have hM := gy_toModel_isModel hI
  induction h with
  | @sortSym Γ S Δ σ hS d _ =>
    intro ρ ρ' hρ
    have h1 := Model.sound hP hM d ρ ρ' hρ
    have hlen := Model.len_of_argsRel h1 (I.toModel.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hP hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    rw [I.toModel.argsRel_subst ρ σ Δ _ _ hD] at h1
    exact hI.decl S _ hS _ _ h1
  | sortRefl _ ih =>
    intro ρ hρ
    exact ih ρ ρ hρ
  | sortSymm _ ih =>
    intro ρ hρ
    exact hI.tySymm _ _ (ih ρ hρ)
  | sortTrans _ _ ih1 ih2 =>
    intro ρ hρ
    exact hI.tyTrans _ _ _ (ih1 ρ hρ) (ih2 ρ hρ)
  | @sortCong Γ S Δ σ τ hS d _ =>
    intro ρ hρ
    have h1 := Model.sound hP hM d ρ hρ
    have hlen := Model.len_of_argsRel h1 (I.toModel.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hP hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    rw [I.toModel.argsRel_subst ρ σ Δ _ _ hD] at h1
    exact hI.decl S _ hS _ _ h1
  | @sortAx Γ k Δ A B σ hk d _ =>
    intro ρ hρ
    have h1 := Model.sound hP hM d ρ ρ hρ
    have hlen := Model.len_of_argsRel h1 (I.toModel.evL_length ρ σ)
    have hD := Pres.scoped_get hP hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    rw [← hlen] at hD
    rw [I.toModel.argsRel_subst ρ σ Δ _ _ hD.1.1] at h1
    rw [I.gy_sty_subst ρ σ A hD.1.2, I.gy_sty_subst ρ σ B hD.2]
    exact hI.decl k _ hk _ h1
  | teleNil => trivial
  | teleCons => trivial
  | var => trivial
  | op => trivial
  | conv => trivial
  | refl => trivial
  | symm => trivial
  | trans => trivial
  | convEq => trivial
  | opCong => trivial
  | ax => trivial
  | argsNil => trivial
  | argsCons => trivial
  | argsEqNil => trivial
  | argsEqCons => trivial

section
variable {P : Pres} {I : GyModel V T}

theorem gy_sortCore_sound (hP : P.WF) (hI : I.IsIModel P) {Γ : Ctx} {A : Srt}
    (h : Derivable P (.sort Γ A)) : I.gySortCore P Γ A :=
  And.intro (Model.gw_argsOK_sound hP (gy_toModel_isModel hI) h)
    (gy_ty_sound (Pres.scoped_of_WF hP) hI h)

theorem gy_ctx_sound (hP : P.WF) (hI : I.IsIModel P) {Γ : Ctx} (h : Derivable P (.ctx Γ)) :
    I.gyCtx P Γ := by
  intro i A hi
  have h1 := gm_tele_get h hi
  simp only [List.nil_append] at h1
  exact gy_sortCore_sound hP hI h1

theorem gy_sortWF_sound (hP : P.WF) (hI : I.IsIModel P) {Γ : Ctx} {A : Srt}
    (h : Derivable P (.sort Γ A)) : I.gySortWF P Γ A :=
  And.intro (gy_ctx_sound hP hI (ggCtxOf h)) (gy_sortCore_sound hP hI h)

/-- **Soundness of the intensional reading**: in a well-formed presentation,
every derivable judgement, of every form, holds with its presuppositions in
every intensional model. -/
theorem gy_sound (hP : P.WF) (hI : I.IsIModel P) {J : Judgement} (h : Derivable P J) :
    I.HoldsI P J := by
  have hM := gy_toModel_isModel hI
  cases J with
  | tele Γ Δ =>
    intro i A hi
    exact gy_sortWF_sound hP hI (gm_tele_get h hi)
  | sort Γ A => exact gy_sortWF_sound hP hI h
  | tm Γ t A =>
    show I.gySortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A)
    exact ⟨gy_sortWF_sound hP hI (gw_presup_tm hP h), Model.sound_of_WF hP hM h⟩
  | tmEq Γ t u A =>
    have hp := gm_presup hP h
    simp only [gmPreM] at hp
    show I.gySortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A) ∧ I.toModel.Holds (.tm Γ u A) ∧
      I.toModel.Holds (.tmEq Γ t u A)
    exact ⟨gy_sortWF_sound hP hI (gw_presup_tm hP hp.1), Model.sound_of_WF hP hM hp.1,
      Model.sound_of_WF hP hM hp.2, Model.sound_of_WF hP hM h⟩
  | sortEq Γ A B =>
    have hp := gw_presup_sortEq hP h
    show I.gySortWF P Γ A ∧ I.gySortWF P Γ B ∧
      ∀ ρ, I.toModel.envRel Γ ρ ρ → I.tyEq (I.sty A ρ) (I.sty B ρ)
    exact ⟨gy_sortWF_sound hP hI hp.1, gy_sortWF_sound hP hI hp.2,
      gy_ty_sound (Pres.scoped_of_WF hP) hI h⟩
  | args Γ σ ts Δ =>
    show I.gyCtx P Γ ∧ (∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧ I.toModel.Holds (.args Γ σ ts Δ)
    refine ⟨gy_ctx_sound hP hI (gm_args_ctx h), fun A hA => ?_, Model.sound_of_WF hP hM h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    obtain ⟨t, _, ht⟩ := gm_args_nth h hi
    exact gy_sortCore_sound hP hI (gw_presup_tm hP ht)
  | argsEq Γ σ ss ts Δ =>
    have hp := gm_presup hP h
    simp only [gmPreM] at hp
    show I.gyCtx P Γ ∧ (∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧
      I.toModel.Holds (.args Γ σ ss Δ) ∧ I.toModel.Holds (.args Γ σ ts Δ) ∧
      I.toModel.Holds (.argsEq Γ σ ss ts Δ)
    refine ⟨gy_ctx_sound hP hI (gm_argsEq_ctx h), fun A hA => ?_, Model.sound_of_WF hP hM hp.1,
      Model.sound_of_WF hP hM hp.2, Model.sound_of_WF hP hM h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    obtain ⟨t, _, ht⟩ := gm_args_nth hp.1 hi
    exact gy_sortCore_sound hP hI (gw_presup_tm hP ht)

/-! ## Agreement with the extensional reading of the underlying model -/

/-- In an intensional model, well-formed arguments give a stable object. -/
theorem gy_tyStable_of_argsOK (hI : I.IsIModel P) {Γ : Ctx} {A : Srt}
    (h : I.toModel.gwArgsOK P Γ A) : I.gyTyStable Γ A := by
  obtain ⟨Δ, hS, hm⟩ := h
  intro ρ ρ' hρ
  exact hI.decl A.sym _ hS _ _ (hm ρ ρ' hρ)

theorem gy_sortCore_iff (hI : I.IsIModel P) {Γ : Ctx} {A : Srt} :
    I.gySortCore P Γ A ↔ I.toModel.gwSortCore P Γ A :=
  ⟨fun h => (Model.gw_sortCore_iff (gy_toModel_isModel hI)).2 h.1,
    fun h => And.intro h.1 (gy_tyStable_of_argsOK hI h.1)⟩

theorem gy_ctx_iff (hI : I.IsIModel P) {Γ : Ctx} : I.gyCtx P Γ ↔ I.toModel.gwCtx P Γ := by
  unfold gyCtx Model.gwCtx
  exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => gy_sortCore_iff hI

theorem gy_sortWF_iff (hI : I.IsIModel P) {Γ : Ctx} {A : Srt} :
    I.gySortWF P Γ A ↔ I.toModel.gwSortWF P Γ A := by
  unfold gySortWF Model.gwSortWF
  exact and_congr (gy_ctx_iff hI) (gy_sortCore_iff hI)

/-- **On every judgement form but sort equations, the intensional reading is
the extensional reading of the underlying model.** -/
theorem gy_holdsI_iff_WF (hI : I.IsIModel P) {J : Judgement} (hJ : ∀ Γ A B, J ≠ .sortEq Γ A B) :
    I.HoldsI P J ↔ I.toModel.HoldsWF P J := by
  cases J with
  | tele Γ Δ =>
    show (∀ (i : Nat) (A : Srt), Δ[i]? = some A → I.gySortWF P (Γ ++ Δ.take i) A) ↔
      (∀ (i : Nat) (A : Srt), Δ[i]? = some A → I.toModel.gwSortWF P (Γ ++ Δ.take i) A)
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => gy_sortWF_iff hI
  | sort Γ A => exact gy_sortWF_iff hI (Γ := Γ) (A := A)
  | tm Γ t A =>
    show I.gySortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A) ↔
      I.toModel.gwSortWF P Γ A ∧ I.toModel.Holds (.tm Γ t A)
    exact and_congr (gy_sortWF_iff hI) Iff.rfl
  | tmEq Γ t u A =>
    show I.gySortWF P Γ A ∧ (I.toModel.Holds (.tm Γ t A) ∧ I.toModel.Holds (.tm Γ u A) ∧
        I.toModel.Holds (.tmEq Γ t u A)) ↔
      I.toModel.gwSortWF P Γ A ∧ (I.toModel.Holds (.tm Γ t A) ∧ I.toModel.Holds (.tm Γ u A) ∧
        I.toModel.Holds (.tmEq Γ t u A))
    exact and_congr (gy_sortWF_iff hI) Iff.rfl
  | sortEq Γ A B => exact absurd rfl (hJ Γ A B)
  | args Γ σ ts Δ =>
    show I.gyCtx P Γ ∧ ((∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧
        I.toModel.Holds (.args Γ σ ts Δ)) ↔
      I.toModel.gwCtx P Γ ∧ ((∀ A ∈ Δ, I.toModel.gwSortCore P Γ (A.subst σ)) ∧
        I.toModel.Holds (.args Γ σ ts Δ))
    exact and_congr (gy_ctx_iff hI)
      (and_congr (forall_congr' fun _ => imp_congr_right fun _ => gy_sortCore_iff hI) Iff.rfl)
  | argsEq Γ σ ss ts Δ =>
    show I.gyCtx P Γ ∧ ((∀ A ∈ Δ, I.gySortCore P Γ (A.subst σ)) ∧
        (I.toModel.Holds (.args Γ σ ss Δ) ∧ I.toModel.Holds (.args Γ σ ts Δ) ∧
          I.toModel.Holds (.argsEq Γ σ ss ts Δ))) ↔
      I.toModel.gwCtx P Γ ∧ ((∀ A ∈ Δ, I.toModel.gwSortCore P Γ (A.subst σ)) ∧
        (I.toModel.Holds (.args Γ σ ss Δ) ∧ I.toModel.Holds (.args Γ σ ts Δ) ∧
          I.toModel.Holds (.argsEq Γ σ ss ts Δ)))
    exact and_congr (gy_ctx_iff hI)
      (and_congr (forall_congr' fun _ => imp_congr_right fun _ => gy_sortCore_iff hI) Iff.rfl)

/-- **The intensional reading implies the extensional one** of the underlying
model, for every judgement form: equal objects have equal element relations. -/
theorem gy_holdsI_WF (hI : I.IsIModel P) {J : Judgement} (h : I.HoldsI P J) :
    I.toModel.HoldsWF P J := by
  cases J with
  | sortEq Γ A B =>
    obtain ⟨hA, hB, hAB⟩ := h
    show I.toModel.gwSortWF P Γ A ∧ I.toModel.gwSortWF P Γ B ∧ I.toModel.Holds (.sortEq Γ A B)
    exact ⟨(gy_sortWF_iff hI).1 hA, (gy_sortWF_iff hI).1 hB,
      fun ρ hρ x y => hI.transport _ _ (hAB ρ hρ) x y⟩
  | tele => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h
  | sort => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h
  | tm => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h
  | tmEq => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h
  | args => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h
  | argsEq => exact (gy_holdsI_iff_WF hI (by intro _ _ _ e; cases e)).1 h

end

end GyModel

/-! ## The extensional semantics as a special case -/

namespace Model

variable {V : Type u}

/-- **An extensional model as an intensional one**: the object of `S` at `as`
is the relation `M.rel S as` itself, two objects are equal when they are the
same relation (relate the same pairs), and the elements of an object are the
pairs it relates. -/
def gyOfModel (M : Model V) : GyModel V (V → V → Prop) where
  ty := M.rel
  tyEq r s := ∀ x y, r x y ↔ s x y
  el r := r
  op := M.op

theorem gyOfModel_toModel (M : Model V) : M.gyOfModel.toModel = M := rfl

variable [Inhabited V]

/-- **A model is an intensional model**, with relations as objects. -/
theorem gyOfModel_isIModel {P : Pres} {M : Model V} (hM : M.IsModel P) :
    M.gyOfModel.IsIModel P where
  tySymm _ _ h x y := (h x y).symm
  tyTrans _ _ _ h1 h2 x y := (h1 x y).trans (h2 x y)
  elSymm := hM.symm
  elTrans := hM.trans
  transport _ _ h := h
  decl k D hk := by
    cases D <;> exact hM.decl k _ hk

/-- **In a model read intensionally, `HoldsI` is `HoldsWF`**, for every
judgement form, sort equations included: there the equality of objects is the
equality of relations. -/
theorem gy_ofModel_holdsI (M : Model V) (P : Pres) (J : Judgement) :
    M.gyOfModel.HoldsI P J ↔ M.HoldsWF P J := by
  cases J <;> exact Iff.rfl

end Model

/-! ## Validity -/

/-- **Intensional validity**: `J` holds in the sense of `HoldsI` in every
intensional model of `P` with elements and objects in `Type`. -/
def gyValid (P : Pres) (J : Judgement) : Prop :=
  ∀ (V T : Type) [Inhabited V] (I : GyModel V T), I.IsIModel P → I.HoldsI P J

section
variable {P : Pres} {J : Judgement}

/-- **Intensional validity implies extensional validity**, for every form:
every model is an intensional model. -/
theorem gyValid_gw (H : gyValid P J) : gwValid P J := by
  intro V _ M hM
  exact (Model.gy_ofModel_holdsI M P J).1
    (H V (V → V → Prop) M.gyOfModel (Model.gyOfModel_isIModel hM))

/-- For every form but sort equations, **extensional validity implies
intensional validity**. -/
theorem gwValid_gy (hJ : ∀ Γ A B, J ≠ .sortEq Γ A B) (H : gwValid P J) : gyValid P J := by
  intro V T _ I hI
  exact (GyModel.gy_holdsI_iff_WF hI hJ).2 (H V I.toModel (GyModel.gy_toModel_isModel hI))

/-- Soundness, as validity. -/
theorem gy_sound_valid (hP : P.WF) (h : Derivable P J) : gyValid P J := by
  intro V T _ I hI
  exact GyModel.gy_sound hP hI h

end

end Gat
end TreeCalculus
