/-
# Generalized algebraic theories: the term model and completeness

Soundness (`Model.sound`) says that every derivable judgement holds in every
model. This module proves the converse for term and equation judgements, by
the term model: in a well-formed presentation, a scoped equation in a
derivable context is derivable as soon as it holds in every model, and in
fact as soon as it holds in one model, the term model over its context.

**The term model** (`gqModel P Γ`). Its universe is the type `Tm` of terms;
the operations are the term constructors (`f` applied to `ts` is `.op f ts`),
and the relation of a sort symbol `S` at argument terms `as` relates `t` and
`u` exactly when `Γ ⊢ t = u : S(as)` is derivable. In an environment `ρ` (a
list of terms) a scoped term evaluates to its instance `t[ρ]` (`gqEv`), a
scoped sort expression `A` denotes derivable equality at `A[ρ]` (`gqSrel`),
and two environments are related by a scoped telescope `Θ` exactly when
`Γ ⊢ ρ = ρ' : Θ` (`gqArgsRel_iff`, `gqEnvRel_iff`). The relations are
partial equivalence relations by the rules for symmetry and transitivity, and
their domain is the typable terms (`gqModel_dom`: `t` is related to itself at
`A` iff `Γ ⊢ t : A`, by the presupposition lemma `gm_presup`). For a
well-formed presentation and a derivable context, every declaration holds
(`gqModel_isModel`): sort and operation symbols respect equal arguments by
the congruence rules, and an axiom holds at an environment of its context
because that environment, an equal pair `Γ ⊢ ρ = ρ : Θ`, is a substitution
`Γ ⊢ ρ : Θ` by presupposition, so the axiom rule applies.

**Completeness.** The *generic environment* of `Γ` is `var 0, …, var (n-1)`
(`gmIds`); it is an environment of `Γ` in the term model (`gqGen_env`), and a
scoped term evaluates to itself there. So an equation `Γ ⊢ t = u : A` that
holds in the term model holds at the generic environment, which says that it
is derivable (`gq_complete_tmEq`); a typing `Γ ⊢ t : A` that holds there
gives `Γ ⊢ t = t : A`, hence `Γ ⊢ t : A` (`gq_complete_tm`). With soundness
this gives the two headlines: for a well-formed `P`,
`Derivable P (Γ ⊢ t = u : A) ↔ ⊢ Γ ∧ scoped ∧ valid` and the same for
`Γ ⊢ t : A` (`gq_tmEq_iff`, `gq_tm_iff`), where *valid* (`gqValid`) means
holding in every model of `P` over every universe in `Type`. The two side
conditions are what derivability gives besides validity, and validity alone
does not imply them: with no declarations, an undeclared sort `A` and
`Γ = [A]`, the scoped judgement `Γ ⊢ var 0 : A` holds in every model (an
environment of `Γ` already supplies the element) but `⊢ Γ` is not derivable. A
non-derivable scoped equation in a derivable context therefore always has a
countermodel, the term model (`gq_tmEq_not_iff`).

**Sorts.** For sort *equations* completeness is proved only at inhabited
sorts (and the term model alone cannot do better: two sorts with no terms at
all have the same, empty, relation in it): if some `Γ ⊢ t : A` is derivable
and `Γ ⊢ A = B` holds in the term model, then `Γ ⊢ t : B` and uniqueness of sorts (`gq_sort_unique`, from the
inversion lemma `gq_inv`: a typed variable or operation has its declared sort
up to sort equality) give `Γ ⊢ A = B` (`gq_complete_sortEq`,
`gq_sortEq_iff`). For sort *judgements* `Γ ⊢ A` completeness is false with
`Holds` as defined in `GatModel`: it asks only that `A` give the same
relation at related environments, which every sort expression in the empty
context does. `gq_sort_incomplete` is a concrete counterexample, a sort
expression `F(c)` with an undeclared constant `c` that holds in every model
(of anything) and is not derivable.

* **`gqModel`**                   the term model of `P` over `Γ`
* `gqEv`, `gqEvL`, `gqSrel`, `gqArgsRel_iff`, `gqEnvRel_iff`   evaluation is substitution;
                                  sorts are derivable equality; related environments are
                                  equal substitutions
* `gqArgsEq_refl`, **`gqGen_env`**   the generic environment `var 0, …, var (n-1)` is an
                                  environment of `Γ`
* **`gqModel_isModel`**           **`P.WF → ⊢ Γ → (gqModel P Γ).IsModel P`**
* `gqModel_dom`                   **`t` is in the sort `A` at the generic environment iff
                                  `Γ ⊢ t : A`**
* **`gq_complete_tmEq`**, **`gq_complete_tm`**   holding in the term model gives derivability
* `gqValid`, **`gq_tmEq_iff`**, **`gq_tm_iff`**
                                  **`Derivable P (Γ ⊢ t = u : A) ↔ ⊢ Γ ∧ scoped ∧ gqValid`**
                                  (likewise for `Γ ⊢ t : A`), for well-formed `P`
* `gq_tmEq_not_iff`               a non-derivable equation fails in the term model
* `gqInvM`, `gqCtx_sort`, **`gq_inv`**, **`gq_sort_unique`**
                                  inversion for typed variables and operations; uniqueness of
                                  sorts up to sort equality
* `gq_complete_sortEq`, `gq_sortEq_iff`   completeness for sort equations at an inhabited sort
* `gqFamPres`, **`gq_sort_incomplete`**   sort judgements are not complete for `Holds`

Not proved here. Completeness for sort judgements is false for the present
`Holds` (above); a semantics in which it holds would have to see the
well-formedness of argument terms, which `Holds (Γ ⊢ A)` does not. That
semantics is `HoldsWF` (`GatHoldsWF`), for which every judgement form except
sort equations is complete with no side conditions (`gw_complete`). For sort
equations between uninhabited sorts completeness for all models is open here;
`GatHoldsWFSortEq` later shows it false for extensional models (two empty
sorts are equal in every model, `gw_sortEq_incomplete`).
Completeness for models in sets (`SetModel`; it would need a quotient of the term model) is
not proved. Completeness for
the auxiliary `args`/`argsEq` forms and for telescopes is not stated.
Validity quantifies over universes in `Type` only (the term model lives
there). All of this is for well-formed presentations (`P.WF`); the
presupposition lemma it rests on needs well-formedness.
-/
import TreeCalculus.GatMorphPresup
import TreeCalculus.GatMigHom

namespace TreeCalculus
namespace Gat

/-! ## The term model -/

/-- **The term model of `P` over the context `Γ`.** Its elements are terms,
the operations are the term constructors, and the relation of the sort symbol
`S` at the argument terms `as` relates `t` and `u` exactly when
`Γ ⊢ t = u : S(as)` is derivable. -/
def gqModel (P : Pres) (Γ : Ctx) : Model Tm where
  rel S as t u := Derivable P (.tmEq Γ t u ⟨S, as⟩)
  op f ts := .op f ts

section
variable {P : Pres} {Γ : Ctx}

mutual
/-- In the term model a scoped term evaluates to its instance. -/
theorem gqEv (ρ : List Tm) : ∀ t : Tm, t.scoped ρ.length = true →
    (gqModel P Γ).ev ρ t = t.subst ρ
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    rw [Model.ev_op, Tm.subst_op, gqEvL ρ ts h]
    rfl
/-- `gqEv` on lists. -/
theorem gqEvL (ρ : List Tm) : ∀ ts : List Tm, Tm.scopedL ρ.length ts = true →
    (gqModel P Γ).evL ρ ts = ts.map (Tm.subst ρ)
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    rw [Model.evL_cons, gqEv ρ t h.1, gqEvL ρ ts h.2, List.map_cons]
end

/-- In the term model a scoped sort expression denotes derivable equality at
its instance. -/
theorem gqSrel (η : List Tm) (A : Srt) (hA : A.scoped η.length = true) (x y : Tm) :
    (gqModel P Γ).srel A η x y ↔ Derivable P (.tmEq Γ x y (A.subst η)) := by
  show (gqModel P Γ).rel A.sym ((gqModel P Γ).evL η A.args) x y ↔
    Derivable P (.tmEq Γ x y ⟨A.sym, Tm.substL η A.args⟩)
  rw [gqEvL η A.args hA, Tm.substL_eq_map]
  exact Iff.rfl

/-- Related argument lists of a scoped telescope are derivably equal ones. -/
theorem gqArgsRel_iff (hΓ : Derivable P (.ctx Γ)) (η : List Tm) :
    ∀ (Θ : Ctx) (xs ys : List Tm), Ctx.scoped η.length Θ = true →
      ((gqModel P Γ).argsRel Θ η xs ys ↔ Derivable P (.argsEq Γ η xs ys Θ))
  | [], [], [], _ => ⟨fun _ => .argsEqNil hΓ, fun _ => (gqModel P Γ).argsRel_nil_nil η⟩
  | [], [], _ :: _, _ => ⟨fun h => by simp [Model.argsRel] at h, fun h => by cases h⟩
  | [], _ :: _, _, _ => ⟨fun h => by simp [Model.argsRel] at h, fun h => by cases h⟩
  | _ :: _, [], _, _ => ⟨fun h => by simp [Model.argsRel] at h, fun h => by cases h⟩
  | _ :: _, _ :: _, [], _ => ⟨fun h => by simp [Model.argsRel] at h, fun h => by cases h⟩
  | A :: Θ, x :: xs, y :: ys, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    rw [Model.argsRel_cons_cons, gqSrel η A h.1, gqArgsRel_iff hΓ η Θ xs ys h.2]
    constructor
    · rintro ⟨h1, h2⟩
      exact .argsEqCons h1 h2
    · intro h'
      cases h' with
      | argsEqCons h1 h2 => exact ⟨h1, h2⟩

/-- **Related environments of a scoped context `Θ` in the term model are equal
substitutions** `Γ ⊢ ρ = ρ' : Θ`. -/
theorem gqEnvRel_iff (hP : P.scoped = true) (hΓ : Derivable P (.ctx Γ)) {Θ : Ctx}
    (hΘ : Ctx.scoped Θ.length Θ = true) (ρ ρ' : List Tm) :
    (gqModel P Γ).envRel Θ ρ ρ' ↔ Derivable P (.argsEq Γ ρ ρ ρ' Θ) := by
  unfold Model.envRel
  constructor
  · intro h
    have hl := ((gqModel P Γ).argsRel_length h).1
    exact (gqArgsRel_iff hΓ ρ Θ ρ ρ' (by rw [hl]; exact hΘ)).1 h
  · intro h
    have hl : ρ.length = Θ.length := (Derivable.scoped hP h).1
    exact (gqArgsRel_iff hΓ ρ Θ ρ ρ' (by rw [hl]; exact hΘ)).2 h

end

/-- Reflexivity for argument lists. -/
theorem gqArgsEq_refl {P : Pres} : ∀ {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx},
    Derivable P (.args Γ σ ts Δ) → Derivable P (.argsEq Γ σ ts ts Δ)
  | _, _, _, [], h => by
    cases h with
    | argsNil hΓ => exact .argsEqNil hΓ
  | _, _, _, _ :: _, h => by
    cases h with
    | argsCons h1 h2 => exact .argsEqCons (.refl h1) (gqArgsEq_refl h2)

section
variable {P : Pres} {Γ : Ctx}

/-- **The generic environment** `var 0, …, var (n-1)` is an environment of a
derivable context `Γ` in the term model over `Γ`. -/
theorem gqGen_env (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) :
    (gqModel P Γ).envRel Γ (gmIds Γ.length) (gmIds Γ.length) := by
  have hsc := Pres.scoped_of_WF hP
  have hΓsc : Ctx.scoped Γ.length Γ = true := teleScoped_ctx (Derivable.scoped hsc hΓ)
  exact (gqEnvRel_iff hsc hΓ hΓsc _ _).2 (gqArgsEq_refl (gm_ids_args hsc hΓ))

/-- **The term model is a model**, for a well-formed presentation and a
derivable context. -/
theorem gqModel_isModel (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) : (gqModel P Γ).IsModel P where
  symm := fun _ _ _ _ h => Derivable.symm h
  trans := fun _ _ _ _ _ h1 h2 => Derivable.trans h1 h2
  decl := by
    intro k D hk
    have hsc := Pres.scoped_of_WF hP
    have hD := Pres.scoped_get hsc hk
    cases D with
    | sort Θ =>
      simp only [Decl.scoped] at hD
      intro ρ ρ' hρ x y
      have he := (gqEnvRel_iff hsc hΓ hD ρ ρ').1 hρ
      have hs : Derivable P (.sortEq Γ ⟨k, ρ⟩ ⟨k, ρ'⟩) := Derivable.sortCong hk he
      show Derivable P (.tmEq Γ x y ⟨k, ρ⟩) ↔ Derivable P (.tmEq Γ x y ⟨k, ρ'⟩)
      exact ⟨fun h => Derivable.convEq h hs, fun h => Derivable.convEq h (Derivable.sortSymm hs)⟩
    | op Θ B =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ ρ' hρ
      have he := (gqEnvRel_iff hsc hΓ hD.1 ρ ρ').1 hρ
      have hl : ρ.length = Θ.length := (Derivable.scoped hsc he).1
      rw [gqSrel ρ B (by rw [hl]; exact hD.2)]
      exact Derivable.opCong hk he
    | ax Θ l r A =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ hρ
      have he := (gqEnvRel_iff hsc hΓ hD.1.1.1 ρ ρ).1 hρ
      have hl : ρ.length = Θ.length := (Derivable.scoped hsc he).1
      have hp := gm_presup hP he
      simp only [gmPreM] at hp
      rw [gqSrel ρ A (by rw [hl]; exact hD.2), gqEv ρ l (by rw [hl]; exact hD.1.1.2),
        gqEv ρ r (by rw [hl]; exact hD.1.2)]
      exact Derivable.ax hk hp.1
    | sortAx Θ A B =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ hρ x y
      have he := (gqEnvRel_iff hsc hΓ hD.1.1 ρ ρ).1 hρ
      have hl : ρ.length = Θ.length := (Derivable.scoped hsc he).1
      have hp := gm_presup hP he
      simp only [gmPreM] at hp
      have hs : Derivable P (.sortEq Γ (A.subst ρ) (B.subst ρ)) := Derivable.sortAx hk hp.1
      rw [gqSrel ρ A (by rw [hl]; exact hD.1.2), gqSrel ρ B (by rw [hl]; exact hD.2)]
      exact ⟨fun h => Derivable.convEq h hs, fun h => Derivable.convEq h (Derivable.sortSymm hs)⟩

/-- **The domain of a sort in the term model is the typable terms**: at the
generic environment, `t` is related to itself by a scoped `A` iff
`Γ ⊢ t : A` is derivable. -/
theorem gqModel_dom (hP : P.WF) {A : Srt} (hA : A.scoped Γ.length = true) (t : Tm) :
    (gqModel P Γ).srel A (gmIds Γ.length) t t ↔ Derivable P (.tm Γ t A) := by
  rw [gqSrel (gmIds Γ.length) A (by rw [gm_ids_length]; exact hA), gm_srt_subst_ids A hA]
  constructor
  · intro h
    have hp := gm_presup hP h
    simp only [gmPreM] at hp
    exact hp.1
  · intro h
    exact Derivable.refl h

/-! ## Completeness for terms and equations -/

/-- **Completeness for equations**: a scoped equation in a derivable context
that holds in the term model over its context is derivable. -/
theorem gq_complete_tmEq (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {t u : Tm} {A : Srt}
    (ht : t.scoped Γ.length = true) (hu : u.scoped Γ.length = true)
    (hA : A.scoped Γ.length = true) (H : (gqModel P Γ).Holds (.tmEq Γ t u A)) :
    Derivable P (.tmEq Γ t u A) := by
  have h := H (gmIds Γ.length) (gqGen_env hP hΓ)
  have hl := gm_ids_length Γ.length
  rw [gqSrel (gmIds Γ.length) A (by rw [hl]; exact hA), gqEv (gmIds Γ.length) t (by rw [hl]; exact ht),
    gqEv (gmIds Γ.length) u (by rw [hl]; exact hu), gm_subst_ids t ht, gm_subst_ids u hu,
    gm_srt_subst_ids A hA] at h
  exact h

/-- **Completeness for typing**: a scoped typing judgement in a derivable
context that holds in the term model over its context is derivable. -/
theorem gq_complete_tm (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {t : Tm} {A : Srt}
    (ht : t.scoped Γ.length = true) (hA : A.scoped Γ.length = true)
    (H : (gqModel P Γ).Holds (.tm Γ t A)) : Derivable P (.tm Γ t A) := by
  have h := H (gmIds Γ.length) (gmIds Γ.length) (gqGen_env hP hΓ)
  have hl := gm_ids_length Γ.length
  rw [gqEv (gmIds Γ.length) t (by rw [hl]; exact ht), gm_subst_ids t ht] at h
  exact (gqModel_dom hP hA t).1 h

end

/-- **Validity**: `J` holds in every model of `P` over every universe in
`Type`. -/
def gqValid (P : Pres) (J : Judgement) : Prop :=
  ∀ (V : Type) [Inhabited V] (M : Model V), M.IsModel P → M.Holds J

section
variable {P : Pres} {Γ : Ctx}

/-- **Completeness and soundness for equations.** In a well-formed
presentation, an equation is derivable iff its context is derivable, it is
scoped, and it holds in every model. -/
theorem gq_tmEq_iff (hP : P.WF) {t u : Tm} {A : Srt} :
    Derivable P (.tmEq Γ t u A) ↔
      Derivable P (.ctx Γ) ∧ (Judgement.tmEq Γ t u A).scoped ∧ gqValid P (.tmEq Γ t u A) := by
  constructor
  · intro h
    refine ⟨ggCtxOf h, Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.sound_of_WF hP hM h
  · rintro ⟨hΓ, hsc, H⟩
    exact gq_complete_tmEq hP hΓ hsc.1 hsc.2.1 hsc.2.2 (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ))

/-- **Completeness and soundness for typing.** In a well-formed presentation,
a typing judgement is derivable iff its context is derivable, it is scoped,
and it holds in every model. -/
theorem gq_tm_iff (hP : P.WF) {t : Tm} {A : Srt} :
    Derivable P (.tm Γ t A) ↔
      Derivable P (.ctx Γ) ∧ (Judgement.tm Γ t A).scoped ∧ gqValid P (.tm Γ t A) := by
  constructor
  · intro h
    refine ⟨ggCtxOf h, Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.sound_of_WF hP hM h
  · rintro ⟨hΓ, hsc, H⟩
    exact gq_complete_tm hP hΓ hsc.1 hsc.2 (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ))

/-- The term model is a universal countermodel: a scoped equation in a
derivable context is not derivable iff it fails in the term model over its
context. -/
theorem gq_tmEq_not_iff (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {t u : Tm} {A : Srt}
    (hsc : (Judgement.tmEq Γ t u A).scoped) :
    ¬ Derivable P (.tmEq Γ t u A) ↔ ¬ (gqModel P Γ).Holds (.tmEq Γ t u A) := by
  constructor
  · intro hn H
    exact hn (gq_complete_tmEq hP hΓ hsc.1 hsc.2.1 hsc.2.2 H)
  · intro hn h
    exact hn (Model.sound_of_WF hP (gqModel_isModel hP hΓ) h)

end

/-! ## Inversion, uniqueness of sorts, and sort equations -/

/-- What inversion says about a typing judgement: a variable has the sort of
its context entry, an operation the result sort of its declaration at its
arguments, which form a substitution, both up to sort equality. -/
def gqInvM (P : Pres) : Judgement → Prop
  | .tm Γ (.var i) C => ∃ A, Γ[i]? = some A ∧ Derivable P (.sortEq Γ A C)
  | .tm Γ (.op f σ) C => ∃ Δ B, P[f]? = some (.op Δ B) ∧ Derivable P (.args Γ σ σ Δ) ∧
      Derivable P (.sortEq Γ (B.subst σ) C)
  | _ => True

/-- Every entry of a derivable context is a sort in the whole context. -/
theorem gqCtx_sort {P : Pres} (hP : P.scoped = true) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ))
    {i : Nat} {A : Srt} (hi : Γ[i]? = some A) : Derivable P (.sort Γ A) := by
  have hΓsc0 : teleScoped 0 Γ = true := Derivable.scoped hP hΓ
  have hA0 : Derivable P (.sort (Γ.take i) A) := by
    have := gm_tele_get hΓ hi
    simpa using this
  have hil : i < Γ.length := lt_of_getElem?_some hi
  have hAi : A.scoped i = true := by
    have := teleScoped_get hΓsc0 hi
    simpa using this
  have hids : (gmIds Γ.length).take i = gmIds i := by
    apply List.ext_getElem
    · simp only [gmIds, List.length_take, List.length_map, List.length_range]
      omega
    · intro j _ _
      simp [gmIds]
  have hargs : Derivable P (.args Γ (gmIds i) (gmIds i) (Γ.take i)) := by
    have h1 := gm_args_take i (gm_ids_args hP hΓ)
    rw [hids] at h1
    refine gm_args_param h1 fun C hC => ?_
    have hCi := gm_take_scoped hΓsc0 hC
    rw [gm_srt_subst_ids C hCi, gm_srt_subst_ids C (Srt.scoped_mono (Nat.le_of_lt hil) C hCi)]
  have := gm_subst_derivable hP (J := .sort (Γ.take i) A) trivial hA0 hargs
  simp only [gmJSub] at this
  rwa [gm_srt_subst_ids A hAi] at this

/-- **Inversion** for typed variables and operations, in a well-formed
presentation. -/
theorem gq_inv {P : Pres} (hP : P.WF) {J : Judgement} (h : Derivable P J) : gqInvM P J := by
  have hsc := Pres.scoped_of_WF hP
  induction h with
  | @var Γ i A hc hi _ =>
    simp only [gqInvM]
    exact ⟨A, hi, .sortRefl (gqCtx_sort hsc hc hi)⟩
  | @op Γ f Δ B σ hf hσ _ =>
    simp only [gqInvM]
    have hB : Derivable P (.sort Δ B) := gm_derivable_take f (hP f _ hf).2
    have hs : Derivable P (.sort Γ (B.subst σ)) :=
      gm_subst_derivable hsc (J := .sort Δ B) trivial hB hσ
    exact ⟨Δ, B, hf, hσ, .sortRefl hs⟩
  | @conv Γ t A B _ hAB ih _ =>
    cases t with
    | var i =>
      simp only [gqInvM] at ih ⊢
      obtain ⟨A0, h1, h2⟩ := ih
      exact ⟨A0, h1, .sortTrans h2 hAB⟩
    | op f σ =>
      simp only [gqInvM] at ih ⊢
      obtain ⟨Δ, B0, h1, h2, h3⟩ := ih
      exact ⟨Δ, B0, h1, h2, .sortTrans h3 hAB⟩
  | teleNil => trivial
  | teleCons => trivial
  | sortSym => trivial
  | refl => trivial
  | symm => trivial
  | trans => trivial
  | convEq => trivial
  | opCong => trivial
  | ax => trivial
  | sortRefl => trivial
  | sortSymm => trivial
  | sortTrans => trivial
  | sortCong => trivial
  | sortAx => trivial
  | argsNil => trivial
  | argsCons => trivial
  | argsEqNil => trivial
  | argsEqCons => trivial

/-- **Uniqueness of sorts**: two sorts of the same term are derivably equal,
in a well-formed presentation. -/
theorem gq_sort_unique {P : Pres} (hP : P.WF) {Γ : Ctx} {t : Tm} {A B : Srt}
    (hA : Derivable P (.tm Γ t A)) (hB : Derivable P (.tm Γ t B)) :
    Derivable P (.sortEq Γ A B) := by
  have iA := gq_inv hP hA
  have iB := gq_inv hP hB
  cases t with
  | var i =>
    simp only [gqInvM] at iA iB
    obtain ⟨A0, e0, h0⟩ := iA
    obtain ⟨B0, e1, h1⟩ := iB
    rw [e0] at e1
    cases e1
    exact .sortTrans (.sortSymm h0) h1
  | op f σ =>
    simp only [gqInvM] at iA iB
    obtain ⟨Δ, B0, e0, _, h0⟩ := iA
    obtain ⟨Δ', B1, e1, _, h1⟩ := iB
    rw [e0] at e1
    cases e1
    exact .sortTrans (.sortSymm h0) h1

section
variable {P : Pres} {Γ : Ctx}

/-- **Completeness for sort equations at an inhabited sort**: if some
`Γ ⊢ t : A` is derivable and `Γ ⊢ A = B` (scoped) holds in the term model,
it is derivable. -/
theorem gq_complete_sortEq (hP : P.WF) {A B : Srt} (hA : A.scoped Γ.length = true)
    (hB : B.scoped Γ.length = true) {t : Tm} (ht : Derivable P (.tm Γ t A))
    (H : (gqModel P Γ).Holds (.sortEq Γ A B)) : Derivable P (.sortEq Γ A B) := by
  have hΓ : Derivable P (.ctx Γ) := ggCtxOf ht
  have h := H (gmIds Γ.length) (gqGen_env hP hΓ) t t
  rw [gqModel_dom hP hA t, gqModel_dom hP hB t] at h
  exact gq_sort_unique hP ht (h.1 ht)

/-- **Completeness and soundness for sort equations at an inhabited sort.** -/
theorem gq_sortEq_iff (hP : P.WF) {A B : Srt} {t : Tm} (ht : Derivable P (.tm Γ t A)) :
    Derivable P (.sortEq Γ A B) ↔
      (Judgement.sortEq Γ A B).scoped ∧ gqValid P (.sortEq Γ A B) := by
  constructor
  · intro h
    refine ⟨Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.sound_of_WF hP hM h
  · rintro ⟨hsc, H⟩
    exact gq_complete_sortEq hP hsc.1 hsc.2 ht
      (H Tm (gqModel P Γ) (gqModel_isModel hP (ggCtxOf ht)))

end

/-! ## Sort judgements are not complete -/

/-- A sort `O` and a sort family `F (x : O)`. -/
def gqFamPres : Pres := [.sort [], .sort [⟨0, []⟩]]

theorem gqFamPres_wf : gqFamPres.WF := checkPres_sound (dss := autoPres gqFamPres) (by decide +kernel)

/-- **Sort judgements are not complete** for `Holds`: `⊢ F(c)`, with `c` an
undeclared constant (position 5), holds in every model, of any presentation,
and is not derivable from the well-formed `gqFamPres`. -/
theorem gq_sort_incomplete :
    (∀ (V : Type) [Inhabited V] (M : Model V), M.Holds (.sort [] ⟨1, [.op 5 []]⟩)) ∧
      ¬ Derivable gqFamPres (.sort [] ⟨1, [.op 5 []]⟩) := by
  refine ⟨?_, ?_⟩
  · intro V _ M ρ ρ' h x y
    cases ρ with
    | nil =>
      cases ρ' with
      | nil => exact Iff.rfl
      | cons _ _ => simp [Model.envRel, Model.argsRel] at h
    | cons _ _ => cases ρ' <;> simp [Model.envRel, Model.argsRel] at h
  · intro h
    cases h with
    | sortSym hS hσ =>
      simp [gqFamPres] at hS
      subst hS
      cases hσ with
      | argsCons h1 _ =>
        have hi := gq_inv gqFamPres_wf h1
        simp [gqInvM, gqFamPres] at hi

end Gat
end TreeCalculus
