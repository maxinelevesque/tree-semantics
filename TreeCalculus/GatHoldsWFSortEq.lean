/-
# Generalized algebraic theories: sort equations in models, settled

`GatTermModel` proves completeness for sort equations `Γ ⊢ A = B` only when
`A` has a term, and leaves the general case open. This module settles it for
the reading with presuppositions (`Model.HoldsWF`, `GatHoldsWF`), and the
answer is negative: **completeness fails for sort equations between sorts
with no terms**, and validity is characterized exactly.

**Characterization** (`gw_sortEq_valid_iff`). In a well-formed presentation,
for derivable sorts `Γ ⊢ A` and `Γ ⊢ B`,
`Γ ⊢ A = B` is valid (holds with its presuppositions in every model) iff
`Γ, x : A ⊢ A = B` and `Γ, y : B ⊢ A = B` are both derivable.
(With de Bruijn levels `A` and `B` are unchanged in the extended contexts.)
* From validity: in the term model over `Γ, x : A`, the environment
  `var 0, …, var (n-1)` is an environment of `Γ`, and the new variable `var n`
  is in `A` there; so it is in `B`, which says `Γ, x : A ⊢ var n : B`, and
  uniqueness of sorts (`gq_sort_unique`) gives `Γ, x : A ⊢ A = B`. The same
  over `Γ, y : B`.
* Conversely, at an environment `ρ` of `Γ` in a model: if `A` has an element
  `a` at `ρ`, then `ρ, a` is an environment of `Γ, x : A` and soundness there
  equates the relations of `A` and `B` (they do not mention `x`); likewise if
  `B` has an element; and if neither has one, both relations are empty, since
  a partial equivalence relation relating `x` to `y` relates `x` to itself.
  Models compare sorts by their relations, so two empty sorts are equal.

**Counterexample** (`gw_sortEq_incomplete`). Two sorts `A`, `B` with the sort
axioms `x : A ⊢ A = B` and `y : B ⊢ A = B` form a well-formed presentation
(`gwEmptyEqPres`). By the characterization `⊢ A = B` is valid, but it is not
derivable: the empty context has no terms at all (there are no operation
symbols), so no axiom instance applies, and the only derivable sort equations
in it are reflexivities (`gwEmptyEq_inv`). So the gap between derivability of
`Γ ⊢ A = B` and of `Γ, x : A ⊢ A = B` (strengthening, which fails for possibly
empty sorts) is exactly what models cannot see. The same judgement is valid for
`Holds` too (`gwValid_gq`), so this is also a counterexample to completeness of
sort equations for `GatModel`'s reading.

* `Model.gw_ev_append`, `Model.gw_srel_append`, `Model.gw_argsRel_append`,
  `Model.gw_argsRel_snoc`, `Model.gw_envRel_snoc`   environments of `Γ, x : A`
* `gw_ids_env_snoc`              the first `n` variables form an environment of `Γ` in the term
                                  model over `Γ, x : A`
* `gw_sortEq_ext_of_valid`        validity gives `Γ, x : A ⊢ A = B`
* **`gw_sortEq_valid_iff`**       **`gwValid P (Γ ⊢ A = B) ↔ Γ, x : A ⊢ A = B ∧ Γ, y : B ⊢ A = B`**
* `gwEmptyEqPres`, `gwEmptyEqPres_wf`, `gwEmptyEq_inv`
* **`gw_sortEq_incomplete`**      **a well-formed presentation and derivable sorts `⊢ A`, `⊢ B`
                                  with `⊢ A = B` valid and not derivable**

Not proved here. A semantics for which sort equations are complete would
have to tell empty sorts apart, interpreting sorts intensionally (as objects
of a contextual category or a category with families, where the classifying
model is complete), not by their relations; it is not given here (`GatInt*`
later gives one, sound and complete for every judgement form). The
characterization assumes `P.WF` and derivable sorts `Γ ⊢ A`, `Γ ⊢ B`;
validity quantifies over universes in `Type`, as `gwValid` does.
-/
import TreeCalculus.GatHoldsWF

namespace TreeCalculus
namespace Gat

universe u

/-! ## Environments of an extended context -/

namespace Model

variable {V : Type u} [Inhabited V] (M : Model V)

mutual
/-- Appending to an environment does not change the value of a term in scope. -/
theorem gw_ev_append (ρ xs : List V) : ∀ t : Tm, t.scoped ρ.length = true →
    M.ev (ρ ++ xs) t = M.ev ρ t
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [ev_var, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [ev_op]
    rw [gw_evL_append ρ xs ts h]
/-- `gw_ev_append` on lists. -/
theorem gw_evL_append (ρ xs : List V) : ∀ ts : List Tm, Tm.scopedL ρ.length ts = true →
    M.evL (ρ ++ xs) ts = M.evL ρ ts
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [evL_cons]
    rw [gw_ev_append ρ xs t h.1, gw_evL_append ρ xs ts h.2]
end

theorem gw_srel_append (ρ xs : List V) (A : Srt) (h : A.scoped ρ.length = true) :
    M.srel A (ρ ++ xs) = M.srel A ρ := by
  unfold srel
  rw [M.gw_evL_append ρ xs A.args h]

theorem gw_argsRel_append (ρ xs : List V) : ∀ (Δ : Ctx) (us vs : List V),
    Ctx.scoped ρ.length Δ = true → (M.argsRel Δ (ρ ++ xs) us vs ↔ M.argsRel Δ ρ us vs)
  | [], us, vs, _ => by cases us <;> cases vs <;> simp [argsRel]
  | A :: Δ, us, vs, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    cases us with
    | nil => cases vs <;> simp [argsRel]
    | cons x us =>
      cases vs with
      | nil => simp [argsRel]
      | cons y vs =>
        rw [argsRel_cons_cons, argsRel_cons_cons, M.gw_srel_append ρ xs A h.1,
          gw_argsRel_append ρ xs Δ us vs h.2]

theorem gw_argsRel_snoc (η : List V) (A : Srt) (x y : V) : ∀ (Δ : Ctx) (xs ys : List V),
    M.argsRel Δ η xs ys → M.srel A η x y → M.argsRel (Δ ++ [A]) η (xs ++ [x]) (ys ++ [y])
  | [], [], [], _, h => by
    simp only [List.nil_append, argsRel_cons_cons, argsRel_nil_nil, and_true]
    exact h
  | [], [], _ :: _, h0, _ => by simp [argsRel] at h0
  | [], _ :: _, [], h0, _ => by simp [argsRel] at h0
  | [], _ :: _, _ :: _, h0, _ => by simp [argsRel] at h0
  | _ :: _, [], [], h0, _ => by simp [argsRel] at h0
  | _ :: _, [], _ :: _, h0, _ => by simp [argsRel] at h0
  | _ :: _, _ :: _, [], h0, _ => by simp [argsRel] at h0
  | B :: Δ, x0 :: xs, y0 :: ys, h0, h => by
    rw [argsRel_cons_cons] at h0
    show M.argsRel (B :: (Δ ++ [A])) η (x0 :: (xs ++ [x])) (y0 :: (ys ++ [y]))
    rw [argsRel_cons_cons]
    exact ⟨h0.1, gw_argsRel_snoc η A x y Δ xs ys h0.2 h⟩

/-- An environment of a scoped `Γ` and an element of a sort `A` in scope give
an environment of `Γ, x : A`. -/
theorem gw_envRel_snoc {Γ : Ctx} (hΓ : Ctx.scoped Γ.length Γ = true) {A : Srt}
    (hA : A.scoped Γ.length = true) {ρ : List V} {a : V} (hρ : M.envRel Γ ρ ρ)
    (ha : M.srel A ρ a a) : M.envRel (Γ ++ [A]) (ρ ++ [a]) (ρ ++ [a]) := by
  have hl : ρ.length = Γ.length := (M.argsRel_length hρ).1
  have h1 : M.argsRel Γ (ρ ++ [a]) ρ ρ :=
    (M.gw_argsRel_append ρ [a] Γ ρ ρ (by rw [hl]; exact hΓ)).2 hρ
  have h2 : M.srel A (ρ ++ [a]) a a := by
    rw [M.gw_srel_append ρ [a] A (by rw [hl]; exact hA)]
    exact ha
  exact M.gw_argsRel_snoc (ρ ++ [a]) A a a Γ ρ ρ h1 h2

end Model

/-! ## Validity of sort equations -/

section
variable {P : Pres}

/-- The first `n = |Γ|` variables form an environment of `Γ` in the term model
over `Γ, x : A`. -/
theorem gw_ids_env_snoc (hP : P.WF) {Γ : Ctx} {A : Srt} (hΓA : Derivable P (.ctx (Γ ++ [A])))
    (hΓsc : Ctx.scoped Γ.length Γ = true) :
    (gqModel P (Γ ++ [A])).envRel Γ (gmIds Γ.length) (gmIds Γ.length) := by
  have hsc := Pres.scoped_of_WF hP
  have hargs : Derivable P (.args (Γ ++ [A]) (gmIds Γ.length) (gmIds Γ.length) Γ) := by
    have h1 := gm_args_take Γ.length (gm_ids_args hsc hΓA)
    have e1 : (gmIds (Γ ++ [A]).length).take Γ.length = gmIds Γ.length := by
      apply List.ext_getElem
      · simp only [gmIds, List.length_take, List.length_map, List.length_range,
          List.length_append, List.length_singleton]
        omega
      · intro j _ _
        simp [gmIds]
    have e2 : (Γ ++ [A]).take Γ.length = Γ := List.take_left
    rw [e1, e2] at h1
    refine gm_args_param h1 fun C hC => ?_
    have hCsc : C.scoped Γ.length = true := List.all_eq_true.1 hΓsc C hC
    rw [gm_srt_subst_ids C (Srt.scoped_mono (m := (Γ ++ [A]).length) (by simp) C hCsc),
      gm_srt_subst_ids C hCsc]
  exact (gqEnvRel_iff hsc hΓA hΓsc _ _).2 (gqArgsEq_refl hargs)

/-- **Validity gives the equation in the extended context**: if `Γ ⊢ A = B`
holds (in the sense of `Holds`) in every model, then `Γ, x : A ⊢ A = B` is
derivable. -/
theorem gw_sortEq_ext_of_valid (hP : P.WF) {Γ : Ctx} {A B : Srt}
    (hA : Derivable P (.sort Γ A)) (hB : B.scoped Γ.length = true)
    (H : ∀ (V : Type) [Inhabited V] (M : Model V), M.IsModel P → M.Holds (.sortEq Γ A B)) :
    Derivable P (.sortEq (Γ ++ [A]) A B) := by
  have hsc := Pres.scoped_of_WF hP
  have hΓ : Derivable P (.ctx Γ) := ggCtxOf hA
  have hΓA : Derivable P (.ctx (Γ ++ [A])) := gw_tele_snoc hΓ (by simpa using hA)
  have hAsc : A.scoped Γ.length = true := Derivable.scoped hsc hA
  have hΓsc : Ctx.scoped Γ.length Γ = true := teleScoped_ctx (Derivable.scoped hsc hΓ)
  have henv := gw_ids_env_snoc hP hΓA hΓsc
  have h := H Tm (gqModel P (Γ ++ [A])) (gqModel_isModel hP hΓA) (gmIds Γ.length) henv
    (.var Γ.length) (.var Γ.length)
  rw [gqSrel (gmIds Γ.length) A (by rw [gm_ids_length]; exact hAsc),
    gqSrel (gmIds Γ.length) B (by rw [gm_ids_length]; exact hB),
    gm_srt_subst_ids A hAsc, gm_srt_subst_ids B hB] at h
  have hvar : Derivable P (.tm (Γ ++ [A]) (.var Γ.length) A) := .var hΓA List.getElem?_concat_length
  have hvB := gm_presup hP (h.1 (.refl hvar))
  simp only [gmPreM] at hvB
  exact gq_sort_unique hP hvar hvB.1

/-- **Validity of a sort equation, characterized.** In a well-formed
presentation, for derivable sorts `Γ ⊢ A` and `Γ ⊢ B`, the sort equation
`Γ ⊢ A = B` holds with its presuppositions in every model iff
`Γ, x : A ⊢ A = B` and `Γ, y : B ⊢ A = B` are derivable. -/
theorem gw_sortEq_valid_iff (hP : P.WF) {Γ : Ctx} {A B : Srt}
    (hA : Derivable P (.sort Γ A)) (hB : Derivable P (.sort Γ B)) :
    gwValid P (.sortEq Γ A B) ↔
      Derivable P (.sortEq (Γ ++ [A]) A B) ∧ Derivable P (.sortEq (Γ ++ [B]) A B) := by
  have hsc := Pres.scoped_of_WF hP
  have hAsc : A.scoped Γ.length = true := Derivable.scoped hsc hA
  have hBsc : B.scoped Γ.length = true := Derivable.scoped hsc hB
  have hΓ : Derivable P (.ctx Γ) := ggCtxOf hA
  have hΓsc : Ctx.scoped Γ.length Γ = true := teleScoped_ctx (Derivable.scoped hsc hΓ)
  constructor
  · intro H
    refine ⟨gw_sortEq_ext_of_valid hP hA hBsc ?_, ?_⟩
    · intro V _ M hM
      exact (H V M hM).2.2
    · have h := gw_sortEq_ext_of_valid hP hB hAsc (A := B) (B := A) (by
        intro V _ M hM ρ hρ x y
        exact ((H V M hM).2.2 ρ hρ x y).symm)
      exact .sortSymm h
  · rintro ⟨D1, D2⟩ V _ M hM
    show M.gwSortWF P Γ A ∧ M.gwSortWF P Γ B ∧ M.Holds (.sortEq Γ A B)
    refine ⟨Model.gw_sortWF_sound hP hM hA, Model.gw_sortWF_sound hP hM hB, ?_⟩
    intro ρ hρ x y
    have hl : ρ.length = Γ.length := (M.argsRel_length hρ).1
    have hAρ : A.scoped ρ.length = true := by rw [hl]; exact hAsc
    have hBρ : B.scoped ρ.length = true := by rw [hl]; exact hBsc
    rcases Classical.em (∃ a, M.srel A ρ a a) with ⟨a, ha⟩ | ha
    · have he := M.gw_envRel_snoc hΓsc hAsc hρ ha
      have h1 := Model.sound_of_WF hP hM D1 (ρ ++ [a]) he x y
      rwa [M.gw_srel_append ρ [a] A hAρ, M.gw_srel_append ρ [a] B hBρ] at h1
    · rcases Classical.em (∃ b, M.srel B ρ b b) with ⟨b, hb⟩ | hb
      · have he := M.gw_envRel_snoc hΓsc hBsc hρ hb
        have h1 := Model.sound_of_WF hP hM D2 (ρ ++ [b]) he x y
        rwa [M.gw_srel_append ρ [b] A hAρ, M.gw_srel_append ρ [b] B hBρ] at h1
      · constructor
        · intro hxy
          exact absurd ⟨x, hM.trans _ _ _ _ _ hxy (hM.symm _ _ _ _ hxy)⟩ ha
        · intro hxy
          exact absurd ⟨x, hM.trans _ _ _ _ _ hxy (hM.symm _ _ _ _ hxy)⟩ hb

end

/-! ## A valid sort equation that is not derivable -/

/-- The sort `A`. -/
def gwEA : Srt := ⟨0, []⟩
/-- The sort `B`. -/
def gwEB : Srt := ⟨1, []⟩

/-- **Two sorts equal as soon as either is inhabited**: `A`, `B`,
`x : A ⊢ A = B`, `y : B ⊢ A = B`. -/
def gwEmptyEqPres : Pres :=
  [.sort [], .sort [], .sortAx [gwEA] gwEA gwEB, .sortAx [gwEB] gwEA gwEB]

theorem gwEmptyEqPres_wf : gwEmptyEqPres.WF :=
  checkPres_sound (dss := autoPres gwEmptyEqPres) (by decide +kernel)

theorem gwEmptyEq_get {k : Nat} {D : Decl} (h : gwEmptyEqPres[k]? = some D) :
    D = .sort [] ∨ D = .sortAx [gwEA] gwEA gwEB ∨ D = .sortAx [gwEB] gwEA gwEB := by
  rcases k with _ | _ | _ | _ | k <;> simp [gwEmptyEqPres] at h <;> subst h <;> simp

/-- What derivability says in the empty context of `gwEmptyEqPres`: there are
no terms, no term equations, and only reflexive sort equations. -/
def gwEmptyEqM : Judgement → Prop
  | .tm Γ _ _ => Γ = [] → False
  | .tmEq Γ _ _ _ => Γ = [] → False
  | .sortEq Γ A B => Γ = [] → A = B
  | .args Γ _ ts Δ => Γ = [] → ts = [] ∧ Δ = []
  | .argsEq Γ _ ss ts Δ => Γ = [] → ss = [] ∧ ts = [] ∧ Δ = []
  | _ => True

theorem gwEmptyEq_inv {J : Judgement} (h : Derivable gwEmptyEqPres J) : gwEmptyEqM J := by
  induction h with
  | teleNil => trivial
  | teleCons => trivial
  | sortSym => trivial
  | var _ hi _ =>
    intro hΓ
    subst hΓ
    simp at hi
  | op hf _ _ =>
    intro _
    rcases gwEmptyEq_get hf with h | h | h <;> cases h
  | conv _ _ ih _ => exact ih
  | refl _ ih => exact ih
  | symm _ ih => exact ih
  | trans _ _ ih _ => exact ih
  | convEq _ _ ih _ => exact ih
  | opCong hf _ _ =>
    intro _
    rcases gwEmptyEq_get hf with h | h | h <;> cases h
  | ax hk _ _ =>
    intro _
    rcases gwEmptyEq_get hk with h | h | h <;> cases h
  | sortRefl _ _ => intro _; rfl
  | sortSymm _ ih => intro hΓ; exact (ih hΓ).symm
  | sortTrans _ _ ih1 ih2 => intro hΓ; exact (ih1 hΓ).trans (ih2 hΓ)
  | sortCong _ _ ih =>
    intro hΓ
    obtain ⟨h1, h2, _⟩ := ih hΓ
    subst h1
    subst h2
    rfl
  | sortAx hk _ ih =>
    intro hΓ
    have hΔ := (ih hΓ).2
    rcases gwEmptyEq_get hk with h | h | h <;> cases h <;> simp at hΔ
  | argsNil _ _ => intro _; exact ⟨rfl, rfl⟩
  | argsCons _ _ ih _ => intro hΓ; exact (ih hΓ).elim
  | argsEqNil _ _ => intro _; exact ⟨rfl, rfl, rfl⟩
  | argsEqCons _ _ ih _ => intro hΓ; exact (ih hΓ).elim

/-- **Completeness fails for sort equations between sorts with no terms.**
`gwEmptyEqPres` is well formed, `⊢ A` and `⊢ B` are derivable, `⊢ A = B` holds
with its presuppositions in every model, and it is not derivable. -/
theorem gw_sortEq_incomplete :
    gwEmptyEqPres.WF ∧ Derivable gwEmptyEqPres (.sort [] gwEA) ∧
      Derivable gwEmptyEqPres (.sort [] gwEB) ∧ gwValid gwEmptyEqPres (.sortEq [] gwEA gwEB) ∧
      ¬ Derivable gwEmptyEqPres (.sortEq [] gwEA gwEB) := by
  have hA : Derivable gwEmptyEqPres (.sort [] gwEA) :=
    check_sound _ (show check gwEmptyEqPres (.sort [] gwEA) (sortD gwEmptyEqPres [] gwEA) = true by
      decide +kernel)
  have hB : Derivable gwEmptyEqPres (.sort [] gwEB) :=
    check_sound _ (show check gwEmptyEqPres (.sort [] gwEB) (sortD gwEmptyEqPres [] gwEB) = true by
      decide +kernel)
  have D1 : Derivable gwEmptyEqPres (.sortEq [gwEA] gwEA gwEB) :=
    check_sound _ (show check gwEmptyEqPres (.sortEq [gwEA] gwEA gwEB)
      (axD gwEmptyEqPres [gwEA] 2 [.var 0]) = true by decide +kernel)
  have D2 : Derivable gwEmptyEqPres (.sortEq [gwEB] gwEA gwEB) :=
    check_sound _ (show check gwEmptyEqPres (.sortEq [gwEB] gwEA gwEB)
      (axD gwEmptyEqPres [gwEB] 3 [.var 0]) = true by decide +kernel)
  refine ⟨gwEmptyEqPres_wf, hA, hB, (gw_sortEq_valid_iff gwEmptyEqPres_wf hA hB).2 ⟨D1, D2⟩, ?_⟩
  intro h
  have := gwEmptyEq_inv h
  exact absurd (this rfl) (by decide)

end Gat
end TreeCalculus
