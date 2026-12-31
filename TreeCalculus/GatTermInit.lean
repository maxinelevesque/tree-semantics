/-
# Generalized algebraic theories: the term model is free, and initial

The term model `gqModel P Γ` of `GatTermModel` is free on the context `Γ`,
for a well-formed presentation `P` and the homomorphisms of `GatMigHom`
(`ggIsHom`, single functions on the universe that preserve the sort relations
and commute with the operations up to the equality of the target), in the
following sense: homomorphisms out of it correspond to environments of `Γ`,
with uniqueness only on typed terms and only up to the equality of the
target. For `Γ` empty it is initial in the same sense. Literal initiality, as
uniqueness of the underlying function, is false (with no declarations every
function on terms is a homomorphism).

**Existence** (`gq_ev_isHom`). For a model `N` of `P` and an environment `η`
of `Γ` in `N`, evaluation at `η`, `t ↦ ⟦t⟧η`, is a homomorphism from the term
model over `Γ` to `N`, and it sends the generic environment
`var 0, …, var (n-1)` to `η` (`gq_ids_map_ev`). Preservation of the sort
relations is soundness at `η` (a related pair of the term model is a derivable
equation); commuting with an operation `f` at an environment `ρ` of its
context is soundness of the typing `Γ ⊢ f(ρ) : B[ρ]`, which holds because
`ρ`, an equal pair `Γ ⊢ ρ = ρ`, is a substitution by presupposition.

**Uniqueness** (`gq_hom_unique`). Every homomorphism `h` from the term model
over `Γ` to `N` agrees, on every term `t` with a derivation of `Γ ⊢ t : A`,
with evaluation at the image of the generic environment:
`h t = ⟦t⟧(h var 0, …, h var (n-1))` in `⟦A⟧` of `N`, that is up to the equality
of `N`. This is the fundamental lemma `ggHom_tm` at the generic environment.
So homomorphisms out of the term model over `Γ` correspond to environments of
`Γ` (`gq_free`): each environment gives one, and each homomorphism is, on the
typed terms, evaluation at its values on the variables, which form an
environment of `Γ` (`ggHom_ctx`).

**Initiality** (`gq_initial`). For `Γ = []`: evaluation in the empty
environment is a homomorphism from the closed term model to every model of
`P`, and every homomorphism agrees with it on the closed typed terms, up to
the equality of the target; any two homomorphisms therefore agree there
(`gq_initial_unique`). For models in sets, whose equality is equality, the
agreement is on the nose (`gq_initial_set`).

* **`gq_ev_isHom`**              **`N.envRel Γ η η → ggIsHom P (gqModel P Γ) N (N.ev η)`**
* `gq_ids_map_ev`                evaluation at `η` sends the generic environment to `η`
* **`gq_hom_unique`**            **a homomorphism agrees with evaluation at its generators on every
                                 typed term, up to the equality of the target**
* **`gq_free`**                  homomorphisms out of the term model over `Γ` ↔ environments of `Γ`
* **`gq_initial`**, `gq_initial_unique`, **`gq_initial_set`**
                                 the closed term model is initial

Not proved here. Uniqueness is on the typed terms and up to the equality of
the target, which is the most a single function can give: a homomorphism is a
function on all of `Tm`, and its values on untyped terms (or on terms of the
term model outside every sort) are unconstrained, so two homomorphisms that
agree on every sort are still different functions. The correspondence
`gq_free` is stated as two maps with their properties, not packaged as a
bijection of quotients. The category of models is not built as a category
(see `GatMigHom`), so "initial object" and "free functor" are not stated as
such. Σ_F for general extensions (the free model of `P ++ E` over a model of
`P`) is not constructed here; `GatMigSigma` has it for equational extensions
of simple presentations.
-/
import TreeCalculus.GatTermModel

namespace TreeCalculus
namespace Gat

universe u

section
variable {V : Type u} [Inhabited V] {P : Pres} {Γ : Ctx}

/-- **Evaluation at an environment is a homomorphism out of the term
model.** -/
theorem gq_ev_isHom (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {N : Model V} (hN : N.IsModel P)
    {η : List V} (hη : N.envRel Γ η η) : ggIsHom P (gqModel P Γ) N (N.ev η) where
  sort := by
    intro S Δ _ ρ _ x y hxy
    have H := Model.sound_of_WF hP hN (show Derivable P (.tmEq Γ x y ⟨S, ρ⟩) from hxy) η hη
    simp only [Model.srel] at H
    rw [N.evL_eq_map η ρ] at H
    exact H
  op := by
    intro f Δ B hf ρ hρ
    have hsc := Pres.scoped_of_WF hP
    have hD := Pres.scoped_get hsc hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have he := (gqEnvRel_iff hsc hΓ hD.1 ρ ρ).1 hρ
    have hl : ρ.length = Δ.length := (Derivable.scoped hsc he).1
    have hp := gm_presup hP he
    simp only [gmPreM] at hp
    have htm : Derivable P (.tm Γ (.op f ρ) (B.subst ρ)) := Derivable.op hf hp.1
    have H := Model.sound_of_WF hP hN htm η η hη
    rw [N.srel_subst η ρ B (by rw [hl]; exact hD.2), Model.ev_op, N.evL_eq_map η ρ] at H
    show N.srel B (ρ.map (N.ev η)) (N.ev η (Tm.op f ρ)) (N.op f (ρ.map (N.ev η)))
    rw [Model.ev_op, N.evL_eq_map η ρ]
    exact H

/-- Evaluation at `η` sends the generic environment to `η`. -/
theorem gq_ids_map_ev (N : Model V) (η : List V) : (gmIds η.length).map (N.ev η) = η := by
  apply List.ext_getElem
  · simp [gmIds]
  · intro i _ h2
    simp [gmIds, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **Uniqueness**: a homomorphism out of the term model over `Γ` agrees, on
every typed term, with evaluation at its values on the variables, up to the
equality of the target. -/
theorem gq_hom_unique (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {N : Model V} (hN : N.IsModel P)
    {h : Tm → V} (hh : ggIsHom P (gqModel P Γ) N h) {t : Tm} {A : Srt}
    (ht : Derivable P (.tm Γ t A)) :
    N.srel A ((gmIds Γ.length).map h) (h t) (N.ev ((gmIds Γ.length).map h) t) := by
  have hsc := Pres.scoped_of_WF hP
  have H := ggHom_tm hP (gqModel_isModel hP hΓ) hN hh ht (gmIds Γ.length) (gqGen_env hP hΓ)
  have htsc : t.scoped Γ.length = true := (Derivable.scoped hsc ht).1
  rw [gqEv (gmIds Γ.length) t (by rw [gm_ids_length]; exact htsc), gm_subst_ids t htsc] at H
  exact H

/-- **The term model over `Γ` is free on `Γ`**, up to the target's equality
on typed terms (two maps with inverse properties, not a bijection of
functions): every environment `η` of `Γ`
in a model `N` gives a homomorphism (evaluation at `η`) whose values on the
variables are `η`; every homomorphism has values on the variables that form an
environment of `Γ`, and is evaluation there on every typed term, up to the
equality of `N`. -/
theorem gq_free (hP : P.WF) (hΓ : Derivable P (.ctx Γ)) {N : Model V} (hN : N.IsModel P) :
    (∀ η, N.envRel Γ η η →
      ggIsHom P (gqModel P Γ) N (N.ev η) ∧ (gmIds Γ.length).map (N.ev η) = η) ∧
    (∀ h : Tm → V, ggIsHom P (gqModel P Γ) N h →
      N.envRel Γ ((gmIds Γ.length).map h) ((gmIds Γ.length).map h) ∧
      ∀ t A, Derivable P (.tm Γ t A) →
        N.srel A ((gmIds Γ.length).map h) (h t) (N.ev ((gmIds Γ.length).map h) t)) := by
  refine ⟨fun η hη => ⟨gq_ev_isHom hP hΓ hN hη, ?_⟩, fun h hh => ⟨?_, ?_⟩⟩
  · have hl := (N.argsRel_length hη).1
    have := gq_ids_map_ev N η
    rwa [hl] at this
  · exact ggHom_ctx hP (gqModel_isModel hP hΓ) hN hh hΓ (gmIds Γ.length) (gqGen_env hP hΓ)
  · intro t A ht
    exact gq_hom_unique hP hΓ hN hh ht

/-- **The closed term model is initial**: evaluation is a homomorphism from it
to every model of `P`, and every homomorphism agrees with evaluation on the
closed typed terms, up to the equality of the target. -/
theorem gq_initial (hP : P.WF) {N : Model V} (hN : N.IsModel P) :
    ggIsHom P (gqModel P []) N (N.ev []) ∧
      ∀ h : Tm → V, ggIsHom P (gqModel P []) N h →
        ∀ t A, Derivable P (.tm [] t A) → N.srel A [] (h t) (N.ev [] t) := by
  refine ⟨gq_ev_isHom hP .teleNil hN (by simp [Model.envRel]), ?_⟩
  intro h hh t A ht
  have := gq_hom_unique hP .teleNil hN hh ht
  simpa [gmIds] using this

/-- Any two homomorphisms out of the closed term model agree on the closed
typed terms, up to the equality of the target. -/
theorem gq_initial_unique (hP : P.WF) {N : Model V} (hN : N.IsModel P) {h h' : Tm → V}
    (hh : ggIsHom P (gqModel P []) N h) (hh' : ggIsHom P (gqModel P []) N h') {t : Tm} {A : Srt}
    (ht : Derivable P (.tm [] t A)) : N.srel A [] (h t) (h' t) := by
  have e1 := (gq_initial hP hN).2 h hh t A ht
  have e2 := (gq_initial hP hN).2 h' hh' t A ht
  exact hN.trans _ _ _ _ _ e1 (hN.symm _ _ _ _ e2)

/-- **Initiality in sets**: into a model in sets, every homomorphism out of
the closed term model is evaluation, on the nose, on the closed typed terms. -/
theorem gq_initial_set (hP : P.WF) {N : SetModel V} (hN : N.IsModel P) {h : Tm → V}
    (hh : ggIsHom P (gqModel P []) N.toModel h) {t : Tm} {A : Srt}
    (ht : Derivable P (.tm [] t A)) : h t = N.ev [] t :=
  ((gq_initial hP (SetModel.toModel_isModel hN)).2 h hh t A ht).1

end

end Gat
end TreeCalculus
