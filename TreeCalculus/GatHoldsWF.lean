/-
# Generalized algebraic theories: judgements with their presuppositions (`HoldsWF`)

`Model.Holds` (in `GatModel`) reads a judgement in a model by its content
alone: a sort judgement `Γ ⊢ A` only asks that the relation of `A` be the same
at related environments, a telescope asks nothing, and a sort equation only
compares two relations. So `⊢ F(c)` with `c` undeclared holds in every model
(`gq_sort_incomplete`), `⊢ Γ` holds for every `Γ`, and the completeness
theorems of `GatTermModel` need the side condition `⊢ Γ`. This module adds the
standard reading beside it (Cartmell's: a judgement holds when its
presuppositions hold and its content holds), and proves soundness and
completeness for it.

**The reading** (`Model.HoldsWF P M`). It needs the presentation, to look up
the argument context of a sort symbol.
* A sort expression `S(as)` is *well formed in `Γ`* (`gwArgsOK`) when `P[S]` is
  a sort declaration with argument context `Δ` and the argument terms map
  related environments of `Γ` to related environments of `Δ`: for
  `ρ ~ ρ'` in `Γ`, `⟦as⟧ρ ~ ⟦as⟧ρ'` in `Δ` (`envRel Δ`). In particular at
  every `ρ` in the domain of `Γ`, `⟦as⟧ρ` is in the domain of `Δ`. Together
  with the stability `Holds` already asks for, this is `gwSortCore`; in a model
  the stability follows (`gw_holds_sort_of_argsOK`).
* A context is well formed (`gwCtx`) when each entry is well formed over the
  entries before it; a sort judgement (`gwSortWF`) asks that of its context
  too.
* A telescope `Γ ⊢ Δ` asks that each entry be a well-formed sort judgement in
  `Γ` extended by the entries before it. (`Γ ⊢ []` asks nothing, as it is
  derivable for every `Γ`.)
* A term `Γ ⊢ t : A`: `Γ ⊢ A` well formed, and `Holds`. An equation
  `Γ ⊢ t = u : A`: `Γ ⊢ A` well formed, both sides terms in the sense of
  `Holds`, and `Holds`. A sort equation: both sorts well formed, and `Holds`.
  `args`/`argsEq`: the context well formed, each instantiated entry
  `Δᵢ[σ]` a well-formed sort, and `Holds` (for `argsEq` also of both sides).

**Results.** `HoldsWF` is stronger than `Holds` for every model
(`gw_holds`); the two agree on terms, equations and sort equations whose
presuppositions are derivable (`gw_tm_agree`, `gw_tmEq_agree`,
`gw_sortEq_agree`). **Soundness** (`gw_sound`): in a well-formed presentation
every derivable judgement, of every form, holds in this sense in every model.
It rests on presupposition lemmas proved here: a derivable sort equation has
derivable sides (`gw_presup_sortEq`, the hard case being congruence, where the
right-hand arguments must be converted along the sorts of the argument
context), and a derivable term has a derivable sort (`gw_presup_tm`, from
the inversion lemma `gq_inv`). **Completeness**, with *valid* (`gwValid`)
meaning `HoldsWF` in every model over every universe in `Type`: for a
well-formed presentation,
* `⊢ Γ` is derivable iff it is scoped and valid (`gw_ctx_iff`), and the same
  for telescopes over a derivable context (`gw_tele_of_ctx`);
* `Γ ⊢ A` is derivable iff `Γ` and `A` are scoped and it is valid
  (`gw_sort_iff`): sort judgements are now complete;
* `Γ ⊢ t : A` and `Γ ⊢ t = u : A` are derivable iff they and `Γ` are scoped
  and they are valid (`gw_tm_iff`, `gw_tmEq_iff`): the side condition `⊢ Γ` of
  `gq_tm_iff`/`gq_tmEq_iff` is replaced by the syntactic condition that `Γ` be
  scoped;
* `args`/`argsEq` likewise, given in addition that the instantiated entries
  `Δᵢ[σ]` are scoped (`gw_args_iff`, `gw_argsEq_iff`);
* sort equations at an inhabited sort (`gw_sortEq_iff_of_tm`). Sort equations
  in general are settled in `GatHoldsWFSortEq`.
The proofs use the term model `gqModel P Γ`, once `⊢ Γ` has been obtained
from validity: by induction along the context, each entry is a well-formed
sort in the term model over the entries before it, at the generic
environment, which says that its arguments form a substitution.

* `Model.gwArgsOK`, `Model.gwSortCore`, `Model.gwCtx`, `Model.gwSortWF`
* **`Model.HoldsWF`**             the reading with presuppositions
* `Model.gw_holds`                **`M.HoldsWF P J → M.Holds J`**
* `Model.gw_holds_sort_of_argsOK`, `Model.gw_holdsWF_ctx`, `Model.gw_holdsWF_tele_cons`
* `gw_presup_sortEq`, `gw_presup_tm`, `gw_tele_snoc`   presupposition for sort equations and
                                  typing; telescopes grow at the end
* **`Model.gw_sound`**            **`P.WF → M.IsModel P → Derivable P J → M.HoldsWF P J`**
* `Model.gw_sort_agree`, `Model.gw_tm_agree`, `Model.gw_tmEq_agree`, `Model.gw_sortEq_agree`
* `gwValid`, `gwValid_gq`         validity; it implies `gqValid`
* `gw_sort_of_ctx`                a scoped sort well formed in the term model is derivable
* **`gw_ctx_iff`**                **`Derivable P (.ctx Γ) ↔ (.ctx Γ).scoped ∧ gwValid P (.ctx Γ)`**
* **`gw_sort_iff`**               **`Derivable P (.sort Γ A) ↔ (.ctx Γ).scoped ∧ (.sort Γ A).scoped ∧
                                  gwValid P (.sort Γ A)`**
* **`gw_tm_iff`**, **`gw_tmEq_iff`**   the same for terms and equations, with no `⊢ Γ`
* `gw_args_iff`, `gw_argsEq_iff`, `gw_sortEq_iff_of_tm`, `gw_sortEq_iff_of_tm'`

Not proved here. Here completeness keeps scoping side conditions (the
context, and for `args` the instantiated telescope, mention only variables in
scope); `GatHoldsWFScope` removes them with a term model that has a junk
default element, giving `Derivable P J ↔ gwValid P J` for every form but sort
equations (`gw_complete`). Sort equations between sorts with no terms are not
complete for this reading; `GatHoldsWFSortEq` gives a counterexample and the
exact characterization. Validity quantifies over universes in `Type` only, as
`gqValid` does. Everything needs `P.WF` (presupposition does). Completeness
for models in sets (`SetModel`) is not addressed.
-/
import TreeCalculus.GatTermModel

namespace TreeCalculus
namespace Gat

universe u

/-! ## The reading with presuppositions -/

namespace Model

variable {V : Type u} [Inhabited V]

/-- **`A` is a well-formed sort expression in `Γ`, in `M`**: its symbol is a
sort symbol of `P`, with argument context `Δ`, and its arguments map related
environments of `Γ` to related environments of `Δ`. -/
def gwArgsOK (P : Pres) (M : Model V) (Γ : Ctx) (A : Srt) : Prop :=
  ∃ Δ, P[A.sym]? = some (.sort Δ) ∧
    ∀ ρ ρ', M.envRel Γ ρ ρ' → M.envRel Δ (M.evL ρ A.args) (M.evL ρ' A.args)

/-- The content of a sort judgement: well-formed arguments (`gwArgsOK`), and
the stability `Holds` asks for (which follows in a model,
`gw_holds_sort_of_argsOK`). -/
def gwSortCore (P : Pres) (M : Model V) (Γ : Ctx) (A : Srt) : Prop :=
  M.gwArgsOK P Γ A ∧ M.Holds (.sort Γ A)

/-- **A well-formed context in `M`**: each entry is a well-formed sort over
the entries before it. -/
def gwCtx (P : Pres) (M : Model V) (Γ : Ctx) : Prop :=
  ∀ (i : Nat) (A : Srt), Γ[i]? = some A → M.gwSortCore P (Γ.take i) A

/-- A sort judgement with its presupposition: the context is well formed, and
so is the sort in it. -/
def gwSortWF (P : Pres) (M : Model V) (Γ : Ctx) (A : Srt) : Prop :=
  M.gwCtx P Γ ∧ M.gwSortCore P Γ A

/-- **What a judgement says in a model, with its presuppositions**
(Cartmell's reading).
* `Γ ⊢ Δ`: each entry of `Δ` is a well-formed sort judgement in `Γ` extended
  by the entries before it;
* `Γ ⊢ A`: `Γ` is well formed and `A` is well formed in it;
* `Γ ⊢ t : A`: `Γ ⊢ A` as above, and `Holds`;
* `Γ ⊢ t = u : A`: `Γ ⊢ A`, `Γ ⊢ t : A`, `Γ ⊢ u : A` and `Holds`;
* `Γ ⊢ A = B`: `Γ ⊢ A`, `Γ ⊢ B` and `Holds`;
* `args Γ σ ts Δ`: `Γ` well formed, each `Δᵢ[σ]` well formed in it, `Holds`;
* `argsEq Γ σ ss ts Δ`: the same, both sides as `args`, and `Holds`. -/
def HoldsWF (P : Pres) (M : Model V) : Judgement → Prop
  | .tele Γ Δ => ∀ (i : Nat) (A : Srt), Δ[i]? = some A → M.gwSortWF P (Γ ++ Δ.take i) A
  | .sort Γ A => M.gwSortWF P Γ A
  | .tm Γ t A => M.gwSortWF P Γ A ∧ M.Holds (.tm Γ t A)
  | .tmEq Γ t u A => M.gwSortWF P Γ A ∧ M.Holds (.tm Γ t A) ∧ M.Holds (.tm Γ u A) ∧
      M.Holds (.tmEq Γ t u A)
  | .sortEq Γ A B => M.gwSortWF P Γ A ∧ M.gwSortWF P Γ B ∧ M.Holds (.sortEq Γ A B)
  | .args Γ σ ts Δ => M.gwCtx P Γ ∧ (∀ A ∈ Δ, M.gwSortCore P Γ (A.subst σ)) ∧
      M.Holds (.args Γ σ ts Δ)
  | .argsEq Γ σ ss ts Δ => M.gwCtx P Γ ∧ (∀ A ∈ Δ, M.gwSortCore P Γ (A.subst σ)) ∧
      M.Holds (.args Γ σ ss Δ) ∧ M.Holds (.args Γ σ ts Δ) ∧ M.Holds (.argsEq Γ σ ss ts Δ)

variable {P : Pres} {M : Model V}

/-- **`HoldsWF` is stronger than `Holds`**, in every model. -/
theorem gw_holds (J : Judgement) (h : M.HoldsWF P J) : M.Holds J := by
  cases J with
  | tele => exact trivial
  | sort => exact h.2.2
  | tm => exact h.2
  | tmEq => exact h.2.2.2
  | sortEq => exact h.2.2
  | args => exact h.2.2
  | argsEq => exact h.2.2.2.2

/-- In a model, well-formed arguments give the stability of the sort. -/
theorem gw_holds_sort_of_argsOK (hM : M.IsModel P) {Γ : Ctx} {A : Srt} (h : M.gwArgsOK P Γ A) :
    M.Holds (.sort Γ A) := by
  obtain ⟨Δ, hS, hm⟩ := h
  intro ρ ρ' hρ x y
  exact hM.decl A.sym _ hS _ _ (hm ρ ρ' hρ) x y

theorem gw_sortCore_iff (hM : M.IsModel P) {Γ : Ctx} {A : Srt} :
    M.gwSortCore P Γ A ↔ M.gwArgsOK P Γ A :=
  ⟨fun h => h.1, fun h => And.intro h (gw_holds_sort_of_argsOK hM h)⟩

theorem gw_ctx_take {Γ : Ctx} (h : M.gwCtx P Γ) (n : Nat) : M.gwCtx P (Γ.take n) := by
  intro i A hi
  have hlt := lt_of_getElem?_some hi
  have hin : i < n := by simp [List.length_take] at hlt; omega
  rw [List.getElem?_take_of_lt hin] at hi
  have e : (Γ.take n).take i = Γ.take i := by
    rw [List.take_take]
    congr 1
    omega
  rw [e]
  exact h i A hi

/-- A context judgement holds iff the context is well formed. -/
theorem gw_holdsWF_ctx {Γ : Ctx} : M.HoldsWF P (.ctx Γ) ↔ M.gwCtx P Γ := by
  constructor
  · intro h i A hi
    have h1 : M.gwSortWF P ([] ++ Γ.take i) A := h i A hi
    rw [List.nil_append] at h1
    exact h1.2
  · intro h i A hi
    show M.gwSortWF P ([] ++ Γ.take i) A
    rw [List.nil_append]
    exact And.intro (gw_ctx_take h i) (h i A hi)

/-- A telescope judgement, entry by entry. -/
theorem gw_holdsWF_tele_cons {Γ Δ : Ctx} {A : Srt} :
    M.HoldsWF P (.tele Γ (A :: Δ)) ↔ M.gwSortWF P Γ A ∧ M.HoldsWF P (.tele (Γ ++ [A]) Δ) := by
  show (∀ (i : Nat) (B : Srt), (A :: Δ)[i]? = some B → M.gwSortWF P (Γ ++ (A :: Δ).take i) B) ↔
    M.gwSortWF P Γ A ∧ ∀ (i : Nat) (B : Srt), Δ[i]? = some B → M.gwSortWF P (Γ ++ [A] ++ Δ.take i) B
  constructor
  · intro h
    refine And.intro ?_ (fun i B hi => ?_)
    · have h0 := h 0 A (by simp)
      simpa using h0
    · have h1 := h (i + 1) B (by simpa using hi)
      simpa [List.append_assoc] using h1
  · rintro ⟨h0, h⟩ i B hi
    cases i with
    | zero =>
      simp at hi
      subst hi
      simpa using h0
    | succ i =>
      have h1 := h i B (by simpa using hi)
      simpa [List.append_assoc] using h1

theorem gw_sortEq_symm {Γ : Ctx} {A B : Srt} (h : M.HoldsWF P (.sortEq Γ A B)) :
    M.HoldsWF P (.sortEq Γ B A) := by
  obtain ⟨hA, hB, hAB⟩ := h
  show M.gwSortWF P Γ B ∧ M.gwSortWF P Γ A ∧ M.Holds (.sortEq Γ B A)
  exact ⟨hB, hA, fun ρ hρ x y => (hAB ρ hρ x y).symm⟩

end Model

/-! ## Presupposition for sort equations and typing -/

/-- What presupposition says about a sort equation: both sides are sorts. -/
def gwPreSortM (P : Pres) : Judgement → Prop
  | .sortEq Γ A B => Derivable P (.sort Γ A) ∧ Derivable P (.sort Γ B)
  | _ => True

theorem gw_presup_sortEq_aux {P : Pres} (hP : P.WF) {J : Judgement} (h : Derivable P J) :
    gwPreSortM P J := by
  have hsc := Pres.scoped_of_WF hP
  induction h with
  | sortRefl hA _ =>
    simp only [gwPreSortM]
    exact ⟨hA, hA⟩
  | sortSymm _ ih =>
    simp only [gwPreSortM] at ih ⊢
    exact ⟨ih.2, ih.1⟩
  | sortTrans _ _ ih1 ih2 =>
    simp only [gwPreSortM] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | @sortCong Γ S Δ σ τ hS he _ =>
    simp only [gwPreSortM]
    have hp := gm_presup hP he
    simp only [gmPreM] at hp
    refine ⟨.sortSym hS hp.1, ?_⟩
    have hctx0 : Derivable (P.take S) (.ctx Δ) := hP S _ hS
    have hctx : Derivable P (.ctx Δ) := gm_derivable_take S hctx0
    have hΔsc : teleScoped 0 Δ = true := by
      have := Derivable.scoped hsc hctx
      simpa [Judgement.scoped] using this
    have hconv : ∀ A ∈ Δ, Derivable P (.sortEq Γ (A.subst σ) (A.subst τ)) := by
      intro A hA
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
      have hsortA := gm_tele_get hctx hi
      simp only [List.nil_append] at hsortA
      have hAsc : A.scoped i = true := by
        have := teleScoped_get hΔsc hi
        simpa using this
      have h1 : Derivable P (.args Γ (σ.take i) (σ.take i) (Δ.take i)) :=
        gm_args_param (gm_args_take i hp.1)
          fun C hC => (gm_srt_subst_take C (gm_take_scoped hΔsc hC)).symm
      have h2 : Derivable P (.argsEq Γ (σ.take i) (σ.take i) (τ.take i) (Δ.take i)) :=
        gm_argsEq_param (gm_argsEq_take i he)
          fun C hC => (gm_srt_subst_take C (gm_take_scoped hΔsc hC)).symm
      have hc := gm_cong hsc h1 h2 hsortA rfl
      simp only [gmCongM] at hc
      rwa [gm_srt_subst_take A hAsc, gm_srt_subst_take A hAsc] at hc
    exact .sortSym hS (gm_args_conv hp.2 hconv)
  | @sortAx Γ k Δ A B σ hk hσ _ =>
    simp only [gwPreSortM]
    obtain ⟨_, hA0, hB0⟩ := hP k _ hk
    exact ⟨gm_subst_derivable hsc (J := .sort Δ A) trivial (gm_derivable_take k hA0) hσ,
      gm_subst_derivable hsc (J := .sort Δ B) trivial (gm_derivable_take k hB0) hσ⟩
  | teleNil => trivial
  | teleCons => trivial
  | sortSym => trivial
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

/-- **Presupposition for sort equations**: in a well-formed presentation, the
two sides of a derivable sort equation are derivable sorts. -/
theorem gw_presup_sortEq {P : Pres} (hP : P.WF) {Γ : Ctx} {A B : Srt}
    (h : Derivable P (.sortEq Γ A B)) : Derivable P (.sort Γ A) ∧ Derivable P (.sort Γ B) :=
  gw_presup_sortEq_aux hP h

/-- **Presupposition for typing**: in a well-formed presentation, the sort of
a derivable term is a derivable sort. -/
theorem gw_presup_tm {P : Pres} (hP : P.WF) {Γ : Ctx} {t : Tm} {A : Srt}
    (h : Derivable P (.tm Γ t A)) : Derivable P (.sort Γ A) := by
  have hi := gq_inv hP h
  cases t with
  | var i =>
    simp only [gqInvM] at hi
    obtain ⟨_, _, h0⟩ := hi
    exact (gw_presup_sortEq hP h0).2
  | op f σ =>
    simp only [gqInvM] at hi
    obtain ⟨_, _, _, _, h0⟩ := hi
    exact (gw_presup_sortEq hP h0).2

/-- Telescopes grow at the end. -/
theorem gw_tele_snoc {P : Pres} : ∀ {Γ Δ : Ctx} {A : Srt}, Derivable P (.tele Γ Δ) →
    Derivable P (.sort (Γ ++ Δ) A) → Derivable P (.tele Γ (Δ ++ [A]))
  | Γ, [], A, _, hA => by
    rw [List.append_nil] at hA
    show Derivable P (.tele Γ [A])
    exact .teleCons hA .teleNil
  | Γ, B :: Δ, A, h, hA => by
    cases h with
    | teleCons hB hΔ =>
      have hA' : Derivable P (.sort ((Γ ++ [B]) ++ Δ) A) := by
        rw [List.append_assoc]
        exact hA
      show Derivable P (.tele Γ (B :: (Δ ++ [A])))
      exact .teleCons hB (gw_tele_snoc hΔ hA')

/-! ## Soundness -/

namespace Model

variable {V : Type u} [Inhabited V] {P : Pres} {M : Model V}

theorem gw_argsOK_sound (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {A : Srt}
    (h : Derivable P (.sort Γ A)) : M.gwArgsOK P Γ A := by
  have hsc := Pres.scoped_of_WF hP
  cases h with
  | @sortSym _ S Δ σ hS hσ =>
    refine ⟨Δ, hS, fun ρ ρ' hρ => ?_⟩
    have h1 := Model.sound_of_WF hP hM hσ ρ ρ' hρ
    have hlen := Model.len_of_argsRel h1 (M.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hsc hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    exact (M.argsRel_subst ρ σ Δ _ _ hD).1 h1

theorem gw_sortCore_sound (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {A : Srt}
    (h : Derivable P (.sort Γ A)) : M.gwSortCore P Γ A :=
  And.intro (gw_argsOK_sound hP hM h) (Model.sound_of_WF hP hM h)

theorem gw_ctx_sound (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} (h : Derivable P (.ctx Γ)) :
    M.gwCtx P Γ := by
  intro i A hi
  have h1 := gm_tele_get h hi
  simp only [List.nil_append] at h1
  exact gw_sortCore_sound hP hM h1

theorem gw_sortWF_sound (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {A : Srt}
    (h : Derivable P (.sort Γ A)) : M.gwSortWF P Γ A :=
  And.intro (gw_ctx_sound hP hM (ggCtxOf h)) (gw_sortCore_sound hP hM h)

/-- **Soundness for the reading with presuppositions**: in a well-formed
presentation, every derivable judgement, of every form, holds with its
presuppositions in every model. -/
theorem gw_sound (hP : P.WF) (hM : M.IsModel P) {J : Judgement} (h : Derivable P J) :
    M.HoldsWF P J := by
  cases J with
  | tele Γ Δ =>
    intro i A hi
    exact gw_sortWF_sound hP hM (gm_tele_get h hi)
  | sort Γ A => exact gw_sortWF_sound hP hM h
  | tm Γ t A =>
    show M.gwSortWF P Γ A ∧ M.Holds (.tm Γ t A)
    exact ⟨gw_sortWF_sound hP hM (gw_presup_tm hP h), Model.sound_of_WF hP hM h⟩
  | tmEq Γ t u A =>
    have hp := gm_presup hP h
    simp only [gmPreM] at hp
    show M.gwSortWF P Γ A ∧ M.Holds (.tm Γ t A) ∧ M.Holds (.tm Γ u A) ∧ M.Holds (.tmEq Γ t u A)
    exact ⟨gw_sortWF_sound hP hM (gw_presup_tm hP hp.1), Model.sound_of_WF hP hM hp.1,
      Model.sound_of_WF hP hM hp.2, Model.sound_of_WF hP hM h⟩
  | sortEq Γ A B =>
    have hp := gw_presup_sortEq hP h
    show M.gwSortWF P Γ A ∧ M.gwSortWF P Γ B ∧ M.Holds (.sortEq Γ A B)
    exact ⟨gw_sortWF_sound hP hM hp.1, gw_sortWF_sound hP hM hp.2, Model.sound_of_WF hP hM h⟩
  | args Γ σ ts Δ =>
    show M.gwCtx P Γ ∧ (∀ A ∈ Δ, M.gwSortCore P Γ (A.subst σ)) ∧ M.Holds (.args Γ σ ts Δ)
    refine ⟨gw_ctx_sound hP hM (gm_args_ctx h), fun A hA => ?_, Model.sound_of_WF hP hM h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    obtain ⟨t, _, ht⟩ := gm_args_nth h hi
    exact gw_sortCore_sound hP hM (gw_presup_tm hP ht)
  | argsEq Γ σ ss ts Δ =>
    have hp := gm_presup hP h
    simp only [gmPreM] at hp
    show M.gwCtx P Γ ∧ (∀ A ∈ Δ, M.gwSortCore P Γ (A.subst σ)) ∧ M.Holds (.args Γ σ ss Δ) ∧
      M.Holds (.args Γ σ ts Δ) ∧ M.Holds (.argsEq Γ σ ss ts Δ)
    refine ⟨gw_ctx_sound hP hM (gm_argsEq_ctx h), fun A hA => ?_, Model.sound_of_WF hP hM hp.1,
      Model.sound_of_WF hP hM hp.2, Model.sound_of_WF hP hM h⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
    obtain ⟨t, _, ht⟩ := gm_args_nth hp.1 hi
    exact gw_sortCore_sound hP hM (gw_presup_tm hP ht)

/-! ### Agreement with `Holds` where the presuppositions are derivable -/

/-- Over a derivable context, a sort judgement holds iff its arguments are
well formed. -/
theorem gw_sort_agree (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {A : Srt}
    (hΓ : Derivable P (.ctx Γ)) : M.HoldsWF P (.sort Γ A) ↔ M.gwArgsOK P Γ A := by
  constructor
  · intro h
    exact h.2.1
  · intro h
    exact And.intro (gw_ctx_sound hP hM hΓ) ((gw_sortCore_iff hM).2 h)

/-- At a derivable sort, `HoldsWF` and `Holds` agree on typing. -/
theorem gw_tm_agree (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {t : Tm} {A : Srt}
    (hA : Derivable P (.sort Γ A)) : M.HoldsWF P (.tm Γ t A) ↔ M.Holds (.tm Γ t A) :=
  ⟨fun h => h.2, fun h => And.intro (gw_sortWF_sound hP hM hA) h⟩

/-- Between derivable terms, `HoldsWF` and `Holds` agree on equations. -/
theorem gw_tmEq_agree (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {t u : Tm} {A : Srt}
    (ht : Derivable P (.tm Γ t A)) (hu : Derivable P (.tm Γ u A)) :
    M.HoldsWF P (.tmEq Γ t u A) ↔ M.Holds (.tmEq Γ t u A) :=
  ⟨fun h => h.2.2.2, fun h => And.intro (gw_sortWF_sound hP hM (gw_presup_tm hP ht))
    (And.intro (Model.sound_of_WF hP hM ht) (And.intro (Model.sound_of_WF hP hM hu) h))⟩

/-- Between derivable sorts, `HoldsWF` and `Holds` agree on sort equations. -/
theorem gw_sortEq_agree (hP : P.WF) (hM : M.IsModel P) {Γ : Ctx} {A B : Srt}
    (hA : Derivable P (.sort Γ A)) (hB : Derivable P (.sort Γ B)) :
    M.HoldsWF P (.sortEq Γ A B) ↔ M.Holds (.sortEq Γ A B) :=
  ⟨fun h => h.2.2, fun h => And.intro (gw_sortWF_sound hP hM hA)
    (And.intro (gw_sortWF_sound hP hM hB) h)⟩

end Model

/-! ## Validity and completeness -/

/-- **Validity with presuppositions**: `J` holds in the sense of `HoldsWF` in
every model of `P` over every universe in `Type`. -/
def gwValid (P : Pres) (J : Judgement) : Prop :=
  ∀ (V : Type) [Inhabited V] (M : Model V), M.IsModel P → M.HoldsWF P J

theorem gwValid_gq {P : Pres} {J : Judgement} (h : gwValid P J) : gqValid P J := by
  intro V _ M hM
  exact Model.gw_holds J (h V M hM)

section
variable {P : Pres}

/-- A scoped sort whose arguments are well formed in the term model over a
derivable context is derivable: at the generic environment, the arguments are
related to themselves in the argument context, which says that they form a
substitution. -/
theorem gw_sort_of_ctx (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) {A : Srt}
    (hA : A.scoped Γ.length = true) (H : (gqModel P Γ).gwArgsOK P Γ A) :
    Derivable P (.sort Γ A) := by
  obtain ⟨Δ, hS, hm⟩ := H
  have hsc := Pres.scoped_of_WF hP
  have hD : Ctx.scoped Δ.length Δ = true := by
    have := Pres.scoped_get hsc hS
    simpa [Decl.scoped] using this
  have hl := gm_ids_length Γ.length
  have has : Tm.scopedL Γ.length A.args = true := hA
  have h1 := hm _ _ (gqGen_env hP hΓ)
  have e : (gqModel P Γ).evL (gmIds Γ.length) A.args = A.args := by
    rw [gqEvL (gmIds Γ.length) A.args (by rw [hl]; exact has)]
    exact gm_substL_ids A.args has
  rw [e] at h1
  have h2 := (gqEnvRel_iff hsc hΓ hD _ _).1 h1
  have h3 := gm_presup hP h2
  simp only [gmPreM] at h3
  exact Derivable.sortSym hS h3.1

/-- **Completeness for telescopes over a derivable context.** -/
theorem gw_tele_of_ctx (hP : P.WF) : ∀ {Γ Δ : Ctx}, Derivable P (.ctx Γ) →
    teleScoped Γ.length Δ = true → gwValid P (.tele Γ Δ) → Derivable P (.tele Γ Δ)
  | _, [], _, _, _ => .teleNil
  | Γ, A :: Δ, hΓ, hsc, H => by
    simp only [teleScoped, Bool.and_eq_true] at hsc
    have hM := gqModel_isModel hP hΓ
    have h0 := (Model.gw_holdsWF_tele_cons.1 (H Tm (gqModel P Γ) hM)).1
    have hA : Derivable P (.sort Γ A) := gw_sort_of_ctx hP hΓ hsc.1 h0.2.1
    have hΓA : Derivable P (.ctx (Γ ++ [A])) := gw_tele_snoc hΓ (by simpa using hA)
    have hsc2 : teleScoped (Γ ++ [A]).length Δ = true := by simpa using hsc.2
    have H2 : gwValid P (.tele (Γ ++ [A]) Δ) := by
      intro V _ M hM'
      exact (Model.gw_holdsWF_tele_cons.1 (H V M hM')).2
    exact .teleCons hA (gw_tele_of_ctx hP hΓA hsc2 H2)

/-- **Completeness and soundness for contexts.** In a well-formed
presentation, `⊢ Γ` is derivable iff it is scoped and valid. -/
theorem gw_ctx_iff (hP : P.WF) {Γ : Ctx} :
    Derivable P (.ctx Γ) ↔ (Judgement.ctx Γ).scoped ∧ gwValid P (.ctx Γ) := by
  constructor
  · intro h
    refine ⟨Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hsc, H⟩
    exact gw_tele_of_ctx hP .teleNil hsc H

/-- A context that is well formed in every model, and scoped, is derivable. -/
theorem gw_ctx_of_valid (hP : P.WF) {Γ : Ctx} (hsc : (Judgement.ctx Γ).scoped)
    (H : ∀ (V : Type) [Inhabited V] (M : Model V), M.IsModel P → M.gwCtx P Γ) :
    Derivable P (.ctx Γ) := by
  refine (gw_ctx_iff hP).2 ⟨hsc, ?_⟩
  intro V _ M hM
  exact Model.gw_holdsWF_ctx.2 (H V M hM)

theorem gw_ctx_scoped_of {Γ : Ctx} (hP : P.WF) (h : Derivable P (.ctx Γ)) :
    (Judgement.ctx Γ).scoped :=
  Derivable.scoped (Pres.scoped_of_WF hP) h

/-- **Completeness and soundness for sort judgements.** In a well-formed
presentation, `Γ ⊢ A` is derivable iff `Γ` and `A` are scoped and it is
valid. -/
theorem gw_sort_iff (hP : P.WF) {Γ : Ctx} {A : Srt} :
    Derivable P (.sort Γ A) ↔
      (Judgement.ctx Γ).scoped ∧ (Judgement.sort Γ A).scoped ∧ gwValid P (.sort Γ A) := by
  constructor
  · intro h
    refine ⟨gw_ctx_scoped_of hP (ggCtxOf h), Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hΓsc, hAsc, H⟩
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid hP hΓsc ?_
      intro V _ M hM
      exact (H V M hM).1
    exact gw_sort_of_ctx hP hΓ hAsc (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ)).2.1

/-- **Completeness and soundness for typing, without `⊢ Γ`.** In a
well-formed presentation, `Γ ⊢ t : A` is derivable iff it and `Γ` are scoped
and it is valid. -/
theorem gw_tm_iff (hP : P.WF) {Γ : Ctx} {t : Tm} {A : Srt} :
    Derivable P (.tm Γ t A) ↔
      (Judgement.ctx Γ).scoped ∧ (Judgement.tm Γ t A).scoped ∧ gwValid P (.tm Γ t A) := by
  constructor
  · intro h
    refine ⟨gw_ctx_scoped_of hP (ggCtxOf h), Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hΓsc, hsc, H⟩
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid hP hΓsc ?_
      intro V _ M hM
      exact (H V M hM).1.1
    exact gq_complete_tm hP hΓ hsc.1 hsc.2 (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ)).2

/-- **Completeness and soundness for equations, without `⊢ Γ`.** -/
theorem gw_tmEq_iff (hP : P.WF) {Γ : Ctx} {t u : Tm} {A : Srt} :
    Derivable P (.tmEq Γ t u A) ↔
      (Judgement.ctx Γ).scoped ∧ (Judgement.tmEq Γ t u A).scoped ∧ gwValid P (.tmEq Γ t u A) := by
  constructor
  · intro h
    refine ⟨gw_ctx_scoped_of hP (ggCtxOf h), Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hΓsc, hsc, H⟩
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid hP hΓsc ?_
      intro V _ M hM
      exact (H V M hM).1.1
    exact gq_complete_tmEq hP hΓ hsc.1 hsc.2.1 hsc.2.2
      (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ)).2.2.2

/-- **Sort equations at an inhabited sort**: given some `Γ ⊢ t : A`, the sort
equation `Γ ⊢ A = B` is derivable iff it is scoped and valid. -/
theorem gw_sortEq_iff_of_tm (hP : P.WF) {Γ : Ctx} {A B : Srt} {t : Tm}
    (ht : Derivable P (.tm Γ t A)) :
    Derivable P (.sortEq Γ A B) ↔ (Judgement.sortEq Γ A B).scoped ∧ gwValid P (.sortEq Γ A B) := by
  constructor
  · intro h
    refine ⟨Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hsc, H⟩
    exact gq_complete_sortEq hP hsc.1 hsc.2 ht
      (H Tm (gqModel P Γ) (gqModel_isModel hP (ggCtxOf ht))).2.2

/-- The same with the term in the right-hand sort. -/
theorem gw_sortEq_iff_of_tm' (hP : P.WF) {Γ : Ctx} {A B : Srt} {t : Tm}
    (ht : Derivable P (.tm Γ t B)) :
    Derivable P (.sortEq Γ A B) ↔ (Judgement.sortEq Γ A B).scoped ∧ gwValid P (.sortEq Γ A B) := by
  constructor
  · intro h
    refine ⟨Derivable.scoped (Pres.scoped_of_WF hP) h, ?_⟩
    intro V _ M hM
    exact Model.gw_sound hP hM h
  · rintro ⟨hsc, H⟩
    have H' : gwValid P (.sortEq Γ B A) := by
      intro V _ M hM
      exact Model.gw_sortEq_symm (H V M hM)
    exact .sortSymm ((gw_sortEq_iff_of_tm hP ht).2 ⟨⟨hsc.2, hsc.1⟩, H'⟩)

/-! ### Argument lists -/

/-- Related argument lists at the generic environment of the term model are
derivably equal, entry by entry, when the instantiated entries are scoped. -/
theorem gw_argsEq_gen (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) (σ : List Tm) :
    ∀ (Δ : Ctx) (ss ts : List Tm), (∀ A ∈ Δ, (A.subst σ).scoped Γ.length = true) →
      (gqModel P Γ).argsRel (Δ.map (Srt.subst σ)) (gmIds Γ.length) ss ts →
      Derivable P (.argsEq Γ σ ss ts Δ)
  | [], [], [], _, _ => .argsEqNil hΓ
  | [], [], _ :: _, _, h => by simp [Model.argsRel] at h
  | [], _ :: _, [], _, h => by simp [Model.argsRel] at h
  | [], _ :: _, _ :: _, _, h => by simp [Model.argsRel] at h
  | _ :: _, [], [], _, h => by simp [Model.argsRel] at h
  | _ :: _, [], _ :: _, _, h => by simp [Model.argsRel] at h
  | _ :: _, _ :: _, [], _, h => by simp [Model.argsRel] at h
  | A :: Δ, s :: ss, t :: ts, hsc, h => by
    rw [List.map_cons, Model.argsRel_cons_cons] at h
    have hA : (A.subst σ).scoped Γ.length = true := hsc A (by simp)
    have e1 := (gqSrel (gmIds Γ.length) (A.subst σ) (by rw [gm_ids_length]; exact hA) s t).1 h.1
    rw [gm_srt_subst_ids _ hA] at e1
    exact .argsEqCons e1 (gw_argsEq_gen hP hΓ σ Δ ss ts (fun B hB => hsc B (by simp [hB])) h.2)

/-- **Completeness and soundness for argument lists**, given that the
instantiated entries are scoped. -/
theorem gw_args_iff (hP : P.WF) {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} :
    Derivable P (.args Γ σ ts Δ) ↔
      (Judgement.ctx Γ).scoped ∧ (Judgement.args Γ σ ts Δ).scoped ∧
        (∀ A ∈ Δ, (A.subst σ).scoped Γ.length = true) ∧ gwValid P (.args Γ σ ts Δ) := by
  have hsc0 := Pres.scoped_of_WF hP
  constructor
  · intro h
    refine ⟨gw_ctx_scoped_of hP (gm_args_ctx h), Derivable.scoped hsc0 h, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
      obtain ⟨t, _, ht⟩ := gm_args_nth h hi
      exact (Derivable.scoped hsc0 ht).2
    · intro V _ M hM
      exact Model.gw_sound hP hM h
  · rintro ⟨hΓsc, hsc, hΔsc, H⟩
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid hP hΓsc ?_
      intro V _ M hM
      exact (H V M hM).1
    have h1 := (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ)).2.2 (gmIds Γ.length) (gmIds Γ.length)
      (gqGen_env hP hΓ)
    have e : (gqModel P Γ).evL (gmIds Γ.length) ts = ts := by
      rw [gqEvL (gmIds Γ.length) ts (by rw [gm_ids_length]; exact hsc.2)]
      exact gm_substL_ids ts hsc.2
    rw [e] at h1
    have h2 := gm_presup hP (gw_argsEq_gen hP hΓ σ Δ ts ts hΔsc h1)
    simp only [gmPreM] at h2
    exact h2.1

/-- **Completeness and soundness for equal argument lists**, given that the
instantiated entries are scoped. -/
theorem gw_argsEq_iff (hP : P.WF) {Γ : Ctx} {σ ss ts : List Tm} {Δ : Ctx} :
    Derivable P (.argsEq Γ σ ss ts Δ) ↔
      (Judgement.ctx Γ).scoped ∧ (Judgement.argsEq Γ σ ss ts Δ).scoped ∧
        (∀ A ∈ Δ, (A.subst σ).scoped Γ.length = true) ∧ gwValid P (.argsEq Γ σ ss ts Δ) := by
  have hsc0 := Pres.scoped_of_WF hP
  constructor
  · intro h
    refine ⟨gw_ctx_scoped_of hP (gm_argsEq_ctx h), Derivable.scoped hsc0 h, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
      have hp := gm_presup hP h
      simp only [gmPreM] at hp
      obtain ⟨t, _, ht⟩ := gm_args_nth hp.1 hi
      exact (Derivable.scoped hsc0 ht).2
    · intro V _ M hM
      exact Model.gw_sound hP hM h
  · rintro ⟨hΓsc, hsc, hΔsc, H⟩
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid hP hΓsc ?_
      intro V _ M hM
      exact (H V M hM).1
    have h1 := (H Tm (gqModel P Γ) (gqModel_isModel hP hΓ)).2.2.2.2 (gmIds Γ.length)
      (gqGen_env hP hΓ)
    have es : (gqModel P Γ).evL (gmIds Γ.length) ss = ss := by
      rw [gqEvL (gmIds Γ.length) ss (by rw [gm_ids_length]; exact hsc.2.2.1)]
      exact gm_substL_ids ss hsc.2.2.1
    have et : (gqModel P Γ).evL (gmIds Γ.length) ts = ts := by
      rw [gqEvL (gmIds Γ.length) ts (by rw [gm_ids_length]; exact hsc.2.2.2)]
      exact gm_substL_ids ts hsc.2.2.2
    rw [es, et] at h1
    exact gw_argsEq_gen hP hΓ σ Δ ss ts hΔsc h1

end

end Gat
end TreeCalculus
