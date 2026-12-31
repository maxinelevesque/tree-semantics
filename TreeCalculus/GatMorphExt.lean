/-
# Generalized algebraic theories: extensions as updates

The basic update of a presentation is an extension: new declarations appended
at the end, `P ++ E`. Derivations survive it unchanged
(`gm_derivable_append`), and the canonical morphism `P → P ++ E` is the
identity of `P` (`gmIdM P`), which is well formed whenever `P` is
(`gmIncl_WF`); in particular the identity of a well-formed presentation is
well formed (`gmIdM_WF`). Restricting a model of `P ++ E` along it gives a
model of `P` (`gmIncl_restrict`).

The proof needs two facts about well-formed presentations that `GatCore`
does not state. Every term in a derivable judgement applies each operation
symbol to as many arguments as its declaration has (`gm_derivable_arity`),
so the declarations of a well-formed presentation have the arities of the
presentation (`gm_arity_of_WF`), and on such terms the identity morphism acts
as the identity (`gm_id_tm`). And the identity substitution of a context is a
substitution (`gm_ids_args`).

* **`gm_derivable_append`**       `Derivable P J → Derivable (P ++ E) J`
* `gmArityDecl`, `gmArityJ`, **`gm_derivable_arity`**, **`gm_arity_of_WF`**
                                  derivable terms have the arities of the presentation
* `gm_subst_ids`, **`gm_ids_args`**   `⊢ Δ` gives `Δ ⊢ (var 0, …, var (n-1)) : Δ`
* `gmShape_id`, **`gmIdM_WF`**, **`gmIncl_WF`**
                                  **`P.WF → gmWF P (P ++ E) (gmIdM P)`**, for every `E`
* `gm_opImg_scoped`, `gm_sortImg_scoped`, `gm_fits_of_arity`, `gm_fitsSrt_of_arity`,
  **`gmFitsPres_of_WF`**          **`P.WF → Q.scoped → gmWF P Q F → gmFitsPres F P`**
* `gmIncl_restrict`               a model of `P ++ E` restricts to a model of `P`

Not proved here. Conservativity: an extension may derive new equations
between old terms (adding an axiom does), so `Derivable (P ++ E) J` for a
judgement `J` of `P` does not give `Derivable P J` in general; when it does
(definitional extensions, extensions by new sorts and operations only) is not
studied here. Pushouts of presentations (amalgamating two extensions of a
common part; done later in `GatMigPush`) and the well-formedness of `P ++ E` itself, which `gmIncl_WF`
does not need.
-/
import TreeCalculus.GatMorphComp

namespace TreeCalculus
namespace Gat

/-! ## Extensions keep derivations -/

theorem gm_get_append {P : Pres} (E : Pres) {k : Nat} {D : Decl} (h : P[k]? = some D) :
    (P ++ E)[k]? = some D := by
  rw [List.getElem?_append_left (lt_of_getElem?_some h)]
  exact h

/-- **Adding declarations keeps derivations.** -/
theorem gm_derivable_append {P : Pres} (E : Pres) {J : Judgement} (h : Derivable P J) :
    Derivable (P ++ E) J := by
  induction h with
  | teleNil => exact .teleNil
  | teleCons _ _ ih1 ih2 => exact .teleCons ih1 ih2
  | sortSym hS _ ih => exact .sortSym (gm_get_append E hS) ih
  | var _ hi ih => exact .var ih hi
  | op hf _ ih => exact .op (gm_get_append E hf) ih
  | conv _ _ ih1 ih2 => exact .conv ih1 ih2
  | refl _ ih => exact .refl ih
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | convEq _ _ ih1 ih2 => exact .convEq ih1 ih2
  | opCong hf _ ih => exact .opCong (gm_get_append E hf) ih
  | ax hk _ ih => exact .ax (gm_get_append E hk) ih
  | sortRefl _ ih => exact .sortRefl ih
  | sortSymm _ ih => exact .sortSymm ih
  | sortTrans _ _ ih1 ih2 => exact .sortTrans ih1 ih2
  | sortCong hS _ ih => exact .sortCong (gm_get_append E hS) ih
  | sortAx hk _ ih => exact .sortAx (gm_get_append E hk) ih
  | argsNil _ ih => exact .argsNil ih
  | argsCons _ _ ih1 ih2 => exact .argsCons ih1 ih2
  | argsEqNil _ ih => exact .argsEqNil ih
  | argsEqCons _ _ ih1 ih2 => exact .argsEqCons ih1 ih2

/-- A derivation over a prefix is a derivation over the whole presentation. -/
theorem gm_derivable_take {P : Pres} (k : Nat) {J : Judgement} (h : Derivable (P.take k) J) :
    Derivable P J := by
  have := gm_derivable_append (P.drop k) h
  rwa [List.take_append_drop] at this

/-! ## Arities of derivable terms -/

theorem gm_arityL_iff (P : Pres) : ∀ ts : List Tm, gmArityL P ts = true ↔ ∀ t ∈ ts, gmArity P t = true
  | [] => by simp [gmArityL]
  | t :: ts => by simp [gmArityL, gm_arityL_iff P ts]

mutual
theorem gm_arity_subst {P : Pres} {σ : List Tm} (hσ : gmArityL P σ = true) : ∀ t : Tm,
    gmArity P t = true → gmArity P (t.subst σ) = true
  | .var i, _ => by
    simp only [Tm.subst_var]
    by_cases h : i < σ.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact (gm_arityL_iff P σ).1 hσ _ (List.getElem_mem h)
    · rw [gm_getD_out σ i (Nat.le_of_not_lt h)]
      rfl
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true] at h
    simp only [Tm.subst_op, gmArity, Bool.and_eq_true, List.length_map]
    exact ⟨h.1, gm_arityL_subst hσ ts h.2⟩
theorem gm_arityL_subst {P : Pres} {σ : List Tm} (hσ : gmArityL P σ = true) : ∀ ts : List Tm,
    gmArityL P ts = true → gmArityL P (ts.map (Tm.subst σ)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [List.map_cons, gmArityL, Bool.and_eq_true]
    exact ⟨gm_arity_subst hσ t h.1, gm_arityL_subst hσ ts h.2⟩
end

theorem gm_aritySrt_subst {P : Pres} {σ : List Tm} (hσ : gmArityL P σ = true) (A : Srt)
    (h : gmAritySrt P A = true) : gmAritySrt P (A.subst σ) = true := by
  simp only [gmAritySrt, Bool.and_eq_true] at h
  simp only [gmAritySrt, Srt.subst, Tm.substL_eq_map, List.length_map, Bool.and_eq_true]
  exact ⟨h.1, gm_arityL_subst hσ A.args h.2⟩

/-- The arities of a declaration: every sort and term in it has the arities of
`P`. -/
def gmArityDecl (P : Pres) : Decl → Bool
  | .sort Δ => Δ.all (gmAritySrt P)
  | .op Δ B => Δ.all (gmAritySrt P) && gmAritySrt P B
  | .ax Δ l r A => Δ.all (gmAritySrt P) && gmArity P l && gmArity P r && gmAritySrt P A
  | .sortAx Δ A B => Δ.all (gmAritySrt P) && gmAritySrt P A && gmAritySrt P B

/-- The arities of a judgement: of its telescope, sorts and terms (not of the
context, except for telescopes), and argument lists have the length of their
telescope. -/
def gmArityJ (P : Pres) : Judgement → Prop
  | .tele _ Δ => Δ.all (gmAritySrt P) = true
  | .sort _ A => gmAritySrt P A = true
  | .tm _ t A => gmArity P t = true ∧ gmAritySrt P A = true
  | .tmEq _ t u A => gmArity P t = true ∧ gmArity P u = true ∧ gmAritySrt P A = true
  | .sortEq _ A B => gmAritySrt P A = true ∧ gmAritySrt P B = true
  | .args _ _ ts Δ => ts.length = Δ.length ∧ gmArityL P ts = true
  | .argsEq _ _ ss ts Δ => ss.length = Δ.length ∧ ts.length = Δ.length ∧ gmArityL P ss = true ∧
      gmArityL P ts = true

/-- **Derivable judgements have the arities of the presentation**, when its
declarations do. -/
theorem gm_derivable_arity {P : Pres} (hP : ∀ (k : Nat) (D : Decl), P[k]? = some D → gmArityDecl P D = true)
    {J : Judgement} (h : Derivable P J) : gmArityJ P J := by
  induction h with
  | teleNil => simp [gmArityJ]
  | teleCons _ _ ih1 ih2 =>
    simp only [gmArityJ, List.all_cons, Bool.and_eq_true] at ih1 ih2 ⊢
    exact ⟨ih1, ih2⟩
  | @sortSym Γ S Δ σ hS _ ih =>
    simp only [gmArityJ] at ih ⊢
    simp [gmAritySrt, gmSortArity, hS, ih.1, ih.2]
  | @var Γ i A _ hi ih =>
    simp only [gmArityJ] at ih ⊢
    exact ⟨rfl, List.all_eq_true.1 ih A (List.mem_of_getElem? hi)⟩
  | @op Γ f Δ B σ hf _ ih =>
    simp only [gmArityJ] at ih ⊢
    have hd := hP f _ hf
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    refine ⟨?_, gm_aritySrt_subst ih.2 B hd.2⟩
    simp [gmArity, gmOpArity, hf, ih.1, ih.2]
  | conv _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | refl _ ih =>
    simp only [gmArityJ] at ih ⊢
    exact ⟨ih.1, ih.1, ih.2⟩
  | symm _ ih =>
    simp only [gmArityJ] at ih ⊢
    exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2.1, ih1.2.2⟩
  | convEq _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih1.2.1, ih2.2⟩
  | @opCong Γ f Δ B σ τ hf _ ih =>
    simp only [gmArityJ] at ih ⊢
    have hd := hP f _ hf
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    refine ⟨?_, ?_, gm_aritySrt_subst ih.2.2.1 B hd.2⟩
    · simp [gmArity, gmOpArity, hf, ih.1, ih.2.2.1]
    · simp [gmArity, gmOpArity, hf, ih.2.1, ih.2.2.2]
  | @ax Γ k Δ l r A σ hk _ ih =>
    simp only [gmArityJ] at ih ⊢
    have hd := hP k _ hk
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    exact ⟨gm_arity_subst ih.2 l hd.1.1.2, gm_arity_subst ih.2 r hd.1.2,
      gm_aritySrt_subst ih.2 A hd.2⟩
  | sortRefl _ ih =>
    simp only [gmArityJ] at ih ⊢
    exact ⟨ih, ih⟩
  | sortSymm _ ih =>
    simp only [gmArityJ] at ih ⊢
    exact ⟨ih.2, ih.1⟩
  | sortTrans _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | @sortCong Γ S Δ σ τ hS _ ih =>
    simp only [gmArityJ] at ih ⊢
    refine ⟨?_, ?_⟩
    · simp [gmAritySrt, gmSortArity, hS, ih.1, ih.2.2.1]
    · simp [gmAritySrt, gmSortArity, hS, ih.2.1, ih.2.2.2]
  | @sortAx Γ k Δ A B σ hk _ ih =>
    simp only [gmArityJ] at ih ⊢
    have hd := hP k _ hk
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    exact ⟨gm_aritySrt_subst ih.2 A hd.1.2, gm_aritySrt_subst ih.2 B hd.2⟩
  | argsNil _ _ =>
    simp [gmArityJ, gmArityL]
  | argsCons _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    simp only [List.length_cons, gmArityL, Bool.and_eq_true]
    exact ⟨congrArg (· + 1) ih2.1, ih1.1, ih2.2⟩
  | argsEqNil _ _ =>
    simp [gmArityJ, gmArityL]
  | argsEqCons _ _ ih1 ih2 =>
    simp only [gmArityJ] at ih1 ih2 ⊢
    simp only [List.length_cons, gmArityL, Bool.and_eq_true]
    exact ⟨congrArg (· + 1) ih2.1, congrArg (· + 1) ih2.2.1, ⟨ih1.1, ih2.2.2.1⟩, ih1.2.1, ih2.2.2.2⟩

/-! ### Arities along a growing presentation -/

/-- Lookups in `Q` are lookups in `P` (for instance, `Q` is a prefix of `P`). -/
abbrev GmSub (Q P : Pres) : Prop := ∀ (k : Nat) (D : Decl), Q[k]? = some D → P[k]? = some D

theorem gm_opArity_mono {P Q : Pres} (hsub : GmSub Q P) {f n : Nat} (h : gmOpArity Q f = some n) :
    gmOpArity P f = some n := by
  obtain ⟨Δ, B, hf, rfl⟩ := gmOpArity_some h
  simp [gmOpArity, hsub _ _ hf]

theorem gm_sortArity_mono {P Q : Pres} (hsub : GmSub Q P) {S n : Nat} (h : gmSortArity Q S = some n) :
    gmSortArity P S = some n := by
  obtain ⟨Δ, hS, rfl⟩ := gmSortArity_some h
  simp [gmSortArity, hsub _ _ hS]

mutual
theorem gm_arity_mono {P Q : Pres} (hsub : GmSub Q P) : ∀ t : Tm, gmArity Q t = true → gmArity P t = true
  | .var _, _ => rfl
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨gm_opArity_mono hsub h.1, gm_arityL_mono hsub ts h.2⟩
theorem gm_arityL_mono {P Q : Pres} (hsub : GmSub Q P) : ∀ ts : List Tm,
    gmArityL Q ts = true → gmArityL P ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h ⊢
    exact ⟨gm_arity_mono hsub t h.1, gm_arityL_mono hsub ts h.2⟩
end

theorem gm_aritySrt_mono {P Q : Pres} (hsub : GmSub Q P) (A : Srt) (h : gmAritySrt Q A = true) :
    gmAritySrt P A = true := by
  simp only [gmAritySrt, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨gm_sortArity_mono hsub h.1, gm_arityL_mono hsub A.args h.2⟩

theorem gm_arityCtx_mono {P Q : Pres} (hsub : GmSub Q P) (Δ : Ctx) (h : Δ.all (gmAritySrt Q) = true) :
    Δ.all (gmAritySrt P) = true :=
  List.all_eq_true.2 fun A hA => gm_aritySrt_mono hsub A (List.all_eq_true.1 h A hA)

theorem gm_arityDecl_mono {P Q : Pres} (hsub : GmSub Q P) (D : Decl) (h : gmArityDecl Q D = true) :
    gmArityDecl P D = true := by
  cases D <;> simp only [gmArityDecl, Bool.and_eq_true] at h ⊢
  · exact gm_arityCtx_mono hsub _ h
  · exact ⟨gm_arityCtx_mono hsub _ h.1, gm_aritySrt_mono hsub _ h.2⟩
  · exact ⟨⟨⟨gm_arityCtx_mono hsub _ h.1.1.1, gm_arity_mono hsub _ h.1.1.2⟩,
      gm_arity_mono hsub _ h.1.2⟩, gm_aritySrt_mono hsub _ h.2⟩
  · exact ⟨⟨gm_arityCtx_mono hsub _ h.1.1, gm_aritySrt_mono hsub _ h.1.2⟩, gm_aritySrt_mono hsub _ h.2⟩

theorem gm_get_of_take {P : Pres} {k j : Nat} {D : Decl} (h : (P.take k)[j]? = some D) :
    P[j]? = some D := by
  have := gm_get_append (P.drop k) h
  rwa [List.take_append_drop] at this

/-- A declaration well formed over `Q` has the arities of `Q`, when the
declarations of `Q` do. -/
theorem gm_arityDecl_of_WF {Q : Pres} (hQ : ∀ (k : Nat) (D : Decl), Q[k]? = some D → gmArityDecl Q D = true)
    {D : Decl} (h : D.WF Q) : gmArityDecl Q D = true := by
  cases D with
  | sort Δ => exact gm_derivable_arity hQ (J := .ctx Δ) h
  | op Δ B =>
    have e1 := gm_derivable_arity hQ h.1
    have e2 := gm_derivable_arity hQ h.2
    simp only [gmArityJ] at e1 e2
    simp only [gmArityDecl, Bool.and_eq_true]
    exact ⟨e1, e2⟩
  | ax Δ l r A =>
    have e1 := gm_derivable_arity hQ h.1
    have e3 := gm_derivable_arity hQ h.2.2.1
    have e4 := gm_derivable_arity hQ h.2.2.2
    simp only [gmArityJ] at e1 e3 e4
    simp only [gmArityDecl, Bool.and_eq_true]
    exact ⟨⟨⟨e1, e3.1⟩, e4.1⟩, e3.2⟩
  | sortAx Δ A B =>
    have e1 := gm_derivable_arity hQ h.1
    have e2 := gm_derivable_arity hQ h.2.1
    have e3 := gm_derivable_arity hQ h.2.2
    simp only [gmArityJ] at e1 e2 e3
    simp only [gmArityDecl, Bool.and_eq_true]
    exact ⟨⟨e1, e2⟩, e3⟩

/-- **The declarations of a well-formed presentation have its arities.** -/
theorem gm_arity_of_WF {P : Pres} (hP : P.WF) :
    ∀ (k : Nat) (D : Decl), P[k]? = some D → gmArityDecl P D = true := by
  -- each declaration has the arities of the prefix before it
  have key : ∀ (n k : Nat) (D : Decl), k < n → P[k]? = some D → gmArityDecl (P.take k) D = true := by
    intro n
    induction n with
    | zero => intro k D hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k D hk hD
      rcases Nat.lt_or_ge k n with hkn | hkn
      · exact ih k D hkn hD
      · have hkn' : k = n := by omega
        subst hkn'
        apply gm_arityDecl_of_WF _ (hP k D hD)
        intro j E hE
        have hjl := lt_of_getElem?_some hE
        have hjk : j < k := by simp [List.length_take] at hjl; omega
        have hE' := gm_get_of_take hE
        apply gm_arityDecl_mono _ E (ih j E hjk hE')
        intro i F hF
        have hil := lt_of_getElem?_some hF
        have hij : i < j := by simp [List.length_take] at hil; omega
        rw [List.getElem?_take_of_lt (by omega)]
        exact gm_get_of_take hF
  intro k D hD
  exact gm_arityDecl_mono (fun _ _ h => gm_get_of_take h) D (key (k + 1) k D (Nat.lt_succ_self k) hD)

/-! ## The identity substitution -/

mutual
theorem gm_subst_ids {n : Nat} : ∀ t : Tm, t.scoped n = true → t.subst (gmIds n) = t
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp [gmIds, List.getD_eq_getElem?_getD, h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst_op]
    rw [gm_substL_ids ts h]
theorem gm_substL_ids {n : Nat} : ∀ ts : List Tm, Tm.scopedL n ts = true →
    ts.map (Tm.subst (gmIds n)) = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_subst_ids t h.1, gm_substL_ids ts h.2]
end

theorem gm_srt_subst_ids {n : Nat} (A : Srt) (h : A.scoped n = true) : A.subst (gmIds n) = A := by
  simp only [Srt.subst, Tm.substL_eq_map]
  rw [gm_substL_ids A.args h]

/-- **The identity substitution of a context**: in a scoped presentation, a
derivable context `Δ` gives `Δ ⊢ (var 0, …, var (n-1)) : Δ`. -/
theorem gm_ids_args {P : Pres} (hP : P.scoped = true) {Δ : Ctx} (hΔ : Derivable P (.ctx Δ)) :
    Derivable P (.args Δ (gmIds Δ.length) (gmIds Δ.length) Δ) := by
  have hsc : Ctx.scoped Δ.length Δ = true := teleScoped_ctx (Derivable.scoped hP hΔ)
  have key : ∀ (suf pre : Ctx), pre ++ suf = Δ →
      Derivable P (.args Δ (gmIds Δ.length) ((List.range' pre.length suf.length).map Tm.var) suf) := by
    intro suf
    induction suf with
    | nil => intro pre _; simpa using Derivable.argsNil (σ := gmIds Δ.length) hΔ
    | cons A suf ih =>
      intro pre hpre
      rw [List.length_cons, List.range'_succ, List.map_cons]
      apply Derivable.argsCons
      · have hA : Δ[pre.length]? = some A := by rw [← hpre]; simp
        have hAs : A.scoped Δ.length = true := List.all_eq_true.1 hsc A (List.mem_of_getElem? hA)
        rw [gm_srt_subst_ids A hAs]
        exact .var hΔ hA
      · have := ih (pre ++ [A]) (by rw [← hpre]; simp)
        simpa using this
  have := key Δ [] (List.nil_append Δ)
  have e : (List.range' 0 Δ.length).map Tm.var = gmIds Δ.length := by
    rw [gmIds, List.range_eq_range']
  rw [List.length_nil, e] at this
  exact this

/-! ## The identity and inclusions are well formed -/

theorem gm_ctx_id {P : Pres} (Δ : Ctx) (h : Δ.all (gmAritySrt P) = true) :
    gmCtx (gmIdM P) Δ = Δ := by
  have : Δ.map (gmSrt (gmIdM P)) = Δ.map id :=
    List.map_congr_left fun A hA => gm_id_srt P A (List.all_eq_true.1 h A hA)
  simpa [gmCtx] using this

/-- The identity has the shape of `P`. -/
theorem gmShape_id (P : Pres) : gmShape P (gmIdM P) = true := by
  simp only [gmShape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨by simp [gmIdM], ?_⟩
  apply List.all_eq_true.2
  intro k hk
  obtain ⟨D, hD⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem (List.mem_range.1 hk)⟩
  simp only [hD, gmIdM_get hD]
  cases D <;> rfl

/-- **The identity of a well-formed presentation is well formed.** -/
theorem gmIdM_WF {P : Pres} (hP : P.WF) : gmWF P P (gmIdM P) := by
  refine ⟨gmShape_id P, ?_⟩
  intro k D hk
  have hsc := Pres.scoped_of_WF hP
  have har := gm_arity_of_WF hP k D hk
  have hwf := hP k D hk
  have hDsc := Pres.scoped_get hsc hk
  cases D with
  | sort Δ =>
    simp only [gmArityDecl] at har
    simp only [gmObl, gm_ctx_id Δ har, gm_id_sortImg hk]
    exact .sortSym hk (gm_ids_args hsc (gm_derivable_take k hwf))
  | op Δ B =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [Decl.scoped, Bool.and_eq_true] at hDsc
    simp only [gmObl, gm_ctx_id Δ har.1, gm_id_opImg hk, gm_id_srt P B har.2]
    have := Derivable.op hk (gm_ids_args hsc (gm_derivable_take k hwf.1))
    rwa [gm_srt_subst_ids B hDsc.2] at this
  | ax Δ l r A =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [Decl.scoped, Bool.and_eq_true] at hDsc
    simp only [gmObl, gm_ctx_id Δ har.1.1.1, gm_id_tm P l har.1.1.2, gm_id_tm P r har.1.2,
      gm_id_srt P A har.2]
    have := Derivable.ax hk (gm_ids_args hsc (gm_derivable_take k hwf.1))
    rwa [gm_subst_ids l hDsc.1.1.2, gm_subst_ids r hDsc.1.2, gm_srt_subst_ids A hDsc.2] at this
  | sortAx Δ A B =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [Decl.scoped, Bool.and_eq_true] at hDsc
    simp only [gmObl, gm_ctx_id Δ har.1.1, gm_id_srt P A har.1.2, gm_id_srt P B har.2]
    have := Derivable.sortAx hk (gm_ids_args hsc (gm_derivable_take k hwf.1))
    rwa [gm_srt_subst_ids A hDsc.1.2, gm_srt_subst_ids B hDsc.2] at this

/-- **The canonical morphism into an extension is well formed**: for every
well-formed `P` and every list of declarations `E`, the identity of `P` is a
well-formed morphism `P → P ++ E`. -/
theorem gmIncl_WF {P : Pres} (hP : P.WF) (E : Pres) : gmWF P (P ++ E) (gmIdM P) :=
  ⟨gmShape_id P, fun k D hk => gm_derivable_append E ((gmIdM_WF hP).2 k D hk)⟩

/-! ## Declarations fit well-formed morphisms -/

section
variable {P Q : Pres} {F : GmMorph}

/-- The image of an operation symbol under a well-formed morphism is a term
mentioning only the symbol's argument variables. -/
theorem gm_opImg_scoped (hQ : Q.scoped = true) (hF : gmWF P Q F) {f : Nat} {Δ : Ctx} {B : Srt}
    (hf : P[f]? = some (.op Δ B)) : ∃ u, F[f]? = some (.op u) ∧ u.scoped Δ.length = true := by
  obtain ⟨u, hu⟩ := gmShape_op hF.1 hf
  have hob := Derivable.scoped hQ (hF.2 f _ hf)
  simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
  have e : gmOpImg F f = u := by simp [gmOpImg, hu]
  exact ⟨u, hu, e ▸ hob.1⟩

/-- The image of a sort symbol under a well-formed morphism is a sort
expression mentioning only the symbol's argument variables. -/
theorem gm_sortImg_scoped (hQ : Q.scoped = true) (hF : gmWF P Q F) {S : Nat} {Δ : Ctx}
    (hS : P[S]? = some (.sort Δ)) : ∃ B, F[S]? = some (.sort B) ∧ B.scoped Δ.length = true := by
  obtain ⟨B, hB⟩ := gmShape_sort hF.1 hS
  have hob := Derivable.scoped hQ (hF.2 S _ hS)
  simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
  have e : gmSortImg F S = B := by simp [gmSortImg, hB]
  exact ⟨B, hB, e ▸ hob⟩

mutual
/-- A term with the arities of `P` fits every well-formed morphism out of `P`. -/
theorem gm_fits_of_arity (hQ : Q.scoped = true) (hF : gmWF P Q F) : ∀ t : Tm,
    gmArity P t = true → gmFits F t = true
  | .var _, _ => rfl
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨Δ, B, hf, hl⟩ := gmOpArity_some h.1
    obtain ⟨u, hu, hs⟩ := gm_opImg_scoped hQ hF hf
    simp only [gmFits, hu, Bool.and_eq_true]
    exact ⟨hl ▸ hs, gm_fitsL_of_arity hQ hF ts h.2⟩
theorem gm_fitsL_of_arity (hQ : Q.scoped = true) (hF : gmWF P Q F) : ∀ ts : List Tm,
    gmArityL P ts = true → gmFitsL F ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [gmFitsL, gm_fits_of_arity hQ hF t h.1, gm_fitsL_of_arity hQ hF ts h.2, Bool.and_self]
end

/-- A sort with the arities of `P` fits every well-formed morphism out of `P`. -/
theorem gm_fitsSrt_of_arity (hQ : Q.scoped = true) (hF : gmWF P Q F) (A : Srt)
    (h : gmAritySrt P A = true) : gmFitsSrt F A = true := by
  obtain ⟨S, as⟩ := A
  simp only [gmAritySrt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨Δ, hS, hl⟩ := gmSortArity_some h.1
  obtain ⟨B, hB, hs⟩ := gm_sortImg_scoped hQ hF hS
  simp only [gmFitsSrt, hB, Bool.and_eq_true]
  exact ⟨hl ▸ hs, gm_fitsL_of_arity hQ hF as h.2⟩

/-- **The declarations of a well-formed presentation fit every well-formed
morphism out of it**: the fitting hypothesis of `gmComp_WF` follows from
well-formedness. -/
theorem gmFitsPres_of_WF (hP : P.WF) (hQ : Q.scoped = true) (hF : gmWF P Q F) :
    gmFitsPres F P = true := by
  have har := gm_arity_of_WF hP
  have hctx : ∀ Δ : Ctx, Δ.all (gmAritySrt P) = true → Δ.all (gmFitsSrt F) = true := fun Δ h =>
    List.all_eq_true.2 fun A hA => gm_fitsSrt_of_arity hQ hF A (List.all_eq_true.1 h A hA)
  apply List.all_eq_true.2
  intro k hk
  obtain ⟨D, hD⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem (List.mem_range.1 hk)⟩
  have hd := har k D hD
  cases D with
  | sort Δ =>
    obtain ⟨A, hA⟩ := gmShape_sort hF.1 hD
    simp only [gmArityDecl] at hd
    simp only [hD, hA, hctx Δ hd, Bool.and_self]
  | op Δ B =>
    obtain ⟨t, ht⟩ := gmShape_op hF.1 hD
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    simp only [hD, ht, hctx Δ hd.1, gm_fitsSrt_of_arity hQ hF B hd.2, Bool.and_self]
  | ax Δ l r A =>
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    simp only [hD, hctx Δ hd.1.1.1, gm_fits_of_arity hQ hF l hd.1.1.2, gm_fits_of_arity hQ hF r hd.1.2,
      gm_fitsSrt_of_arity hQ hF A hd.2, Bool.and_self]
  | sortAx Δ A B =>
    simp only [gmArityDecl, Bool.and_eq_true] at hd
    simp only [hD, hctx Δ hd.1.1, gm_fitsSrt_of_arity hQ hF A hd.1.2, gm_fitsSrt_of_arity hQ hF B hd.2,
      Bool.and_self]

end

/-- A model of an extension, in sets, restricts to a model of the original
presentation. -/
theorem gmIncl_restrict {V : Type _} [Inhabited V] {P E : Pres} {N : SetModel V} (hP : P.WF)
    (hPE : (P ++ E).scoped = true) (hN : N.IsModel (P ++ E)) : (gmSetModel (gmIdM P) N).IsModel P :=
  gmSet_isModel hPE (gmIncl_WF hP E) hN

end Gat
end TreeCalculus
