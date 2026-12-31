/-
# Generalized algebraic theories: presupposition, and transport without regularity

In a well-formed presentation the two sides of a derivable equation are
derivable terms of its sort (`gm_presup`): Cartmell's presupposition lemma for
term equations and for equal argument lists. The proof uses admissibility of
substitution (`gm_subst_derivable`) and of *functionality*, congruence of a
derivable term or sort in equal substitutions (`gm_cong`), which, unlike
`gmCong_ok`, allows conversions, given that the left substitution is a
substitution. The hard case is congruence of an operation symbol: the right
side `f τ` has the sort `B[σ]` only after converting each argument along
`Δᵢ[σ] = Δᵢ[τ]`, an instance of functionality for the sorts of the
declaration's context (`gm_tele_get`, `gm_args_take`).

With presupposition the regularity condition of `gmD_ok` can be dropped at
the level of derivability: **for well-formed `P`, `Q`, every well-formed
morphism `F : P → Q` and every judgement `J` with `gmArgsOK J`,
`Derivable P J → Derivable Q (gmJ F J)`** (`gm_derivable_WF`). The side
condition `gmArgsOK J` (the telescope of an `args` or `argsEq` judgement
mentions only the variables of its substitution) is `True` for every other
judgement form, so it is trivial for sorts, terms, equations and telescopes. A congruence node of `P` becomes functionality of the
image term, whose left substitution is a substitution by presupposition in
`Q`.

* `gm_args_nth`, `gm_args_ctx`, `gm_argsEq_nth`, `gm_argsEq_ctx`   entries of argument judgements
* `gmCongM`, **`gm_cong`**        functionality: `Δ ⊢ u : A`, `Γ ⊢ σ : Δ`, `Γ ⊢ σ = τ : Δ` give
                                  `Γ ⊢ u[σ] = u[τ] : A[σ]`, and likewise for sorts and arguments
* `gm_tele_get`, `gm_args_take`, `gm_args_param`, `gm_args_conv`, `gm_srt_subst_take`
* `gmPreM`, **`gm_presup`**       **in a well-formed presentation, `Γ ⊢ t = u : A` gives
                                  `Γ ⊢ t : A` and `Γ ⊢ u : A`**; `argsEq` gives both `args`
* **`gm_derivable_WF`**           **`P.WF → Q.WF → gmWF P Q F → Derivable P J → gmArgsOK J →
                                  Derivable Q (gmJ F J)`** (`gmArgsOK J` is `True` unless `J`
                                  is an `args` or `argsEq` judgement)
* `gmComp_WF_of_fits`, **`gmComp_WF_of_WF`**
                                  composites of well-formed morphisms, without regularity;
                                  for well-formed `P` without a fitting hypothesis

Not proved here. The presupposition lemma for sort equations (`Γ ⊢ A = B`
gives `Γ ⊢ A` and `Γ ⊢ B`) and for typing (`Γ ⊢ t : A` gives `Γ ⊢ A`), which
the transport does not need; uniqueness of sorts. `gm_derivable_WF` is proved
on `Derivable`, not on trees: a computable translation of trees without
regularity would have to compute presupposition derivations, and is not given.
-/
import TreeCalculus.GatMorphExt

namespace TreeCalculus
namespace Gat

section
variable {Q : Pres}

/-! ## Entries of argument judgements -/

theorem gm_args_nth {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} {i : Nat} {A : Srt}
    (h : Derivable Q (.args Γ σ ts Δ)) (hA : Δ[i]? = some A) :
    ∃ t, ts[i]? = some t ∧ Derivable Q (.tm Γ t (A.subst σ)) := by
  obtain ⟨d, hd⟩ := check_complete h
  obtain ⟨t, ht, hc⟩ := gmArgsNth_ok d hd hA
  exact ⟨t, ht, check_sound _ hc⟩

theorem gm_args_ctx {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} (h : Derivable Q (.args Γ σ ts Δ)) :
    Derivable Q (.ctx Γ) := by
  obtain ⟨d, hd⟩ := check_complete h
  exact check_sound _ (gmArgsCtx_ok d hd)

theorem gm_argsEq_nth {Γ : Ctx} {ρ ss ts : List Tm} {Δ : Ctx} {i : Nat} {A : Srt}
    (h : Derivable Q (.argsEq Γ ρ ss ts Δ)) (hA : Δ[i]? = some A) :
    ∃ s t, ss[i]? = some s ∧ ts[i]? = some t ∧ Derivable Q (.tmEq Γ s t (A.subst ρ)) := by
  obtain ⟨d, hd⟩ := check_complete h
  obtain ⟨s, t, hs, ht, hc⟩ := gmArgsEqNth_ok d hd hA
  exact ⟨s, t, hs, ht, check_sound _ hc⟩

theorem gm_argsEq_ctx {Γ : Ctx} {ρ ss ts : List Tm} {Δ : Ctx} (h : Derivable Q (.argsEq Γ ρ ss ts Δ)) :
    Derivable Q (.ctx Γ) := by
  obtain ⟨d, hd⟩ := check_complete h
  exact check_sound _ (gmArgsEqCtx_ok d hd)

/-! ## Functionality -/

/-- What functionality says about a judgement in context `Δ`, for
substitutions `σ`, `τ` into `Γ`. -/
def gmCongM (Q : Pres) (Γ : Ctx) (σ τ : List Tm) : Judgement → Prop
  | .sort _ A => Derivable Q (.sortEq Γ (A.subst σ) (A.subst τ))
  | .tm _ u A => Derivable Q (.tmEq Γ (u.subst σ) (u.subst τ) (A.subst σ))
  | .args _ ρ ts Θ => Ctx.scoped ρ.length Θ = true →
      Derivable Q (.argsEq Γ (ρ.map (Tm.subst σ)) (ts.map (Tm.subst σ)) (ts.map (Tm.subst τ)) Θ)
  | _ => True

/-- **Functionality.** In a scoped presentation, if `σ` is a substitution
`Γ → Δ` and `σ = τ`, then every derivable term, sort or argument list in `Δ`
gives an equation between its instances at `σ` and at `τ`. -/
theorem gm_cong (hQ : Q.scoped = true) {Γ Δ : Ctx} {σ τ : List Tm}
    (hσ : Derivable Q (.args Γ σ σ Δ)) (he : Derivable Q (.argsEq Γ σ σ τ Δ)) {J : Judgement}
    (h : Derivable Q J) : gmJCtx J = Δ → gmCongM Q Γ σ τ J := by
  induction h with
  | @sortSym Δ' S Θ ρ hS hρ ih =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    have hlen := (Derivable.scoped hQ hρ).1
    have hD := Pres.scoped_get hQ hS
    simp only [Decl.scoped] at hD
    have h1 := ih rfl (by rw [hlen]; exact hD)
    simp only [gmCongM]
    have := Derivable.sortCong hS h1
    simpa [Srt.subst, Tm.substL_eq_map] using this
  | @var Δ' i A _ hi _ =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    simp only [gmCongM]
    obtain ⟨s, t, hs, ht, hd⟩ := gm_argsEq_nth he hi
    simpa [List.getD_eq_getElem?_getD, hs, ht] using hd
  | @op Δ' f Θ B ρ hf hρ ih =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    have hlen := (Derivable.scoped hQ hρ).1
    have hD := Pres.scoped_get hQ hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have h1 := ih rfl (by rw [hlen]; exact hD.1)
    have hB : B.scoped ρ.length = true := by rw [hlen]; exact hD.2
    simp only [gmCongM]
    rw [gm_srt_subst_subst B hB]
    simpa using Derivable.opCong hf h1
  | @conv Δ' u A B _ hAB ihu _ =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    have h1 := ihu rfl
    simp only [gmCongM] at h1 ⊢
    have h2 : Derivable Q (.sortEq Γ (A.subst σ) (B.subst σ)) :=
      gm_subst_derivable hQ (J := .sortEq Δ' A B) trivial hAB hσ
    exact .convEq h1 h2
  | @argsNil Δ' ρ _ _ =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    simp only [gmCongM]
    intro _
    simpa using Derivable.argsEqNil (σ := ρ.map (Tm.subst σ)) (gm_args_ctx hσ)
  | @argsCons Δ' ρ t ts A Θ _ _ iht ihts =>
    intro hc
    simp only [gmJCtx] at hc
    subst hc
    have h1 := iht rfl
    have h2 := ihts rfl
    simp only [gmCongM] at h1 h2 ⊢
    intro hΘ
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at hΘ
    rw [gm_srt_subst_subst A hΘ.1] at h1
    simpa using Derivable.argsEqCons h1 (h2 hΘ.2)
  | teleNil => intro _; trivial
  | teleCons => intro _; trivial
  | refl => intro _; trivial
  | symm => intro _; trivial
  | trans => intro _; trivial
  | convEq => intro _; trivial
  | opCong => intro _; trivial
  | ax => intro _; trivial
  | sortRefl => intro _; trivial
  | sortSymm => intro _; trivial
  | sortTrans => intro _; trivial
  | sortCong => intro _; trivial
  | sortAx => intro _; trivial
  | argsEqNil => intro _; trivial
  | argsEqCons => intro _; trivial

/-! ## Telescopes and prefixes of argument lists -/

/-- The `i`-th sort of a derivable telescope is a sort in the context extended
by the sorts before it. -/
theorem gm_tele_get : ∀ {Γ Θ : Ctx} {i : Nat} {A : Srt}, Derivable Q (.tele Γ Θ) → Θ[i]? = some A →
    Derivable Q (.sort (Γ ++ Θ.take i) A)
  | _, [], _, _, _, hA => by simp at hA
  | _, _ :: _, 0, _, h, hA => by
    simp at hA
    subst hA
    cases h with
    | teleCons h1 _ => simpa using h1
  | _, _ :: _, i + 1, _, h, hA => by
    simp at hA
    cases h with
    | teleCons _ h2 =>
      have := gm_tele_get h2 hA
      simpa [List.append_assoc] using this

theorem gm_args_take : ∀ {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} (i : Nat),
    Derivable Q (.args Γ σ ts Δ) → Derivable Q (.args Γ σ (ts.take i) (Δ.take i))
  | _, σ, _, _, 0, h => by simpa using Derivable.argsNil (σ := σ) (gm_args_ctx h)
  | _, σ, _, _, i + 1, h => by
    cases h with
    | argsNil hΓ => simpa using Derivable.argsNil (σ := σ) hΓ
    | argsCons h1 h2 => simpa using Derivable.argsCons h1 (gm_args_take i h2)

theorem gm_argsEq_take : ∀ {Γ : Ctx} {σ ss ts : List Tm} {Δ : Ctx} (i : Nat),
    Derivable Q (.argsEq Γ σ ss ts Δ) → Derivable Q (.argsEq Γ σ (ss.take i) (ts.take i) (Δ.take i))
  | _, σ, _, _, _, 0, h => by simpa using Derivable.argsEqNil (σ := σ) (gm_argsEq_ctx h)
  | _, σ, _, _, _, i + 1, h => by
    cases h with
    | argsEqNil hΓ => simpa using Derivable.argsEqNil (σ := σ) hΓ
    | argsEqCons h1 h2 => simpa using Derivable.argsEqCons h1 (gm_argsEq_take i h2)

/-- Change the substitution of an `args` judgement for one that instantiates
its telescope to the same sorts. -/
theorem gm_args_param : ∀ {Γ : Ctx} {σ σ' ts : List Tm} {Θ : Ctx},
    Derivable Q (.args Γ σ ts Θ) → (∀ A ∈ Θ, A.subst σ = A.subst σ') → Derivable Q (.args Γ σ' ts Θ)
  | _, _, _, _, [], h, _ => by
    cases h with
    | argsNil hΓ => exact .argsNil hΓ
  | _, _, _, _, A :: Θ, h, hs => by
    cases h with
    | argsCons h1 h2 =>
      refine .argsCons ?_ (gm_args_param h2 fun B hB => hs B (by simp [hB]))
      rw [← hs A (by simp)]
      exact h1

theorem gm_argsEq_param : ∀ {Γ : Ctx} {σ σ' ss ts : List Tm} {Θ : Ctx},
    Derivable Q (.argsEq Γ σ ss ts Θ) → (∀ A ∈ Θ, A.subst σ = A.subst σ') →
    Derivable Q (.argsEq Γ σ' ss ts Θ)
  | _, _, _, _, _, [], h, _ => by
    cases h with
    | argsEqNil hΓ => exact .argsEqNil hΓ
  | _, _, _, _, _, A :: Θ, h, hs => by
    cases h with
    | argsEqCons h1 h2 =>
      refine .argsEqCons ?_ (gm_argsEq_param h2 fun B hB => hs B (by simp [hB]))
      rw [← hs A (by simp)]
      exact h1

/-- Convert the entries of an `args` judgement along sort equations. -/
theorem gm_args_conv : ∀ {Γ : Ctx} {σ σ' ts : List Tm} {Θ : Ctx},
    Derivable Q (.args Γ σ ts Θ) → (∀ A ∈ Θ, Derivable Q (.sortEq Γ (A.subst σ) (A.subst σ'))) →
    Derivable Q (.args Γ σ' ts Θ)
  | _, _, _, _, [], h, _ => by
    cases h with
    | argsNil hΓ => exact .argsNil hΓ
  | _, _, _, _, A :: Θ, h, hs => by
    cases h with
    | argsCons h1 h2 =>
      exact .argsCons (.conv h1 (hs A (by simp))) (gm_args_conv h2 fun B hB => hs B (by simp [hB]))

end

mutual
theorem gm_subst_take {m : Nat} {σ : List Tm} : ∀ t : Tm, t.scoped m = true →
    t.subst (σ.take m) = t.subst σ
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [Tm.subst_var, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Tm.subst_op]
    rw [gm_substL_take ts h]
theorem gm_substL_take {m : Nat} {σ : List Tm} : ∀ ts : List Tm, Tm.scopedL m ts = true →
    ts.map (Tm.subst (σ.take m)) = ts.map (Tm.subst σ)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [List.map_cons, gm_subst_take t h.1, gm_substL_take ts h.2]
end

theorem gm_srt_subst_take {m : Nat} {σ : List Tm} (A : Srt) (h : A.scoped m = true) :
    A.subst (σ.take m) = A.subst σ := by
  simp only [Srt.subst, Tm.substL_eq_map]
  rw [gm_substL_take A.args h]

/-- In a scoped telescope, the sorts among the first `i` mention only the first
`i` variables. -/
theorem gm_take_scoped {Δ : Ctx} (hΔ : teleScoped 0 Δ = true) {i : Nat} {B : Srt}
    (hB : B ∈ Δ.take i) : B.scoped i = true := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hB
  have hjl := lt_of_getElem?_some hj
  have hji : j < i := by simp [List.length_take] at hjl; omega
  rw [List.getElem?_take_of_lt hji] at hj
  have := teleScoped_get hΔ hj
  exact Srt.scoped_mono (by omega) B this

/-! ## Presupposition -/

/-- What presupposition says: the two sides of an equation are terms of its
sort, the two sides of equal argument lists are argument lists. -/
def gmPreM (Q : Pres) : Judgement → Prop
  | .tmEq Γ t u A => Derivable Q (.tm Γ t A) ∧ Derivable Q (.tm Γ u A)
  | .argsEq Γ σ ss ts Δ => Derivable Q (.args Γ σ ss Δ) ∧ Derivable Q (.args Γ σ ts Δ)
  | _ => True

/-- **Presupposition for equations**, in a well-formed presentation. -/
theorem gm_presup {Q : Pres} (hQ : Q.WF) {J : Judgement} (h : Derivable Q J) : gmPreM Q J := by
  have hsc := Pres.scoped_of_WF hQ
  induction h with
  | refl ht _ =>
    simp only [gmPreM]
    exact ⟨ht, ht⟩
  | symm _ ih =>
    simp only [gmPreM] at ih ⊢
    exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 =>
    simp only [gmPreM] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | convEq _ hAB ih _ =>
    simp only [gmPreM] at ih ⊢
    exact ⟨.conv ih.1 hAB, .conv ih.2 hAB⟩
  | @ax Γ k Δ l r A σ hk hσ _ =>
    obtain ⟨_, _, hl0, hr0⟩ := hQ k _ hk
    have hl := gm_derivable_take k hl0
    have hr := gm_derivable_take k hr0
    simp only [gmPreM]
    exact ⟨gm_subst_derivable hsc (J := .tm Δ l A) trivial hl hσ,
      gm_subst_derivable hsc (J := .tm Δ r A) trivial hr hσ⟩
  | @opCong Γ f Δ B σ τ hf he ih =>
    simp only [gmPreM] at ih ⊢
    refine ⟨.op hf ih.1, ?_⟩
    obtain ⟨hctx0, hB0⟩ := hQ f _ hf
    have hctx := gm_derivable_take f hctx0
    have hB := gm_derivable_take f hB0
    have hΔsc : teleScoped 0 Δ = true := by
      have := Derivable.scoped hsc hctx
      simpa [Judgement.scoped] using this
    have hconv : ∀ A ∈ Δ, Derivable Q (.sortEq Γ (A.subst σ) (A.subst τ)) := by
      intro A hA
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hA
      have hsortA := gm_tele_get hctx hi
      simp only [List.nil_append] at hsortA
      have hAsc : A.scoped i = true := by
        have := teleScoped_get hΔsc hi
        simpa using this
      have h1 : Derivable Q (.args Γ (σ.take i) (σ.take i) (Δ.take i)) :=
        gm_args_param (gm_args_take i ih.1)
          fun C hC => (gm_srt_subst_take C (gm_take_scoped hΔsc hC)).symm
      have h2 : Derivable Q (.argsEq Γ (σ.take i) (σ.take i) (τ.take i) (Δ.take i)) :=
        gm_argsEq_param (gm_argsEq_take i he)
          fun C hC => (gm_srt_subst_take C (gm_take_scoped hΔsc hC)).symm
      have hc := gm_cong hsc h1 h2 hsortA rfl
      simp only [gmCongM] at hc
      rwa [gm_srt_subst_take A hAsc, gm_srt_subst_take A hAsc] at hc
    have hττ : Derivable Q (.args Γ τ τ Δ) := gm_args_conv ih.2 hconv
    have hBc := gm_cong hsc ih.1 he hB rfl
    simp only [gmCongM] at hBc
    exact .conv (.op hf hττ) (.sortSymm hBc)
  | argsEqNil hΓ _ =>
    simp only [gmPreM]
    exact ⟨.argsNil hΓ, .argsNil hΓ⟩
  | argsEqCons _ _ ih1 ih2 =>
    simp only [gmPreM] at ih1 ih2 ⊢
    exact ⟨.argsCons ih1.1 ih2.1, .argsCons ih1.2 ih2.2⟩
  | teleNil => trivial
  | teleCons => trivial
  | sortSym => trivial
  | var => trivial
  | op => trivial
  | conv => trivial
  | sortRefl => trivial
  | sortSymm => trivial
  | sortTrans => trivial
  | sortCong => trivial
  | sortAx => trivial
  | argsNil => trivial
  | argsCons => trivial

/-! ## Transport along every well-formed morphism -/

/-- **Derivability transports along every well-formed morphism** between
well-formed presentations, for every judgement `J` with `gmArgsOK J` (which is
`True` unless `J` is an `args` or `argsEq` judgement): no regularity is
needed. -/
theorem gm_derivable_WF {P Q : Pres} {F : GmMorph} (hP : P.WF) (hQ : Q.WF) (hF : gmWF P Q F)
    {J : Judgement} (h : Derivable P J) : gmArgsOK J → Derivable Q (gmJ F J) := by
  have hPs := Pres.scoped_of_WF hP
  have hQs := Pres.scoped_of_WF hQ
  induction h with
  | teleNil =>
    intro _
    simp only [gmJ, gmCtx, List.map_nil]
    exact .teleNil
  | teleCons _ _ ih1 ih2 =>
    intro _
    have h1 := ih1 trivial
    have h2 := ih2 trivial
    simp only [gmJ, gmCtx, List.map_append, List.map_cons, List.map_nil] at h1 h2 ⊢
    exact .teleCons h1 h2
  | @sortSym Γ S Δ σ hS hσ ih =>
    intro _
    have hlen := (Derivable.scoped hPs hσ).1
    have hD := Pres.scoped_get hPs hS
    simp only [Decl.scoped] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen]; exact hD)
    simp only [gmJ] at ih'
    have ob := hF.2 S _ hS
    have hob := Derivable.scoped hQs ob
    simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
    have sub := gm_subst_derivable hQs (J := gmObl F S (.sort Δ)) trivial ob ih'
    have hsc : (gmSortImg F S).scoped (σ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen]; exact hob
    simp only [gmJSub, gmObl] at sub
    rw [← gm_srtInst_eq_subst _ hsc] at sub
    simp only [gmJ, gmSrt]
    exact sub
  | @var Γ i A _ hi ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ, gmCtx, List.map_nil] at h1 ⊢
    exact .var h1 (by simp [List.getElem?_map, hi])
  | @op Γ f Δ B σ hf hσ ih =>
    intro _
    have hlen := (Derivable.scoped hPs hσ).1
    have hD := Pres.scoped_get hPs hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen]; exact hD.1)
    simp only [gmJ] at ih'
    have hB : B.scoped σ.length = true := by rw [hlen]; exact hD.2
    have ob := hF.2 f _ hf
    have hob := Derivable.scoped hQs ob
    simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
    have sub := gm_subst_derivable hQs (J := gmObl F f (.op Δ B)) trivial ob ih'
    have hsc : (gmOpImg F f).scoped (σ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen]; exact hob.1
    simp only [gmJSub, gmObl] at sub
    rw [← gm_inst_eq_subst _ hsc, ← gm_srt_subst F B hB] at sub
    simp only [gmJ, gmTm_op]
    exact sub
  | conv _ _ ih1 ih2 =>
    intro _
    have h1 := ih1 trivial
    have h2 := ih2 trivial
    simp only [gmJ] at h1 h2 ⊢
    exact .conv h1 h2
  | refl _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ] at h1 ⊢
    exact .refl h1
  | symm _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ] at h1 ⊢
    exact .symm h1
  | trans _ _ ih1 ih2 =>
    intro _
    have h1 := ih1 trivial
    have h2 := ih2 trivial
    simp only [gmJ] at h1 h2 ⊢
    exact .trans h1 h2
  | convEq _ _ ih1 ih2 =>
    intro _
    have h1 := ih1 trivial
    have h2 := ih2 trivial
    simp only [gmJ] at h1 h2 ⊢
    exact .convEq h1 h2
  | @opCong Γ f Δ B σ τ hf he ih =>
    intro _
    have hlen := Derivable.scoped hPs he
    have hD := Pres.scoped_get hPs hf
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen.1]; exact hD.1)
    simp only [gmJ] at ih'
    have hB : B.scoped σ.length = true := by rw [hlen.1]; exact hD.2
    have ob := hF.2 f _ hf
    have hob := Derivable.scoped hQs ob
    simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
    have hp := gm_presup hQ ih'
    simp only [gmPreM] at hp
    have hσ' := hp.1
    have cg := gm_cong hQs hσ' ih' ob rfl
    simp only [gmObl, gmCongM] at cg
    have hs1 : (gmOpImg F f).scoped (σ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen.1]; exact hob.1
    have hs2 : (gmOpImg F f).scoped (τ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen.2.1]; exact hob.1
    rw [← gm_inst_eq_subst _ hs1, ← gm_inst_eq_subst _ hs2, ← gm_srt_subst F B hB] at cg
    simp only [gmJ, gmTm_op]
    exact cg
  | @ax Γ k Δ l r A σ hk hσ ih =>
    intro _
    have hlen := (Derivable.scoped hPs hσ).1
    have hD := Pres.scoped_get hPs hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen]; exact hD.1.1.1)
    simp only [gmJ] at ih'
    have hl : l.scoped σ.length = true := by rw [hlen]; exact hD.1.1.2
    have hr : r.scoped σ.length = true := by rw [hlen]; exact hD.1.2
    have hA : A.scoped σ.length = true := by rw [hlen]; exact hD.2
    have ob := hF.2 k _ hk
    have sub := gm_subst_derivable hQs (J := gmObl F k (.ax Δ l r A)) trivial ob ih'
    simp only [gmJSub, gmObl] at sub
    rw [← gm_tm_subst F l hl, ← gm_tm_subst F r hr, ← gm_srt_subst F A hA] at sub
    simp only [gmJ]
    exact sub
  | sortRefl _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ] at h1 ⊢
    exact .sortRefl h1
  | sortSymm _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ] at h1 ⊢
    exact .sortSymm h1
  | sortTrans _ _ ih1 ih2 =>
    intro _
    have h1 := ih1 trivial
    have h2 := ih2 trivial
    simp only [gmJ] at h1 h2 ⊢
    exact .sortTrans h1 h2
  | @sortCong Γ S Δ σ τ hS he ih =>
    intro _
    have hlen := Derivable.scoped hPs he
    have hD := Pres.scoped_get hPs hS
    simp only [Decl.scoped] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen.1]; exact hD)
    simp only [gmJ] at ih'
    have ob := hF.2 S _ hS
    have hob := Derivable.scoped hQs ob
    simp only [gmObl, Judgement.scoped, gm_ctx_length] at hob
    have hp := gm_presup hQ ih'
    simp only [gmPreM] at hp
    have hσ' := hp.1
    have cg := gm_cong hQs hσ' ih' ob rfl
    simp only [gmObl, gmCongM] at cg
    have hs1 : (gmSortImg F S).scoped (σ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen.1]; exact hob
    have hs2 : (gmSortImg F S).scoped (τ.map (gmTm F)).length = true := by
      rw [List.length_map, hlen.2.1]; exact hob
    rw [← gm_srtInst_eq_subst _ hs1, ← gm_srtInst_eq_subst _ hs2] at cg
    simp only [gmJ, gmSrt]
    exact cg
  | @sortAx Γ k Δ A B σ hk hσ ih =>
    intro _
    have hlen := (Derivable.scoped hPs hσ).1
    have hD := Pres.scoped_get hPs hk
    simp only [Decl.scoped, Bool.and_eq_true] at hD
    have ih' := ih (show Ctx.scoped σ.length Δ = true by rw [hlen]; exact hD.1.1)
    simp only [gmJ] at ih'
    have hA : A.scoped σ.length = true := by rw [hlen]; exact hD.1.2
    have hB : B.scoped σ.length = true := by rw [hlen]; exact hD.2
    have ob := hF.2 k _ hk
    have sub := gm_subst_derivable hQs (J := gmObl F k (.sortAx Δ A B)) trivial ob ih'
    simp only [gmJSub, gmObl] at sub
    rw [← gm_srt_subst F A hA, ← gm_srt_subst F B hB] at sub
    simp only [gmJ]
    exact sub
  | argsNil _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ, gmCtx, List.map_nil] at h1 ⊢
    exact .argsNil h1
  | @argsCons Γ σ t ts A Δ _ _ ih1 ih2 =>
    intro hok
    simp only [gmArgsOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih1 trivial
    have h2 := ih2 hok.2
    simp only [gmJ, gm_srt_subst F A hok.1] at h1 h2
    simp only [gmJ, gmCtx, List.map_cons]
    exact .argsCons h1 h2
  | argsEqNil _ ih =>
    intro _
    have h1 := ih trivial
    simp only [gmJ, gmCtx, List.map_nil] at h1 ⊢
    exact .argsEqNil h1
  | @argsEqCons Γ σ s t ss ts A Δ _ _ ih1 ih2 =>
    intro hok
    simp only [gmArgsOK, Ctx.scoped, List.all_cons, Bool.and_eq_true] at hok
    have h1 := ih1 trivial
    have h2 := ih2 hok.2
    simp only [gmJ, gm_srt_subst F A hok.1] at h1 h2
    simp only [gmJ, gmCtx, List.map_cons]
    exact .argsEqCons h1 h2

/-- Composites of well-formed morphisms out of a presentation whose
declarations fit `F` (`P` need not be well formed), between well-formed `Q`
and `R`; no regularity. -/
theorem gmComp_WF_of_fits {P Q R : Pres} {F G : GmMorph} (hQ : Q.WF) (hR : R.WF) (hF : gmWF P Q F)
    (hG : gmWF Q R G) (hfit : gmFitsPres F P = true) : gmWF P R (gmComp G F) := by
  refine ⟨(gmShape_comp P G F).trans hF.1, ?_⟩
  intro k D hk
  rw [gm_comp_obl hfit hk]
  exact gm_derivable_WF hQ hR hG (hF.2 k D hk) (gmObl_argsOK F k D)

/-- **Composites of well-formed morphisms are well formed**, between well-formed
presentations: no regularity and no fitting hypothesis (`gmFitsPres_of_WF`). -/
theorem gmComp_WF_of_WF {P Q R : Pres} {F G : GmMorph} (hP : P.WF) (hQ : Q.WF) (hR : R.WF)
    (hF : gmWF P Q F) (hG : gmWF Q R G) : gmWF P R (gmComp G F) :=
  gmComp_WF_of_fits hQ hR hF hG (gmFitsPres_of_WF hP (Pres.scoped_of_WF hQ) hF)

end Gat
end TreeCalculus
