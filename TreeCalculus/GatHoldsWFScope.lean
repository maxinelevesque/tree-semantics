/-
# Generalized algebraic theories: completeness with presuppositions, without side conditions

`GatHoldsWF` proves completeness for the reading with presuppositions
(`Model.HoldsWF`) under scoping side conditions: the context, and the
judgement, mention only variables in scope. This module removes them. For a
well-formed presentation and **every judgement form other than sort
equations**, derivability is exactly validity (`gw_complete`):
`Derivable P J ↔ gwValid P J`; for sort equations validity is characterized
by derivability (`gw_sortEq_valid_iff'`, proved here from the
characterization of `GatHoldsWFSortEq`).

**A junk element.** A variable out of scope evaluates to the `default` of the
universe (`Model.ev`), and in the term model `default` is the term `var 0`,
which may well be typable. So the term model cannot see scope. Here every
model `M` over `V` is lifted to a model `M.gwLift` over `Option V`, whose
default `none` is a junk element: operations return `none` as soon as an
argument is `none`, and relations only ever relate `some`s. It is a model of
every scoped presentation `M` is a model of (`gwLift_isModel`), and on lifted
environments it agrees with `M` on scoped syntax (`gwLift_ev`,
`gwLift_srel`, `gwLift_envRel`). Conversely, if a term evaluates to a `some`
at a lifted environment, it is in scope (`gwLift_ev_scoped`). Since
`HoldsWF` asks every argument of a sort and every term to be related to
something at environments of the context, validity, tested on the lifted term
model at the lifted generic environment, forces scope
(`gw_scoped_of_argsOK`, `gw_tm_scoped_of_lift`, `gw_args_scoped_of_lift`).

* `Model.gwAll`, `Model.gwLift`, `Model.gwLift_rel`, `Model.gwLift_op`
* `Model.gwLift_ev`, `Model.gwLift_ev_scoped`, `Model.gwLift_srel`, `Model.gwLift_argsRel`,
  `Model.gwLift_argsRel_some`, `Model.gwLift_envRel`
* **`Model.gwLift_isModel`**      **`P.scoped → M.IsModel P → M.gwLift.IsModel P`**
* `gw_scoped_of_argsOK`, `gw_tm_scoped_of_lift`, `gw_args_scoped_of_lift`   validity forces scope
* `gw_tele_of_ctx_valid`, **`gw_ctx_iff_valid`**, **`gw_tele_iff_valid`**, **`gw_sort_iff_valid`**,
  **`gw_tm_iff_valid`**, **`gw_tmEq_iff_valid`**, `gw_args_iff_valid`, `gw_argsEq_iff_valid`
                                  **`Derivable P J ↔ gwValid P J`**, form by form
* **`gw_complete`**               **`P.WF → (J not a sort equation) → (Derivable P J ↔ gwValid P J)`**
* `gw_sortEq_valid_iff'`          `gwValid P (Γ ⊢ A = B) ↔ ⊢ A ∧ ⊢ B ∧ Γ, x : A ⊢ A = B ∧
                                  Γ, y : B ⊢ A = B` (all in `Γ`)

Not proved here. Sort equations are not complete (`gw_sortEq_incomplete`);
`gw_sortEq_valid_iff'` is the exact statement. Validity quantifies over
universes in `Type` only, as `gqValid` does; the countermodels used are the
term model and its lift, both in `Type`. Everything assumes `P.WF`.
Completeness for models in sets (`SetModel`) is not addressed.
-/
import TreeCalculus.GatHoldsWFSortEq

namespace TreeCalculus
namespace Gat

universe u

namespace Model

variable {V : Type u}

/-- All entries are `some`: the list of their contents, or `none`. -/
def gwAll : List (Option V) → Option (List V)
  | [] => some []
  | none :: _ => none
  | some x :: xs => (gwAll xs).map (x :: ·)

@[simp] theorem gwAll_map_some : ∀ xs : List V, gwAll (xs.map some) = some xs
  | [] => rfl
  | x :: xs => by simp [gwAll, gwAll_map_some xs]

theorem gwAll_eq_some : ∀ {xs : List (Option V)} {ys : List V}, gwAll xs = some ys →
    xs = ys.map some
  | [], ys, h => by
    simp only [gwAll, Option.some.injEq] at h
    subst h
    rfl
  | none :: _, _, h => by simp [gwAll] at h
  | some x :: xs, ys, h => by
    simp only [gwAll] at h
    cases hx : gwAll xs with
    | none => rw [hx] at h; simp at h
    | some zs =>
      rw [hx] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      simp [gwAll_eq_some hx]

theorem gw_map_some_inj {bs cs : List V} (h : bs.map some = cs.map some) : bs = cs := by
  have := congrArg gwAll h
  simpa using this


/-- **The lift of a model to `Option V`**, with the junk element `none`
(the `default` of `Option V`): the relations relate only `some`s, at lists of
`some`s, as `M` does; an operation is `none` as soon as an argument is. -/
def gwLift (M : Model V) : Model (Option V) where
  rel S as x y :=
    ∃ (bs : List V) (x' y' : V), as = bs.map some ∧ x = some x' ∧ y = some y' ∧ M.rel S bs x' y'
  op f as := (gwAll as).map (M.op f)

variable (M : Model V)

theorem gwLift_rel (S : Nat) (as : List (Option V)) (x y : Option V) :
    M.gwLift.rel S as x y ↔
      ∃ (bs : List V) (x' y' : V), as = bs.map some ∧ x = some x' ∧ y = some y' ∧ M.rel S bs x' y' :=
  Iff.rfl

theorem gwLift_op (f : Nat) (as : List (Option V)) : M.gwLift.op f as = (gwAll as).map (M.op f) :=
  rfl

mutual
/-- **A term with a value at a lifted environment is in scope.** -/
theorem gwLift_ev_scoped (σ : List V) : ∀ (t : Tm) (v : V), M.gwLift.ev (σ.map some) t = some v →
    t.scoped σ.length = true
  | .var i, v, h => by
    simp only [ev_var, List.getD_eq_getElem?_getD, List.getElem?_map] at h
    simp only [Tm.scoped, decide_eq_true_eq]
    rcases Nat.lt_or_ge i σ.length with hi | hi
    · exact hi
    · rw [List.getElem?_eq_none hi] at h
      cases h
  | .op f ts, v, h => by
    rw [ev_op, gwLift_op] at h
    simp only [Tm.scoped]
    cases ha : gwAll (M.gwLift.evL (σ.map some) ts) with
    | none => rw [ha] at h; cases h
    | some bs => exact gwLift_evL_scoped σ ts bs ha
/-- `gwLift_ev_scoped` on lists. -/
theorem gwLift_evL_scoped (σ : List V) : ∀ (ts : List Tm) (bs : List V),
    gwAll (M.gwLift.evL (σ.map some) ts) = some bs → Tm.scopedL σ.length ts = true
  | [], _, _ => rfl
  | t :: ts, bs, h => by
    rw [evL_cons] at h
    simp only [Tm.scopedL, Bool.and_eq_true]
    cases ht : M.gwLift.ev (σ.map some) t with
    | none => rw [ht] at h; simp [gwAll] at h
    | some v =>
      rw [ht] at h
      simp only [gwAll] at h
      cases hs : gwAll (M.gwLift.evL (σ.map some) ts) with
      | none => rw [hs] at h; cases h
      | some cs => exact ⟨gwLift_ev_scoped σ t v ht, gwLift_evL_scoped σ ts cs hs⟩
end

/-- Related lists in the lift are lists of `some`s. -/
theorem gwLift_argsRel_some {η : List (Option V)} : ∀ {Δ : Ctx} {xs ys : List (Option V)},
    M.gwLift.argsRel Δ η xs ys → ∃ (xs' ys' : List V), xs = xs'.map some ∧ ys = ys'.map some
  | [], [], [], _ => ⟨[], [], rfl, rfl⟩
  | _ :: _, x :: xs, y :: ys, h => by
    rw [argsRel_cons_cons] at h
    obtain ⟨_, x', y', _, rfl, rfl, _⟩ := h.1
    obtain ⟨xs', ys', rfl, rfl⟩ := gwLift_argsRel_some h.2
    exact ⟨x' :: xs', y' :: ys', rfl, rfl⟩
  | [], _ :: _, [], h => by simp [argsRel] at h
  | [], _ :: _, _ :: _, h => by simp [argsRel] at h
  | [], [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, [], [], h => by simp [argsRel] at h
  | _ :: _, [], _ :: _, h => by simp [argsRel] at h
  | _ :: _, _ :: _, [], h => by simp [argsRel] at h

variable [Inhabited V]

mutual
/-- On a lifted environment the lift evaluates a scoped term as `M` does. -/
theorem gwLift_ev (σ : List V) : ∀ t : Tm, t.scoped σ.length = true →
    M.gwLift.ev (σ.map some) t = some (M.ev σ t)
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    rw [ev_op, ev_op, gwLift_evL σ ts h, gwLift_op, gwAll_map_some]
    rfl
/-- `gwLift_ev` on lists. -/
theorem gwLift_evL (σ : List V) : ∀ ts : List Tm, Tm.scopedL σ.length ts = true →
    M.gwLift.evL (σ.map some) ts = (M.evL σ ts).map some
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    rw [evL_cons, evL_cons, gwLift_ev σ t h.1, gwLift_evL σ ts h.2, List.map_cons]
end

/-- The relation of a scoped sort at a lifted environment. -/
theorem gwLift_srel (σ : List V) (A : Srt) (hA : A.scoped σ.length = true) (x y : Option V) :
    M.gwLift.srel A (σ.map some) x y ↔ ∃ x' y', x = some x' ∧ y = some y' ∧ M.srel A σ x' y' := by
  unfold srel
  rw [M.gwLift_evL σ A.args hA, gwLift_rel]
  constructor
  · rintro ⟨bs, x', y', e, rfl, rfl, h⟩
    have := gw_map_some_inj e
    subst this
    exact ⟨x', y', rfl, rfl, h⟩
  · rintro ⟨x', y', rfl, rfl, h⟩
    exact ⟨_, x', y', rfl, rfl, rfl, h⟩

/-- Related lifted lists of a scoped telescope are related lists of `M`. -/
theorem gwLift_argsRel (σ : List V) : ∀ (Δ : Ctx) (xs ys : List V), Ctx.scoped σ.length Δ = true →
    (M.gwLift.argsRel Δ (σ.map some) (xs.map some) (ys.map some) ↔ M.argsRel Δ σ xs ys)
  | [], xs, ys, _ => by cases xs <;> cases ys <;> simp [argsRel]
  | A :: Δ, xs, ys, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    cases xs with
    | nil => cases ys <;> simp [argsRel]
    | cons x xs =>
      cases ys with
      | nil => simp [argsRel]
      | cons y ys =>
        rw [List.map_cons, List.map_cons, argsRel_cons_cons, argsRel_cons_cons,
          gwLift_argsRel σ Δ xs ys h.2, M.gwLift_srel σ A h.1]
        simp

/-- **Environments of the lift** of a scoped context are the lifted
environments of `M`. -/
theorem gwLift_envRel {Δ : Ctx} (hΔ : Ctx.scoped Δ.length Δ = true) (ρ ρ' : List (Option V)) :
    M.gwLift.envRel Δ ρ ρ' ↔ ∃ (σ σ' : List V), ρ = σ.map some ∧ ρ' = σ'.map some ∧ M.envRel Δ σ σ' := by
  constructor
  · intro h
    obtain ⟨σ, σ', rfl, rfl⟩ := M.gwLift_argsRel_some h
    have hl : σ.length = Δ.length := by
      have := (M.gwLift.argsRel_length h).1
      simpa using this
    exact ⟨σ, σ', rfl, rfl, (M.gwLift_argsRel σ Δ σ σ' (by rw [hl]; exact hΔ)).1 h⟩
  · rintro ⟨σ, σ', rfl, rfl, h⟩
    have hl : σ.length = Δ.length := (M.argsRel_length h).1
    exact (M.gwLift_argsRel σ Δ σ σ' (by rw [hl]; exact hΔ)).2 h

/-- **The lift of a model is a model**, of every scoped presentation. -/
theorem gwLift_isModel {P : Pres} (hP : P.scoped = true) (hM : M.IsModel P) :
    M.gwLift.IsModel P where
  symm := by
    rintro S as x y ⟨bs, x', y', e, rfl, rfl, h⟩
    exact ⟨bs, y', x', e, rfl, rfl, hM.symm _ _ _ _ h⟩
  trans := by
    rintro S as x y z ⟨bs, x', y', rfl, rfl, rfl, h1⟩ ⟨bs2, y2, z', e2, hy, rfl, h2⟩
    cases hy
    cases gw_map_some_inj e2
    exact ⟨bs, x', z', rfl, rfl, rfl, hM.trans _ _ _ _ _ h1 h2⟩
  decl := by
    intro k D hk
    have hD := Pres.scoped_get hP hk
    have hMD := hM.decl k D hk
    cases D with
    | sort Δ =>
      simp only [Decl.scoped] at hD
      intro ρ ρ' hρ x y
      obtain ⟨σ, σ', rfl, rfl, h⟩ := (M.gwLift_envRel hD ρ ρ').1 hρ
      have e := hMD σ σ' h
      constructor
      · rintro ⟨bs, x', y', hb, rfl, rfl, hr⟩
        cases gw_map_some_inj hb
        exact ⟨σ', x', y', rfl, rfl, rfl, (e x' y').1 hr⟩
      · rintro ⟨bs, x', y', hb, rfl, rfl, hr⟩
        cases gw_map_some_inj hb
        exact ⟨σ, x', y', rfl, rfl, rfl, (e x' y').2 hr⟩
    | op Δ B =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ ρ' hρ
      obtain ⟨σ, σ', rfl, rfl, h⟩ := (M.gwLift_envRel hD.1 ρ ρ').1 hρ
      have hl : σ.length = Δ.length := (M.argsRel_length h).1
      rw [M.gwLift_srel σ B (by rw [hl]; exact hD.2), gwLift_op, gwLift_op, gwAll_map_some,
        gwAll_map_some]
      exact ⟨_, _, rfl, rfl, hMD σ σ' h⟩
    | ax Δ l r A =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ hρ
      obtain ⟨σ, σ', rfl, he, h⟩ := (M.gwLift_envRel hD.1.1.1 ρ ρ).1 hρ
      cases gw_map_some_inj he
      have hl : σ.length = Δ.length := (M.argsRel_length h).1
      rw [M.gwLift_srel σ A (by rw [hl]; exact hD.2), M.gwLift_ev σ l (by rw [hl]; exact hD.1.1.2),
        M.gwLift_ev σ r (by rw [hl]; exact hD.1.2)]
      exact ⟨_, _, rfl, rfl, hMD σ h⟩
    | sortAx Δ A B =>
      simp only [Decl.scoped, Bool.and_eq_true] at hD
      intro ρ hρ x y
      obtain ⟨σ, σ', rfl, he, h⟩ := (M.gwLift_envRel hD.1.1 ρ ρ).1 hρ
      cases gw_map_some_inj he
      have hl : σ.length = Δ.length := (M.argsRel_length h).1
      rw [M.gwLift_srel σ A (by rw [hl]; exact hD.1.2), M.gwLift_srel σ B (by rw [hl]; exact hD.2)]
      constructor
      · rintro ⟨x', y', rfl, rfl, hr⟩
        exact ⟨x', y', rfl, rfl, (hMD σ h x' y').1 hr⟩
      · rintro ⟨x', y', rfl, rfl, hr⟩
        exact ⟨x', y', rfl, rfl, (hMD σ h x' y').2 hr⟩

end Model

/-! ## Validity forces scope -/

section
variable {P : Pres}

/-- The lift of the term model over a derivable context is a model. -/
theorem gw_liftq_isModel (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) :
    (gqModel P Γ).gwLift.IsModel P :=
  (gqModel P Γ).gwLift_isModel (Pres.scoped_of_WF hP) (gqModel_isModel hP hΓ)

/-- The lifted generic environment is an environment of `Γ` in the lifted
term model. -/
theorem gw_liftq_gen_env (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) :
    (gqModel P Γ).gwLift.envRel Γ ((gmIds Γ.length).map some) ((gmIds Γ.length).map some) := by
  have hΓsc : Ctx.scoped Γ.length Γ = true :=
    teleScoped_ctx (Derivable.scoped (Pres.scoped_of_WF hP) hΓ)
  exact ((gqModel P Γ).gwLift_envRel hΓsc _ _).2 ⟨_, _, rfl, rfl, gqGen_env hP hΓ⟩

/-- A sort well formed in the lifted term model over a derivable context is in
scope. -/
theorem gw_scoped_of_argsOK (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) {A : Srt}
    (H : (gqModel P Γ).gwLift.gwArgsOK P Γ A) : A.scoped Γ.length = true := by
  obtain ⟨Δ, _, hm⟩ := H
  have h1 := hm _ _ (gw_liftq_gen_env hP hΓ)
  obtain ⟨xs, _, e, _⟩ := (gqModel P Γ).gwLift_argsRel_some h1
  have hs := (gqModel P Γ).gwLift_evL_scoped (gmIds Γ.length) A.args xs
    (by rw [e]; exact Model.gwAll_map_some xs)
  rw [gm_ids_length] at hs
  exact hs

/-- A term of a scoped sort in the lifted term model over a derivable context
is in scope. -/
theorem gw_tm_scoped_of_lift (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) {t : Tm} {A : Srt}
    (hA : A.scoped Γ.length = true) (H : (gqModel P Γ).gwLift.Holds (.tm Γ t A)) :
    t.scoped Γ.length = true := by
  have h1 := H _ _ (gw_liftq_gen_env hP hΓ)
  rw [(gqModel P Γ).gwLift_srel (gmIds Γ.length) A (by rw [gm_ids_length]; exact hA)] at h1
  obtain ⟨x', _, hx, _, _⟩ := h1
  have hs := (gqModel P Γ).gwLift_ev_scoped (gmIds Γ.length) t x' hx
  rw [gm_ids_length] at hs
  exact hs

/-- Argument lists in the lifted term model over a derivable context are in
scope and of the right length. -/
theorem gw_args_scoped_of_lift (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) {σ ts : List Tm}
    {Δ : Ctx} (H : (gqModel P Γ).gwLift.Holds (.args Γ σ ts Δ)) :
    (Judgement.args Γ σ ts Δ).scoped := by
  have h1 := H _ _ (gw_liftq_gen_env hP hΓ)
  have hlen := ((gqModel P Γ).gwLift.argsRel_length h1).1
  obtain ⟨xs, _, e, _⟩ := (gqModel P Γ).gwLift_argsRel_some h1
  have hs := (gqModel P Γ).gwLift_evL_scoped (gmIds Γ.length) ts xs
    (by rw [e]; exact Model.gwAll_map_some xs)
  rw [gm_ids_length] at hs
  refine ⟨?_, hs⟩
  simpa using hlen

/-! ## Completeness without side conditions -/

/-- **Completeness for telescopes over a derivable context**, with no
scoping condition. -/
theorem gw_tele_of_ctx_valid (hP : P.WF) : ∀ {Γ Δ : Ctx}, Derivable P (.ctx Γ) →
    gwValid P (.tele Γ Δ) → Derivable P (.tele Γ Δ)
  | _, [], _, _ => .teleNil
  | Γ, A :: Δ, hΓ, H => by
    have hAsc : A.scoped Γ.length = true := gw_scoped_of_argsOK hP hΓ
      (Model.gw_holdsWF_tele_cons.1 (H (Option Tm) _ (gw_liftq_isModel hP hΓ))).1.2.1
    have hA : Derivable P (.sort Γ A) := gw_sort_of_ctx hP hΓ hAsc
      (Model.gw_holdsWF_tele_cons.1 (H Tm _ (gqModel_isModel hP hΓ))).1.2.1
    have hΓA : Derivable P (.ctx (Γ ++ [A])) := gw_tele_snoc hΓ (by simpa using hA)
    have H2 : gwValid P (.tele (Γ ++ [A]) Δ) := by
      intro V _ M hM
      exact (Model.gw_holdsWF_tele_cons.1 (H V M hM)).2
    exact .teleCons hA (gw_tele_of_ctx_valid hP hΓA H2)

/-- **Contexts: derivable iff valid.** -/
theorem gw_ctx_iff_valid (hP : P.WF) {Γ : Ctx} : Derivable P (.ctx Γ) ↔ gwValid P (.ctx Γ) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    exact gw_tele_of_ctx_valid hP .teleNil H

/-- A context well formed in every model is derivable. -/
theorem gw_ctx_of_valid' (hP : P.WF) {Γ : Ctx}
    (H : ∀ (V : Type) [Inhabited V] (M : Model V), M.IsModel P → M.gwCtx P Γ) :
    Derivable P (.ctx Γ) := by
  refine (gw_ctx_iff_valid hP).2 ?_
  intro V _ M hM
  exact Model.gw_holdsWF_ctx.2 (H V M hM)

/-- **Telescopes: derivable iff valid.** -/
theorem gw_tele_iff_valid (hP : P.WF) {Γ Δ : Ctx} :
    Derivable P (.tele Γ Δ) ↔ gwValid P (.tele Γ Δ) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    cases Δ with
    | nil => exact .teleNil
    | cons A Δ =>
      have hΓ : Derivable P (.ctx Γ) := by
        refine gw_ctx_of_valid' hP ?_
        intro V _ M hM
        exact (Model.gw_holdsWF_tele_cons.1 (H V M hM)).1.1
      exact gw_tele_of_ctx_valid hP hΓ H

/-- **Sort judgements: derivable iff valid.** -/
theorem gw_sort_iff_valid (hP : P.WF) {Γ : Ctx} {A : Srt} :
    Derivable P (.sort Γ A) ↔ gwValid P (.sort Γ A) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid' hP ?_
      intro V _ M hM
      exact (H V M hM).1
    have hAsc := gw_scoped_of_argsOK hP hΓ (H (Option Tm) _ (gw_liftq_isModel hP hΓ)).2.1
    exact gw_sort_of_ctx hP hΓ hAsc (H Tm _ (gqModel_isModel hP hΓ)).2.1

/-- **Typing: derivable iff valid.** -/
theorem gw_tm_iff_valid (hP : P.WF) {Γ : Ctx} {t : Tm} {A : Srt} :
    Derivable P (.tm Γ t A) ↔ gwValid P (.tm Γ t A) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    have hA : Derivable P (.sort Γ A) := by
      refine (gw_sort_iff_valid hP).2 ?_
      intro V _ M hM
      exact (H V M hM).1
    have hΓ : Derivable P (.ctx Γ) := ggCtxOf hA
    have hAsc : A.scoped Γ.length = true := Derivable.scoped (Pres.scoped_of_WF hP) hA
    have htsc := gw_tm_scoped_of_lift hP hΓ hAsc (H (Option Tm) _ (gw_liftq_isModel hP hΓ)).2
    exact gq_complete_tm hP hΓ htsc hAsc (H Tm _ (gqModel_isModel hP hΓ)).2

/-- **Equations: derivable iff valid.** -/
theorem gw_tmEq_iff_valid (hP : P.WF) {Γ : Ctx} {t u : Tm} {A : Srt} :
    Derivable P (.tmEq Γ t u A) ↔ gwValid P (.tmEq Γ t u A) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    have hA : Derivable P (.sort Γ A) := by
      refine (gw_sort_iff_valid hP).2 ?_
      intro V _ M hM
      exact (H V M hM).1
    have hΓ : Derivable P (.ctx Γ) := ggCtxOf hA
    have hAsc : A.scoped Γ.length = true := Derivable.scoped (Pres.scoped_of_WF hP) hA
    have HL := H (Option Tm) _ (gw_liftq_isModel hP hΓ)
    have htsc := gw_tm_scoped_of_lift hP hΓ hAsc HL.2.1
    have husc := gw_tm_scoped_of_lift hP hΓ hAsc HL.2.2.1
    exact gq_complete_tmEq hP hΓ htsc husc hAsc (H Tm _ (gqModel_isModel hP hΓ)).2.2.2

/-- The instantiated entries of a valid argument judgement are in scope. -/
theorem gw_inst_scoped_of_valid (hP : P.WF) {Γ : Ctx} (hΓ : Derivable P (.ctx Γ)) {σ : List Tm}
    {Δ : Ctx} (H : ∀ A ∈ Δ, (gqModel P Γ).gwLift.gwSortCore P Γ (A.subst σ)) :
    ∀ A ∈ Δ, (A.subst σ).scoped Γ.length = true :=
  fun A hA => gw_scoped_of_argsOK hP hΓ (H A hA).1

/-- **Argument lists: derivable iff valid.** -/
theorem gw_args_iff_valid (hP : P.WF) {Γ : Ctx} {σ ts : List Tm} {Δ : Ctx} :
    Derivable P (.args Γ σ ts Δ) ↔ gwValid P (.args Γ σ ts Δ) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid' hP ?_
      intro V _ M hM
      exact (H V M hM).1
    have HL := H (Option Tm) _ (gw_liftq_isModel hP hΓ)
    exact (gw_args_iff hP).2 ⟨gw_ctx_scoped_of hP hΓ, gw_args_scoped_of_lift hP hΓ HL.2.2,
      gw_inst_scoped_of_valid hP hΓ HL.2.1, H⟩

/-- **Equal argument lists: derivable iff valid.** -/
theorem gw_argsEq_iff_valid (hP : P.WF) {Γ : Ctx} {σ ss ts : List Tm} {Δ : Ctx} :
    Derivable P (.argsEq Γ σ ss ts Δ) ↔ gwValid P (.argsEq Γ σ ss ts Δ) := by
  constructor
  · intro h V _ M hM
    exact Model.gw_sound hP hM h
  · intro H
    have hΓ : Derivable P (.ctx Γ) := by
      refine gw_ctx_of_valid' hP ?_
      intro V _ M hM
      exact (H V M hM).1
    have HL := H (Option Tm) _ (gw_liftq_isModel hP hΓ)
    have hs := gw_args_scoped_of_lift hP hΓ HL.2.2.1
    have ht := gw_args_scoped_of_lift hP hΓ HL.2.2.2.1
    exact (gw_argsEq_iff hP).2 ⟨gw_ctx_scoped_of hP hΓ, ⟨hs.1, ht.1, hs.2, ht.2⟩,
      gw_inst_scoped_of_valid hP hΓ HL.2.1, H⟩

/-- **Completeness and soundness with presuppositions.** In a well-formed
presentation, every judgement that is not a sort equation is derivable iff it
holds with its presuppositions in every model. -/
theorem gw_complete (hP : P.WF) {J : Judgement} (hJ : ∀ Γ A B, J ≠ .sortEq Γ A B) :
    Derivable P J ↔ gwValid P J := by
  cases J with
  | tele => exact gw_tele_iff_valid hP
  | sort => exact gw_sort_iff_valid hP
  | tm => exact gw_tm_iff_valid hP
  | tmEq => exact gw_tmEq_iff_valid hP
  | sortEq Γ A B => exact absurd rfl (hJ Γ A B)
  | args => exact gw_args_iff_valid hP
  | argsEq => exact gw_argsEq_iff_valid hP

/-- **Validity of sort equations**, for well-formed `P`, without derivability
or scoping hypotheses on the sorts: `Γ ⊢ A = B` is valid
iff `Γ ⊢ A`, `Γ ⊢ B`, `Γ, x : A ⊢ A = B` and `Γ, y : B ⊢ A = B` are
derivable. -/
theorem gw_sortEq_valid_iff' (hP : P.WF) {Γ : Ctx} {A B : Srt} :
    gwValid P (.sortEq Γ A B) ↔
      Derivable P (.sort Γ A) ∧ Derivable P (.sort Γ B) ∧
        Derivable P (.sortEq (Γ ++ [A]) A B) ∧ Derivable P (.sortEq (Γ ++ [B]) A B) := by
  constructor
  · intro H
    have hA : Derivable P (.sort Γ A) := by
      refine (gw_sort_iff_valid hP).2 ?_
      intro V _ M hM
      exact (H V M hM).1
    have hB : Derivable P (.sort Γ B) := by
      refine (gw_sort_iff_valid hP).2 ?_
      intro V _ M hM
      exact (H V M hM).2.1
    exact ⟨hA, hB, (gw_sortEq_valid_iff hP hA hB).1 H⟩
  · rintro ⟨hA, hB, h⟩
    exact (gw_sortEq_valid_iff hP hA hB).2 h

end

end Gat
end TreeCalculus
