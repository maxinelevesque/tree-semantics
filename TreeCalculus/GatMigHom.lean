/-
# Generalized algebraic theories: homomorphisms of models, and Δ_F on them

`GatMorphModel` restricts a model of `Q` along a morphism `F : P → Q`
(`gmModel F`, the object part of the restriction functor Δ_F of functorial
data migration). This module adds the arrows: homomorphisms of models, their
identities and composites, and the action of Δ_F on them.

**Homomorphisms.** All carriers of a `Model V` lie in the one type `V`, so a
homomorphism `M → N` from a model over `V` to a model over `W` is here one
function `h : V → W` (`ggIsHom P M N h`) such that
* for every sort symbol `S` with argument context `Δ`, at every environment
  `ρ` of `Δ` in `M`, `h` sends elements related by `S(ρ)` in `M` to elements
  related by `S(h ρ)` in `N`;
* for every operation symbol `f : Δ → B`, at every environment `ρ` of `Δ` in
  `M`, `h (f_M ρ)` and `f_N (h ρ)` are equal elements of `B(h ρ)` in `N`.
These are the usual conditions on the generators. The **fundamental lemma**
says that they propagate to everything derivable, in a well-formed
presentation: `h` maps environments of every derivable context to
environments (`ggHom_ctx`), elements of every derivable sort to elements
(`ggHom_sort`), and commutes, up to the equality of `N`, with the value of
every term that has a typing derivation (`ggHom_tm`). The proof is an
induction on derivations, with the target environment generalized to any
environment of `N` equal to `h ρ` (`ggStrong`, `ggFund`), which removes all
reasoning about telescopes except one step for contexts (`ggPresEnv_snoc`).

**The category of models.** The identity function is a homomorphism
(`ggIsHom_id`), and composites of homomorphisms are homomorphisms
(`ggIsHom_comp`; this is where the fundamental lemma is needed: the second
homomorphism must be applied at the image of an environment).

**Δ_F on homomorphisms** (`ggIsHom_gm`). For a well-formed `Q`, a well-formed
morphism `F : P → Q` and models `M`, `N` of `Q`, every homomorphism `M → N`
of models of `Q` is a homomorphism `F^* M → F^* N` of models of `P`. The
restricted models keep the universes `V` and `W`, so Δ_F acts on underlying
functions as the identity (`ggDeltaHom`); it therefore preserves identities
and composites by definition (`ggDeltaHom_id`, `ggDeltaHom_comp`). What is
proved is that it sends homomorphisms to homomorphisms: the conditions of a
symbol of `P` are the fundamental lemma in `Q` applied to the symbol's image,
whose obligation is derivable.

**Models in sets.** A homomorphism of models in sets (`ggSetIsHom`) maps
elements of each sort to elements of the sort at the image arguments and
commutes with every operation on the nose. For a well-formed presentation it
is exactly a homomorphism of the associated models with equality relations
(`ggSetIsHom_iff`), so all of the above applies; in particular `h` commutes
with the value of every typed term (`ggSetHom_ev`) and Δ_F sends
homomorphisms in sets to homomorphisms in sets (`ggSetIsHom_gm`).

* `ggEv_append`, `ggSrel_append`, `ggArgsRel_append_env`, `ggArgsRel_snoc`, `ggTeleScoped_snoc`
                                  environments: scope and appending one entry
* **`ggIsHom`**                   homomorphisms of models with partial equivalence relations
* `ggStrong`, `ggPresEnv`, `ggFundM`, **`ggFund`**   the fundamental lemma, by induction on derivations
* `ggCtxOf`                       every non-telescope judgement presupposes its context
* `ggHom_strong`, `ggHom_of_strong`, `ggHom_iff_strong`   the two forms of the conditions agree on
                                  well-formed presentations
* **`ggHom_ctx`**, **`ggHom_sort`**, **`ggHom_tm`**
                                  **`Γ ⊢ t : A` derivable, `ρ ∈ ⟦Γ⟧_M` ⟹ `h ⟦t⟧ρ = ⟦t⟧(h ρ)` in `⟦A⟧(h ρ)` of `N`**
* **`ggIsHom_id`**, **`ggIsHom_comp`**   identities and composites
* **`ggIsHom_gm`**                **`ggIsHom Q M N h → ggIsHom P (F^* M) (F^* N) h`** (Δ_F on arrows)
* `ggDeltaHom`, `ggDeltaHom_id`, `ggDeltaHom_comp`   Δ_F on underlying functions is the identity,
                                  so it preserves identities and composites by definition
* `ggSetIsHom`, `ggSet_strong`, **`ggSetIsHom_iff`**, `ggSetHom_ev`, **`ggSetIsHom_gm`**
                                  the same for models in sets

Not proved here. Homomorphisms are single functions on the universe, not
families of functions indexed by sorts: when two sorts of a model share an
element, a homomorphism must treat it the same way in both. For models whose
sorts are disjoint subsets of the universe (as in the examples) the two
notions agree up to the values of a homomorphism outside every sort (which a
single function must still choose, and which make otherwise equal
homomorphisms distinct functions); that is not formalized. Homomorphisms are compared as
functions, not up to the equality of the target on elements. The category of
models is not packaged as a category (no `Category` structure: the library
does not import Mathlib), and functoriality of Δ in `F` (Δ_{G∘F} = Δ_F Δ_G on
arrows) is not stated. The adjoints of Δ_F are in `GatMigSigma` (Σ_F for one
class of extensions); Π_F is not constructed.
-/
import TreeCalculus.GatMorphExt

namespace TreeCalculus
namespace Gat

universe u v w

/-! ## Environments: scope and appending -/

theorem ggGetD_append {α : Type _} (l l' : List α) (d : α) {i : Nat} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- A list of length `n + 1` is a list of length `n` and one more entry. -/
theorem ggSnoc_of_length {α : Type _} : ∀ (l : List α) (n : Nat), l.length = n + 1 →
    ∃ l0 x, l = l0 ++ [x] ∧ l0.length = n
  | [], _, h => by simp only [List.length_nil] at h; omega
  | [x], 0, _ => ⟨[], x, rfl, rfl⟩
  | [_], _ + 1, h => by simp only [List.length_singleton] at h; omega
  | _ :: _ :: _, 0, h => by simp only [List.length_cons] at h; omega
  | a :: b :: l, n + 1, h => by
    obtain ⟨l0, x, e, hl⟩ := ggSnoc_of_length (b :: l) n (by simp only [List.length_cons] at h ⊢; omega)
    exact ⟨a :: l0, x, by rw [e]; rfl, by simp [hl]⟩

theorem ggTeleScoped_snoc (A : Srt) : ∀ (n : Nat) (Γ : Ctx),
    teleScoped n (Γ ++ [A]) = (teleScoped n Γ && A.scoped (n + Γ.length))
  | n, [] => by simp [teleScoped]
  | n, B :: Γ => by
    simp only [List.cons_append, teleScoped, List.length_cons]
    rw [ggTeleScoped_snoc A (n + 1) Γ, Bool.and_assoc,
      show n + 1 + Γ.length = n + (Γ.length + 1) by omega]

section
variable {V : Type u} [Inhabited V]

mutual
/-- A term in scope of `η` has the same value in every extension of `η`. -/
theorem ggEv_append (M : Model V) (η ε : List V) : ∀ t : Tm, t.scoped η.length = true →
    M.ev (η ++ ε) t = M.ev η t
  | .var i, h => by
    simp only [Tm.scoped, decide_eq_true_eq] at h
    simp only [Model.ev_var]
    exact ggGetD_append η ε default h
  | .op f ts, h => by
    simp only [Tm.scoped] at h
    simp only [Model.ev_op]
    rw [ggEvL_append M η ε ts h]
theorem ggEvL_append (M : Model V) (η ε : List V) : ∀ ts : List Tm,
    Tm.scopedL η.length ts = true → M.evL (η ++ ε) ts = M.evL η ts
  | [], _ => by simp
  | t :: ts, h => by
    simp only [Tm.scopedL, Bool.and_eq_true] at h
    simp only [Model.evL_cons]
    rw [ggEv_append M η ε t h.1, ggEvL_append M η ε ts h.2]
end

theorem ggSrel_append (M : Model V) (η ε : List V) (A : Srt) (h : A.scoped η.length = true) :
    M.srel A (η ++ ε) = M.srel A η := by
  simp only [Model.srel]
  rw [ggEvL_append M η ε A.args h]

theorem ggArgsRel_append_env (M : Model V) (η ε : List V) : ∀ (Γ : Ctx) (xs ys : List V),
    Ctx.scoped η.length Γ = true → (M.argsRel Γ (η ++ ε) xs ys ↔ M.argsRel Γ η xs ys)
  | [], xs, ys, _ => by cases xs <;> cases ys <;> simp [Model.argsRel]
  | A :: Γ, xs, ys, h => by
    simp only [Ctx.scoped, List.all_cons, Bool.and_eq_true] at h
    cases xs with
    | nil => cases ys <;> simp [Model.argsRel]
    | cons x xs =>
      cases ys with
      | nil => simp [Model.argsRel]
      | cons y ys =>
        simp only [Model.argsRel_cons_cons]
        rw [ggSrel_append M η ε A h.1, ggArgsRel_append_env M η ε Γ xs ys h.2]

theorem ggArgsRel_snoc (M : Model V) (η : List V) (A : Srt) (x y : V) :
    ∀ (Γ : Ctx) (xs ys : List V), xs.length = Γ.length → ys.length = Γ.length →
    (M.argsRel (Γ ++ [A]) η (xs ++ [x]) (ys ++ [y]) ↔ M.argsRel Γ η xs ys ∧ M.srel A η x y)
  | [], [], [], _, _ => by simp
  | [], _ :: _, _, hx, _ => by simp at hx
  | [], [], _ :: _, _, hy => by simp at hy
  | _ :: _, [], _, hx, _ => by simp at hx
  | _ :: _, _ :: _, [], _, hy => by simp at hy
  | B :: Γ, a :: xs, b :: ys, hx, hy => by
    simp only [List.cons_append, Model.argsRel_cons_cons]
    rw [ggArgsRel_snoc M η A x y Γ xs ys (by simpa using hx) (by simpa using hy)]
    exact and_assoc.symm

end

/-! ## Homomorphisms -/

section
variable {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]

/-- **A homomorphism of models** of `P`, from `M` over `V` to `N` over `W`: a
function `h : V → W` that maps related elements of every sort symbol to related
elements at the image arguments, and commutes with every operation symbol up to
the equality of `N`, at every environment of the symbol's context in `M`. -/
structure ggIsHom (P : Pres) (M : Model V) (N : Model W) (h : V → W) : Prop where
  sort : ∀ (S : Nat) (Δ : Ctx), P[S]? = some (.sort Δ) → ∀ ρ, M.envRel Δ ρ ρ →
    ∀ x y, M.rel S ρ x y → N.rel S (ρ.map h) (h x) (h y)
  op : ∀ (f : Nat) (Δ : Ctx) (B : Srt), P[f]? = some (.op Δ B) → ∀ ρ, M.envRel Δ ρ ρ →
    N.srel B (ρ.map h) (h (M.op f ρ)) (N.op f (ρ.map h))

/-- The conditions of a homomorphism with the target environment generalized
to any environment of `N` equal to the image: the form the induction on
derivations needs. For well-formed presentations it is equivalent to
`ggIsHom` (`ggHom_iff_strong`). -/
structure ggStrong (P : Pres) (M : Model V) (N : Model W) (h : V → W) : Prop where
  sort : ∀ (S : Nat) (Δ : Ctx), P[S]? = some (.sort Δ) → ∀ ρ, M.envRel Δ ρ ρ →
    ∀ ρ', N.envRel Δ ρ' (ρ.map h) → ∀ x y, M.rel S ρ x y → N.rel S ρ' (h x) (h y)
  op : ∀ (f : Nat) (Δ : Ctx) (B : Srt), P[f]? = some (.op Δ B) → ∀ ρ, M.envRel Δ ρ ρ →
    ∀ ρ', N.envRel Δ ρ' (ρ.map h) → N.srel B ρ' (N.op f ρ') (h (M.op f ρ))

/-- `h` maps environments of `Γ` in `M` to environments of `Γ` in `N`. -/
def ggPresEnv (M : Model V) (N : Model W) (h : V → W) (Γ : Ctx) : Prop :=
  ∀ ρ, M.envRel Γ ρ ρ → N.envRel Γ (ρ.map h) (ρ.map h)

/-- What the fundamental lemma says about each judgement. -/
def ggFundM (M : Model V) (N : Model W) (h : V → W) : Judgement → Prop
  | .tele Γ Δ => teleScoped 0 Γ = true → ggPresEnv M N h Γ → ggPresEnv M N h (Γ ++ Δ)
  | .sort Γ A => ∀ ρ, M.envRel Γ ρ ρ → ∀ ρ', N.envRel Γ ρ' (ρ.map h) →
      ∀ x y, M.srel A ρ x y → N.srel A ρ' (h x) (h y)
  | .tm Γ t A => ∀ ρ, M.envRel Γ ρ ρ → ∀ ρ', N.envRel Γ ρ' (ρ.map h) →
      N.srel A ρ' (N.ev ρ' t) (h (M.ev ρ t))
  | .tmEq _ _ _ _ => True
  | .sortEq _ _ _ => True
  | .args Γ σ ts Δ => ∀ ρ, M.envRel Γ ρ ρ → ∀ ρ', N.envRel Γ ρ' (ρ.map h) →
      N.argsRel (Δ.map (Srt.subst σ)) ρ' (N.evL ρ' ts) ((M.evL ρ ts).map h)
  | .argsEq _ _ _ _ _ => True

theorem ggPresEnv_nil (M : Model V) (N : Model W) (h : V → W) : ggPresEnv M N h [] := by
  intro ρ hρ
  cases ρ with
  | nil => simp [Model.envRel]
  | cons a ρ => simp [Model.envRel, Model.argsRel] at hρ

/-- The one step about telescopes: extending a context by a sort that `h`
preserves. -/
theorem ggPresEnv_snoc (M : Model V) (N : Model W) (h : V → W) {Γ : Ctx} {A : Srt}
    (hΓ : Ctx.scoped Γ.length Γ = true) (hA : A.scoped Γ.length = true)
    (hPΓ : ggPresEnv M N h Γ)
    (hs : ∀ ρ, M.envRel Γ ρ ρ → ∀ ρ', N.envRel Γ ρ' (ρ.map h) → ∀ x y, M.srel A ρ x y →
      N.srel A ρ' (h x) (h y)) :
    ggPresEnv M N h (Γ ++ [A]) := by
  intro ρ hρ
  have hl := (M.argsRel_length hρ).1
  rw [List.length_append, List.length_singleton] at hl
  obtain ⟨ρ0, x, rfl, hl0⟩ := ggSnoc_of_length ρ Γ.length hl
  unfold Model.envRel at hρ ⊢
  rw [ggArgsRel_snoc M _ A x x Γ ρ0 ρ0 hl0 hl0] at hρ
  have hΓ0 : Ctx.scoped ρ0.length Γ = true := by rw [hl0]; exact hΓ
  have hA0 : A.scoped ρ0.length = true := by rw [hl0]; exact hA
  rw [ggArgsRel_append_env M ρ0 [x] Γ ρ0 ρ0 hΓ0, ggSrel_append M ρ0 [x] A hA0] at hρ
  have h1 := hPΓ ρ0 hρ.1
  have h2 := hs ρ0 hρ.1 (ρ0.map h) h1 x x hρ.2
  have hl1 : (ρ0.map h).length = Γ.length := by rw [List.length_map, hl0]
  have hΓ1 : Ctx.scoped (ρ0.map h).length Γ = true := by rw [hl1]; exact hΓ
  have hA1 : A.scoped (ρ0.map h).length = true := by rw [hl1]; exact hA
  rw [List.map_append, List.map_cons, List.map_nil, ggArgsRel_snoc N _ A (h x) (h x) Γ _ _ hl1 hl1,
    ggArgsRel_append_env N (ρ0.map h) [h x] Γ _ _ hΓ1, ggSrel_append N (ρ0.map h) [h x] A hA1]
  exact ⟨h1, h2⟩

/-- **The fundamental lemma**, in its generalized form: for a homomorphism in
the sense of `ggStrong` between models of a scoped presentation, every
derivable judgement satisfies `ggFundM`. -/
theorem ggFund {P : Pres} {M : Model V} {N : Model W} {h : V → W} (hP : P.scoped = true)
    (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggStrong P M N h) {J : Judgement}
    (hd : Derivable P J) : ggFundM M N h J := by
  induction hd with
  | teleNil =>
    simp only [ggFundM]
    intro _ hΓ
    simpa using hΓ
  | @teleCons Γ A Δ d1 _ ih1 ih2 =>
    simp only [ggFundM] at ih1 ih2 ⊢
    intro hsc hΓ
    have hA : A.scoped Γ.length = true := Derivable.scoped hP d1
    have hsc' : teleScoped 0 (Γ ++ [A]) = true := by
      rw [ggTeleScoped_snoc]; simp [hsc, hA]
    have h1 := ggPresEnv_snoc M N h (teleScoped_ctx hsc) hA hΓ ih1
    have h2 := ih2 hsc' h1
    simpa using h2
  | @sortSym Γ S Δ σ hS d ih =>
    simp only [ggFundM] at ih ⊢
    intro ρ hρ ρ' hρ' x y hxy
    have hsc := Derivable.scoped hP d
    simp only [Judgement.scoped] at hsc
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hP hS
      simp only [Decl.scoped] at this
      rw [hsc.1]; exact this
    have hMa := Model.sound hP hM d
    simp only [Model.Holds] at hMa
    have h0 := hMa ρ ρ hρ
    rw [M.argsRel_subst ρ σ Δ _ _ hD] at h0
    have h1 := ih ρ hρ ρ' hρ'
    rw [N.argsRel_subst ρ' σ Δ _ _ hD] at h1
    exact hh.sort S Δ hS (M.evL ρ σ) h0 (N.evL ρ' σ) h1 x y hxy
  | @var Γ i A _ hi _ =>
    simp only [ggFundM]
    intro ρ hρ ρ' hρ'
    have hlt : i < ρ.length := by
      rw [(M.argsRel_length hρ).1]; exact lt_of_getElem?_some hi
    have e := N.argsRel_get hρ' hi
    rw [gm_getD_map h ρ i hlt default default] at e
    simp only [Model.ev_var]
    exact e
  | @op Γ f Δ B σ hf d ih =>
    simp only [ggFundM] at ih ⊢
    intro ρ hρ ρ' hρ'
    have hsc := Derivable.scoped hP d
    simp only [Judgement.scoped] at hsc
    have hDs := Pres.scoped_get hP hf
    simp only [Decl.scoped, Bool.and_eq_true] at hDs
    rw [← hsc.1] at hDs
    have hMa := Model.sound hP hM d
    simp only [Model.Holds] at hMa
    have h0 := hMa ρ ρ hρ
    rw [M.argsRel_subst ρ σ Δ _ _ hDs.1] at h0
    have h1 := ih ρ hρ ρ' hρ'
    rw [N.argsRel_subst ρ' σ Δ _ _ hDs.1] at h1
    have h2 := hh.op f Δ B hf (M.evL ρ σ) h0 (N.evL ρ' σ) h1
    rw [N.srel_subst ρ' σ B hDs.2]
    simp only [Model.ev_op]
    exact h2
  | conv _ d2 ih1 _ =>
    simp only [ggFundM] at ih1 ⊢
    intro ρ hρ ρ' hρ'
    have hN2 := Model.sound hP hN d2
    simp only [Model.Holds] at hN2
    exact (hN2 ρ' (Model.argsRel_left hN hρ') _ _).1 (ih1 ρ hρ ρ' hρ')
  | refl => exact trivial
  | symm => exact trivial
  | trans => exact trivial
  | convEq => exact trivial
  | opCong => exact trivial
  | ax => exact trivial
  | sortRefl => exact trivial
  | sortSymm => exact trivial
  | sortTrans => exact trivial
  | sortCong => exact trivial
  | sortAx => exact trivial
  | argsNil =>
    simp only [ggFundM]
    intro ρ _ ρ' _
    simp
  | argsCons _ _ ih1 ih2 =>
    simp only [ggFundM] at ih1 ih2 ⊢
    intro ρ hρ ρ' hρ'
    simp only [List.map_cons, Model.evL_cons, Model.argsRel_cons_cons]
    exact ⟨ih1 ρ hρ ρ' hρ', ih2 ρ hρ ρ' hρ'⟩
  | argsEqNil => exact trivial
  | argsEqCons => exact trivial

/-- The fundamental lemma for contexts: `h` maps environments of a derivable
context to environments. -/
theorem ggPresEnv_of_ctx {P : Pres} {M : Model V} {N : Model W} {h : V → W}
    (hP : P.scoped = true) (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggStrong P M N h)
    {Γ : Ctx} (hc : Derivable P (.tele [] Γ)) : ggPresEnv M N h Γ := by
  have H := ggFund hP hM hN hh hc
  simp only [ggFundM] at H
  simpa using H rfl (ggPresEnv_nil M N h)

end

/-! ## Every judgement presupposes its context -/

/-- The context of a judgement other than a telescope is derivable. -/
def ggCtxM (P : Pres) : Judgement → Prop
  | .tele _ _ => True
  | .sort Γ _ => Derivable P (.ctx Γ)
  | .tm Γ _ _ => Derivable P (.ctx Γ)
  | .tmEq Γ _ _ _ => Derivable P (.ctx Γ)
  | .sortEq Γ _ _ => Derivable P (.ctx Γ)
  | .args Γ _ _ _ => Derivable P (.ctx Γ)
  | .argsEq Γ _ _ _ _ => Derivable P (.ctx Γ)

/-- **Presupposition of the context**: a derivable judgement other than a
telescope has a derivable context. -/
theorem ggCtxOf {P : Pres} {J : Judgement} (hd : Derivable P J) : ggCtxM P J := by
  induction hd with
  | teleNil => exact trivial
  | teleCons => exact trivial
  | sortSym _ _ ih => exact ih
  | var hc _ _ => exact hc
  | op _ _ ih => exact ih
  | conv _ _ ih _ => exact ih
  | refl _ ih => exact ih
  | symm _ ih => exact ih
  | trans _ _ ih _ => exact ih
  | convEq _ _ ih _ => exact ih
  | opCong _ _ ih => exact ih
  | ax _ _ ih => exact ih
  | sortRefl _ ih => exact ih
  | sortSymm _ ih => exact ih
  | sortTrans _ _ ih _ => exact ih
  | sortCong _ _ ih => exact ih
  | sortAx _ _ ih => exact ih
  | argsNil hc _ => exact hc
  | argsCons _ _ _ ih => exact ih
  | argsEqNil hc _ => exact hc
  | argsEqCons _ _ _ ih => exact ih

/-! ## The fundamental lemma for homomorphisms -/

section
variable {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]
variable {P : Pres} {M : Model V} {N : Model W} {h : V → W}

/-- A homomorphism into a model of a well-formed presentation satisfies the
generalized conditions. -/
theorem ggHom_strong (hP : P.WF) (hN : N.IsModel P) (hh : ggIsHom P M N h) :
    ggStrong P M N h where
  sort := by
    intro S Δ hS ρ hρ ρ' hρ' x y hxy
    exact (hN.decl S _ hS ρ' (ρ.map h) hρ' (h x) (h y)).2 (hh.sort S Δ hS ρ hρ x y hxy)
  op := by
    intro f Δ B hf ρ hρ ρ' hρ'
    have hwf := hP f _ hf
    have hB : Derivable P (.sort Δ B) := gm_derivable_take f hwf.2
    have HB := Model.sound_of_WF hP hN hB
    simp only [Model.Holds] at HB
    have e1 := hN.decl f _ hf ρ' (ρ.map h) hρ'
    have e2 := (HB ρ' (ρ.map h) hρ' _ _).2 (hh.op f Δ B hf ρ hρ)
    exact hN.trans _ _ _ _ _ e1 (hN.symm _ _ _ _ e2)

/-- The generalized conditions give a homomorphism, for a well-formed
presentation. -/
theorem ggHom_of_strong (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P)
    (hh : ggStrong P M N h) : ggIsHom P M N h where
  sort := by
    intro S Δ hS ρ hρ x y hxy
    have hc : Derivable P (.ctx Δ) := gm_derivable_take S (hP S _ hS)
    exact hh.sort S Δ hS ρ hρ (ρ.map h)
      (ggPresEnv_of_ctx (Pres.scoped_of_WF hP) hM hN hh hc ρ hρ) x y hxy
  op := by
    intro f Δ B hf ρ hρ
    have hc : Derivable P (.ctx Δ) := gm_derivable_take f (hP f _ hf).1
    exact hN.symm _ _ _ _ (hh.op f Δ B hf ρ hρ (ρ.map h)
      (ggPresEnv_of_ctx (Pres.scoped_of_WF hP) hM hN hh hc ρ hρ))

theorem ggHom_iff_strong (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) :
    ggIsHom P M N h ↔ ggStrong P M N h :=
  ⟨ggHom_strong hP hN, ggHom_of_strong hP hM hN⟩

/-- **A homomorphism maps environments of derivable contexts to environments.** -/
theorem ggHom_ctx (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggIsHom P M N h)
    {Γ : Ctx} (hc : Derivable P (.ctx Γ)) :
    ∀ ρ, M.envRel Γ ρ ρ → N.envRel Γ (ρ.map h) (ρ.map h) :=
  ggPresEnv_of_ctx (Pres.scoped_of_WF hP) hM hN (ggHom_strong hP hN hh) hc

/-- **A homomorphism preserves every derivable sort.** -/
theorem ggHom_sort (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggIsHom P M N h)
    {Γ : Ctx} {A : Srt} (hd : Derivable P (.sort Γ A)) :
    ∀ ρ, M.envRel Γ ρ ρ → ∀ x y, M.srel A ρ x y → N.srel A (ρ.map h) (h x) (h y) := by
  intro ρ hρ x y hxy
  have hs := ggHom_strong hP hN hh
  have hc : Derivable P (.ctx Γ) := ggCtxOf hd
  have H := ggFund (Pres.scoped_of_WF hP) hM hN hs hd
  simp only [ggFundM] at H
  exact H ρ hρ (ρ.map h) (ggPresEnv_of_ctx (Pres.scoped_of_WF hP) hM hN hs hc ρ hρ) x y hxy

/-- **A homomorphism commutes with every typed term**: if `Γ ⊢ t : A` is
derivable, then at every environment `ρ` of `Γ` in `M`, `h ⟦t⟧ρ` and
`⟦t⟧(h ρ)` are equal elements of `⟦A⟧(h ρ)` in `N`. -/
theorem ggHom_tm (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggIsHom P M N h)
    {Γ : Ctx} {t : Tm} {A : Srt} (hd : Derivable P (.tm Γ t A)) :
    ∀ ρ, M.envRel Γ ρ ρ → N.srel A (ρ.map h) (h (M.ev ρ t)) (N.ev (ρ.map h) t) := by
  intro ρ hρ
  have hs := ggHom_strong hP hN hh
  have hc : Derivable P (.ctx Γ) := ggCtxOf hd
  have H := ggFund (Pres.scoped_of_WF hP) hM hN hs hd
  simp only [ggFundM] at H
  exact hN.symm _ _ _ _ (H ρ hρ (ρ.map h) (ggPresEnv_of_ctx (Pres.scoped_of_WF hP) hM hN hs hc ρ hρ))

end

/-! ## Identities and composites -/

section
variable {V : Type u} {W : Type v} {X : Type w} [Inhabited V] [Inhabited W] [Inhabited X]

/-- **The identity is a homomorphism.** -/
theorem ggIsHom_id {P : Pres} {M : Model V} (hM : M.IsModel P) : ggIsHom P M M id where
  sort := by
    intro S Δ _ ρ _ x y hxy
    rw [List.map_id]
    exact hxy
  op := by
    intro f Δ B hf ρ hρ
    rw [List.map_id]
    exact hM.decl f _ hf ρ ρ hρ

/-- **Composites of homomorphisms are homomorphisms**, between models of a
well-formed presentation. -/
theorem ggIsHom_comp {P : Pres} {M : Model V} {N : Model W} {K : Model X} {h : V → W} {g : W → X}
    (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) (hK : K.IsModel P)
    (hh : ggIsHom P M N h) (hg : ggIsHom P N K g) : ggIsHom P M K (g ∘ h) where
  sort := by
    intro S Δ hS ρ hρ x y hxy
    have hc : Derivable P (.ctx Δ) := gm_derivable_take S (hP S _ hS)
    have h1 := hh.sort S Δ hS ρ hρ x y hxy
    have h2 := hg.sort S Δ hS (ρ.map h) (ggHom_ctx hP hM hN hh hc ρ hρ) _ _ h1
    rw [← List.map_map]
    exact h2
  op := by
    intro f Δ B hf ρ hρ
    have hwf := hP f _ hf
    have hc : Derivable P (.ctx Δ) := gm_derivable_take f hwf.1
    have hB : Derivable P (.sort Δ B) := gm_derivable_take f hwf.2
    have hρN := ggHom_ctx hP hM hN hh hc ρ hρ
    have h1 := hh.op f Δ B hf ρ hρ
    have h2 := ggHom_sort hP hN hK hg hB (ρ.map h) hρN _ _ h1
    have h3 := hg.op f Δ B hf (ρ.map h) hρN
    rw [← List.map_map]
    exact hK.trans _ _ _ _ _ h2 h3

end

/-! ## Δ_F on homomorphisms -/

section
variable {V : Type u} {W : Type v} {X : Type w} [Inhabited V] [Inhabited W] [Inhabited X]

/-- **Δ_F sends homomorphisms to homomorphisms**: along a well-formed morphism
`F : P → Q` into a well-formed `Q`, a homomorphism of models of `Q` is a
homomorphism between their restrictions, models of `P`. -/
theorem ggIsHom_gm {P Q : Pres} {F : GmMorph} {M : Model V} {N : Model W} {h : V → W}
    (hQ : Q.WF) (hF : gmWF P Q F) (hM : M.IsModel Q) (hN : N.IsModel Q)
    (hh : ggIsHom Q M N h) : ggIsHom P (gmModel F M) (gmModel F N) h where
  sort := by
    intro S Δ hS ρ hρ x y hxy
    rw [gm_envRel] at hρ
    have hd : Derivable Q (.sort (gmCtx F Δ) (gmSortImg F S)) := hF.2 S _ hS
    have hs := Derivable.scoped (Pres.scoped_of_WF hQ) hd
    simp only [Judgement.scoped] at hs
    have hl : ρ.length = (gmCtx F Δ).length := (M.argsRel_length hρ).1
    have eM : (gmModel F M).rel S ρ = M.srel (gmSortImg F S) ρ := by
      simp only [gmModel, Model.srel]
      rw [Model.gm_evCL_eq_evL M (gmSortImg F S).args (by rw [hl]; exact hs)]
    have eN : (gmModel F N).rel S (ρ.map h) = N.srel (gmSortImg F S) (ρ.map h) := by
      simp only [gmModel, Model.srel]
      rw [Model.gm_evCL_eq_evL N (gmSortImg F S).args (by rw [List.length_map, hl]; exact hs)]
    rw [eM] at hxy
    rw [eN]
    exact ggHom_sort hQ hM hN hh hd ρ hρ x y hxy
  op := by
    intro f Δ B hf ρ hρ
    rw [gm_envRel] at hρ
    have hd : Derivable Q (.tm (gmCtx F Δ) (gmOpImg F f) (gmSrt F B)) := hF.2 f _ hf
    have hs := Derivable.scoped (Pres.scoped_of_WF hQ) hd
    simp only [Judgement.scoped] at hs
    have hl : ρ.length = (gmCtx F Δ).length := (M.argsRel_length hρ).1
    rw [gm_srel]
    show N.srel (gmSrt F B) (ρ.map h) (h (M.gmEvC ρ (gmOpImg F f)))
      (N.gmEvC (ρ.map h) (gmOpImg F f))
    rw [Model.gm_evC_eq_ev M _ (by rw [hl]; exact hs.1),
      Model.gm_evC_eq_ev N _ (by rw [List.length_map, hl]; exact hs.1)]
    exact ggHom_tm hQ hM hN hh hd ρ hρ

end

section
variable {V : Type u} {W : Type v} {X : Type w}

/-- Δ_F on underlying functions. The restricted models keep their universes,
so Δ_F does not change the function; `ggIsHom_gm` is the content. -/
def ggDeltaHom (_F : GmMorph) (h : V → W) : V → W := h

theorem ggDeltaHom_id (F : GmMorph) : ggDeltaHom F (id : V → V) = id := rfl

theorem ggDeltaHom_comp (F : GmMorph) (h : V → W) (g : W → X) :
    ggDeltaHom F (g ∘ h) = ggDeltaHom F g ∘ ggDeltaHom F h := rfl

end

/-! ## Models in sets -/

section
variable {V : Type u} {W : Type v} [Inhabited V] [Inhabited W]

/-- **A homomorphism of models in sets**: `h` maps elements of each sort
symbol to elements at the image arguments, and commutes with every operation
symbol on the nose, at every environment of the symbol's context. -/
def ggSetIsHom (P : Pres) (M : SetModel V) (N : SetModel W) (h : V → W) : Prop :=
  (∀ (S : Nat) (Δ : Ctx), P[S]? = some (.sort Δ) → ∀ ρ, M.inCtx Δ ρ →
    ∀ x, M.mem S ρ x → N.mem S (ρ.map h) (h x)) ∧
  (∀ (f : Nat) (Δ : Ctx) (B : Srt), P[f]? = some (.op Δ B) → ∀ ρ, M.inCtx Δ ρ →
    h (M.op f ρ) = N.op f (ρ.map h))

variable {P : Pres} {M : SetModel V} {N : SetModel W} {h : V → W}

/-- In sets the generalized conditions hold outright: an environment equal to
the image is the image. -/
theorem ggSet_strong (hN : N.IsModel P) (hh : ggSetIsHom P M N h) :
    ggStrong P M.toModel N.toModel h where
  sort := by
    intro S Δ hS ρ hρ ρ' hρ' x y hxy
    obtain ⟨rfl, _⟩ := (N.envRel_iff Δ ρ' (ρ.map h)).1 hρ'
    obtain ⟨_, hρM⟩ := (M.envRel_iff Δ ρ ρ).1 hρ
    obtain ⟨rfl, hx⟩ := hxy
    exact And.intro rfl (hh.1 S Δ hS ρ hρM x hx)
  op := by
    intro f Δ B hf ρ hρ ρ' hρ'
    obtain ⟨rfl, hin⟩ := (N.envRel_iff Δ ρ' (ρ.map h)).1 hρ'
    obtain ⟨_, hρM⟩ := (M.envRel_iff Δ ρ ρ).1 hρ
    exact And.intro (hh.2 f Δ B hf ρ hρM).symm (hN f _ hf _ hin)

/-- **Homomorphisms in sets are the homomorphisms of the models with equality
relations**, for a well-formed presentation. -/
theorem ggSetIsHom_iff (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) :
    ggSetIsHom P M N h ↔ ggIsHom P M.toModel N.toModel h := by
  constructor
  · intro hh
    exact ggHom_of_strong hP (SetModel.toModel_isModel hM) (SetModel.toModel_isModel hN)
      (ggSet_strong hN hh)
  · intro hh
    refine ⟨?_, ?_⟩
    · intro S Δ hS ρ hρ x hx
      exact (hh.sort S Δ hS ρ ((M.envRel_iff Δ ρ ρ).2 ⟨rfl, hρ⟩) x x (And.intro rfl hx)).2
    · intro f Δ B hf ρ hρ
      exact (hh.op f Δ B hf ρ ((M.envRel_iff Δ ρ ρ).2 ⟨rfl, hρ⟩)).1

/-- A homomorphism in sets commutes with every typed term. -/
theorem ggSetHom_ev (hP : P.WF) (hM : M.IsModel P) (hN : N.IsModel P) (hh : ggSetIsHom P M N h)
    {Γ : Ctx} {t : Tm} {A : Srt} (hd : Derivable P (.tm Γ t A)) :
    ∀ ρ, M.inCtx Γ ρ → h (M.ev ρ t) = N.ev (ρ.map h) t := by
  intro ρ hρ
  have hh' := (ggSetIsHom_iff hP hM hN).1 hh
  exact (ggHom_tm hP (SetModel.toModel_isModel hM) (SetModel.toModel_isModel hN) hh' hd ρ
    ((M.envRel_iff Γ ρ ρ).2 ⟨rfl, hρ⟩)).1

/-- **Δ_F sends homomorphisms in sets to homomorphisms in sets.** -/
theorem ggSetIsHom_gm {Q : Pres} {F : GmMorph} (hP : P.WF) (hQ : Q.WF) (hF : gmWF P Q F)
    (hM : M.IsModel Q) (hN : N.IsModel Q) (hh : ggSetIsHom Q M N h) :
    ggSetIsHom P (gmSetModel F M) (gmSetModel F N) h := by
  have hQs := Pres.scoped_of_WF hQ
  rw [ggSetIsHom_iff hP (gmSet_isModel hQs hF hM) (gmSet_isModel hQs hF hN)]
  exact ggIsHom_gm hQ hF (SetModel.toModel_isModel hM) (SetModel.toModel_isModel hN)
    ((ggSetIsHom_iff hQ hM hN).1 hh)

end

end Gat
end TreeCalculus
