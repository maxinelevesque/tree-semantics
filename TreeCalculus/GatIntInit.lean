/-
# Generalized algebraic theories: homomorphisms of intensional models, and initiality

Homomorphisms of the intensional models of `GatInt`, and initiality of the
closed intensional term model `gyTerm P []` of `GatIntTerm`, with uniqueness on
derivable sorts and typed terms, up to the equalities of the target.

**Homomorphisms** (`gyIsHom P I K hV hT`). A pair of functions, `hV` on
elements and `hT` on sort-objects, such that
* `hT` preserves equality of objects and `hV` preserves the element relation
  over every object, into the image object;
* `hT` commutes with the sort symbols up to the target's equality of objects:
  at every environment `ρ` of the symbol's argument context,
  `hT (ty S ρ) ≡ ty S (hV ρ)`;
* `hV` commutes with the operation symbols up to the target's equality of
  elements, as for `ggIsHom`.
The element part of a homomorphism is a homomorphism of the underlying
extensional models (`gyHom_toModel`), so the fundamental lemma of `GatMigHom`
applies to it. Its object-level counterpart (`gyHom_sty`): for a derivable sort
`Γ ⊢ A` and an environment `ρ` of `Γ`, `hT ⟦A⟧ρ ≡ ⟦A⟧(hV ρ)`. Identities are
homomorphisms (`gyIsHom_id`) and homomorphisms compose (`gyIsHom_comp`, which
uses both fundamental lemmas).

**Initiality** (`gy_initial`). For a well-formed `P` and every intensional
model `K` of `P`: evaluation (`t ↦ ⟦t⟧`, `A ↦ ⟦A⟧`, in the empty environment)
is a homomorphism from the closed intensional term model to `K` (preservation
of equalities is soundness: `Model.sound_of_WF` for elements, `gy_ty_sound`
for objects); and every homomorphism `(hV, hT)` out
of it agrees with evaluation on every closed typed term (`hV t = ⟦t⟧` as
elements of `⟦A⟧`) and on every closed derivable sort (`hT A ≡ ⟦A⟧` as
objects), up to the equalities of `K`. Two homomorphisms therefore agree there
(`gy_initial_unique`).

* **`gyIsHom`**, **`gyHom_toModel`**   homomorphisms; their element part is a `ggIsHom`
* **`gyHom_sty`**                 **`Γ ⊢ A` derivable, `ρ ∈ ⟦Γ⟧` ⟹ `hT ⟦A⟧ρ ≡ ⟦A⟧(hV ρ)`**
* **`gyIsHom_id`**, **`gyIsHom_comp`**   identities and composites
* `gyEval_isHom`                  evaluation is a homomorphism out of the closed term model
* **`gy_initial`**, **`gy_initial_unique`**   the closed intensional term model is initial, up to
                                  the equalities of the target, on typed terms and derivable sorts

Not proved here. Uniqueness is only on closed typed terms and closed
derivable sorts, and only up to the target's equalities: a homomorphism is a
pair of functions on all terms and all sort expressions, and its values on
untyped terms and ill-formed sort expressions are unconstrained, as in
`GatTermInit` (literal uniqueness of the functions is false). Models and
homomorphisms are not packaged as a category, and nothing is said about
models of the CwF fragment `CwF.pres` read as categories with families; the
"initial CwF-like model" statement is this initiality among intensional
models of `P`, not Cartmell's equivalence of GATs with contextual categories.
Freeness over a non-empty context (the analogue of `gq_free`) is not stated.
-/
import TreeCalculus.GatIntTerm
import TreeCalculus.GatTermInit

namespace TreeCalculus
namespace Gat

universe u₁ u₂ u₃ u₄ u₅ u₆

section
variable {V : Type u₁} {T : Type u₂} {W : Type u₃} {U : Type u₄} [Inhabited V] [Inhabited W]

/-- **A homomorphism of intensional models** of `P`, from `I` to `K`: `hV` on
elements and `hT` on objects, preserving equality of objects, the elements
over every object, and commuting with the sort symbols (up to equality of
objects of `K`) and the operation symbols (up to equality of elements of `K`)
at every environment of the symbol's argument context. -/
structure gyIsHom (P : Pres) (I : GyModel V T) (K : GyModel W U) (hV : V → W) (hT : T → U) :
    Prop where
  el : ∀ a x y, I.el a x y → K.el (hT a) (hV x) (hV y)
  tyEq : ∀ a b, I.tyEq a b → K.tyEq (hT a) (hT b)
  ty : ∀ (S : Nat) (Δ : Ctx), P[S]? = some (.sort Δ) → ∀ ρ, I.toModel.envRel Δ ρ ρ →
    K.tyEq (hT (I.ty S ρ)) (K.ty S (ρ.map hV))
  op : ∀ (f : Nat) (Δ : Ctx) (B : Srt), P[f]? = some (.op Δ B) → ∀ ρ, I.toModel.envRel Δ ρ ρ →
    K.el (K.sty B (ρ.map hV)) (hV (I.op f ρ)) (K.op f (ρ.map hV))

variable {P : Pres} {I : GyModel V T} {K : GyModel W U} {hV : V → W} {hT : T → U}

/-- **The element part of a homomorphism is a homomorphism of the underlying
extensional models.** -/
theorem gyHom_toModel (hK : K.IsIModel P) (hh : gyIsHom P I K hV hT) :
    ggIsHom P I.toModel K.toModel hV where
  sort S Δ hS ρ hρ x y hxy :=
    (hK.transport _ _ (hh.ty S Δ hS ρ hρ) _ _).1 (hh.el (I.ty S ρ) x y hxy)
  op := hh.op

/-- **The fundamental lemma for objects**: a homomorphism commutes, up to the
target's equality of objects, with the object of every derivable sort, at
every environment of its context. -/
theorem gyHom_sty (hP : P.WF) (hI : I.IsIModel P) (hK : K.IsIModel P) (hh : gyIsHom P I K hV hT)
    {Γ : Ctx} {A : Srt} (hd : Derivable P (.sort Γ A)) :
    ∀ ρ, I.toModel.envRel Γ ρ ρ → K.tyEq (hT (I.sty A ρ)) (K.sty A (ρ.map hV)) := by
  intro ρ hρ
  have hsc := Pres.scoped_of_WF hP
  have hM := GyModel.gy_toModel_isModel hI
  have hN := GyModel.gy_toModel_isModel hK
  have hs := ggHom_strong hP hN (gyHom_toModel hK hh)
  cases hd with
  | @sortSym _ S Δ σ hS dσ =>
    have hΓ : Derivable P (.ctx Γ) := ggCtxOf dσ
    have h0 := Model.sound hsc hM dσ ρ ρ hρ
    have hlen := Model.len_of_argsRel h0 (I.toModel.evL_length ρ σ)
    have hD : Ctx.scoped σ.length Δ = true := by
      have := Pres.scoped_get hsc hS
      simp only [Decl.scoped] at this
      rw [hlen]; exact this
    rw [I.toModel.argsRel_subst ρ σ Δ _ _ hD] at h0
    have e1 := hh.ty S Δ hS _ h0
    have H := ggFund hsc hM hN hs dσ
    simp only [ggFundM] at H
    have h1 := H ρ hρ (ρ.map hV) (ggPresEnv_of_ctx hsc hM hN hs hΓ ρ hρ)
    rw [K.toModel.argsRel_subst (ρ.map hV) σ Δ _ _ hD] at h1
    have e2 := hK.decl S _ hS _ _ h1
    exact hK.tyTrans _ _ _ e1 (hK.tySymm _ _ e2)

/-- **The identity is a homomorphism.** -/
theorem gyIsHom_id (hI : I.IsIModel P) : gyIsHom P I I id id where
  el _ _ _ h := h
  tyEq _ _ h := h
  ty S Δ hS ρ hρ := by
    rw [List.map_id]
    exact hI.decl S _ hS ρ ρ hρ
  op f Δ B hf ρ hρ := by
    rw [List.map_id]
    exact hI.decl f _ hf ρ ρ hρ

end

section
variable {V : Type u₁} {T : Type u₂} {W : Type u₃} {U : Type u₄} {X : Type u₅} {Y : Type u₆}
  [Inhabited V] [Inhabited W] [Inhabited X]
variable {P : Pres} {I : GyModel V T} {K : GyModel W U} {L : GyModel X Y}

/-- **Composites of homomorphisms are homomorphisms**, for a well-formed
presentation. -/
theorem gyIsHom_comp (hP : P.WF) (hI : I.IsIModel P) (hK : K.IsIModel P) (hL : L.IsIModel P)
    {hV : V → W} {hT : T → U} {gV : W → X} {gT : U → Y}
    (h1 : gyIsHom P I K hV hT) (h2 : gyIsHom P K L gV gT) :
    gyIsHom P I L (gV ∘ hV) (gT ∘ hT) where
  el a x y h := h2.el _ _ _ (h1.el a x y h)
  tyEq a b h := h2.tyEq _ _ (h1.tyEq a b h)
  ty S Δ hS ρ hρ := by
    have hc : Derivable P (.ctx Δ) := gm_derivable_take S (hP S _ hS)
    have hρ' : K.toModel.envRel Δ (ρ.map hV) (ρ.map hV) :=
      ggHom_ctx hP (GyModel.gy_toModel_isModel hI) (GyModel.gy_toModel_isModel hK)
        (gyHom_toModel hK h1) hc ρ hρ
    have e1 := h2.tyEq _ _ (h1.ty S Δ hS ρ hρ)
    have e2 := h2.ty S Δ hS (ρ.map hV) hρ'
    rw [List.map_map] at e2
    exact hL.tyTrans _ _ _ e1 e2
  op f Δ B hf ρ hρ := by
    have hwf := hP f _ hf
    have hc : Derivable P (.ctx Δ) := gm_derivable_take f hwf.1
    have hB : Derivable P (.sort Δ B) := gm_derivable_take f hwf.2
    have hρ' : K.toModel.envRel Δ (ρ.map hV) (ρ.map hV) :=
      ggHom_ctx hP (GyModel.gy_toModel_isModel hI) (GyModel.gy_toModel_isModel hK)
        (gyHom_toModel hK h1) hc ρ hρ
    have e1 := h2.el _ _ _ (h1.op f Δ B hf ρ hρ)
    have e3 := gyHom_sty hP hK hL h2 hB (ρ.map hV) hρ'
    have e4 := (hL.transport _ _ e3 _ _).1 e1
    have e5 := h2.op f Δ B hf (ρ.map hV) hρ'
    have e6 := hL.elTrans B.sym (L.toModel.evL ((ρ.map hV).map gV) B.args) _ _ _ e4 e5
    rw [List.map_map] at e6
    exact e6

end

/-! ## Initiality of the closed intensional term model -/

section
variable {W : Type u₃} {U : Type u₄} [Inhabited W] {P : Pres} {K : GyModel W U}

theorem gy_envRel_nil (K : GyModel W U) : K.toModel.envRel [] [] [] := by
  simp [Model.envRel]

/-- **Evaluation is a homomorphism** from the closed intensional term model to
every intensional model: terms to their values, sort expressions to their
objects, in the empty environment. -/
theorem gyEval_isHom (hP : P.WF) (hK : K.IsIModel P) :
    gyIsHom P (gyTerm P []) K (K.toModel.ev []) (fun A => K.sty A []) where
  el A x y h := Model.sound_of_WF hP (GyModel.gy_toModel_isModel hK)
    (show Derivable P (.tmEq [] x y A) from h) [] (gy_envRel_nil K)
  tyEq A B h := GyModel.gy_ty_sound (Pres.scoped_of_WF hP) hK
    (show Derivable P (.sortEq [] A B) from h) [] (gy_envRel_nil K)
  ty S Δ hS ρ hρ := by
    have hN := GyModel.gy_toModel_isModel hK
    have hg := gq_ev_isHom (Γ := []) hP .teleNil hN (gy_envRel_nil K)
    have hc : Derivable P (.ctx Δ) := gm_derivable_take S (hP S _ hS)
    have he := ggHom_ctx hP (gqModel_isModel (Γ := []) hP .teleNil) hN hg hc ρ hρ
    have e := hK.decl S _ hS _ _ he
    show K.tyEq (K.ty S (K.toModel.evL [] ρ)) _
    rw [K.toModel.evL_eq_map [] ρ]
    exact e
  op f Δ B hf ρ hρ :=
    (gq_ev_isHom (Γ := []) hP .teleNil (GyModel.gy_toModel_isModel hK) (gy_envRel_nil K)).op f Δ B hf ρ hρ

/-- **The closed intensional term model is initial**, up to the equalities of
the target: evaluation is a homomorphism to every intensional model `K` of a
well-formed `P`, and every homomorphism `(hV, hT)` out of it agrees with
evaluation on every closed typed term, as elements of the term's sort, and on
every closed derivable sort, as objects. -/
theorem gy_initial (hP : P.WF) (hK : K.IsIModel P) :
    gyIsHom P (gyTerm P []) K (K.toModel.ev []) (fun A => K.sty A []) ∧
      ∀ (hV : Tm → W) (hT : Srt → U), gyIsHom P (gyTerm P []) K hV hT →
        (∀ t A, Derivable P (.tm [] t A) → K.el (K.sty A []) (hV t) (K.toModel.ev [] t)) ∧
        (∀ A, Derivable P (.sort [] A) → K.tyEq (hT A) (K.sty A [])) := by
  refine ⟨gyEval_isHom hP hK, fun hV hT hh => ⟨fun t A ht => ?_, fun A hA => ?_⟩⟩
  · exact (gq_initial hP (GyModel.gy_toModel_isModel hK)).2 hV (gyHom_toModel hK hh) t A ht
  · have hsc := Pres.scoped_of_WF hP
    have hA0 : A.scoped 0 = true := Derivable.scoped hsc hA
    have h := gyHom_sty hP (gyTerm_isIModel hP .teleNil) hK hh hA [] (gy_envRel_nil _)
    have e : (gyTerm P []).sty A [] = A := by
      rw [gyTerm_sty [] A hA0]
      exact gm_srt_subst_ids (n := 0) A hA0
    rw [e] at h
    exact h

/-- Any two homomorphisms out of the closed intensional term model agree on
closed typed terms and closed derivable sorts, up to the equalities of the
target. -/
theorem gy_initial_unique (hP : P.WF) (hK : K.IsIModel P) {hV hV' : Tm → W} {hT hT' : Srt → U}
    (hh : gyIsHom P (gyTerm P []) K hV hT) (hh' : gyIsHom P (gyTerm P []) K hV' hT') :
    (∀ t A, Derivable P (.tm [] t A) → K.el (K.sty A []) (hV t) (hV' t)) ∧
      (∀ A, Derivable P (.sort [] A) → K.tyEq (hT A) (hT' A)) := by
  have H := (gy_initial hP hK).2
  refine ⟨fun t A ht => ?_, fun A hA => ?_⟩
  · have e1 := (H hV hT hh).1 t A ht
    have e2 := (H hV' hT' hh').1 t A ht
    exact hK.elTrans A.sym (K.toModel.evL [] A.args) _ _ _ e1
      (hK.elSymm A.sym (K.toModel.evL [] A.args) _ _ e2)
  · have e1 := (H hV hT hh).2 A hA
    have e2 := (H hV' hT' hh').2 A hA
    exact hK.tyTrans _ _ _ e1 (hK.tySymm _ _ e2)

end

end Gat
end TreeCalculus
