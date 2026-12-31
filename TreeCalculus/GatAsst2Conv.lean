/-
# The assistant completed, VI: conservativity over βη-conversion

`GatAsst2Conserv` shows that `TT.pres` derives an equation between translated
open fragment terms exactly when they have the same normal form `gjNorm`.
Round 7 proved that βη-convertible terms have the same normal form
(`gjNorm_complete`), but not the converse inside the fragment. Here: every
term converts to its normal form by the fragment's own rules
(`gjaConv_norm : GjConv t (gjNfTm (gjNorm t))`), so

  `Derivable TT.pres (⟦Γ⟧ ⊢ ⟦t⟧ = ⟦u⟧ : ⟦A⟧) ↔ GjConv t u`   (`gjaConv_iff`):

**`TT.pres` is conservative over the βη-theory of the simply typed fragment**
(β and η for functions and pairs, the two β-laws of `if`, no η-law for
`Bool`, no commuting conversions).

**The proof** is the soundness half of normalization by evaluation, by a
Kripke logical relation between terms and the values of `GatAsstNbE`
(`GjaS`): at `Bool`, the term converts to the normal boolean; at `A ⇒ B`,
applying the renamed term to a related argument is related to applying the
value, at every renaming; at `A × B`, the projections are related. The
relation is closed under conversion (`gjaS_conv`) and renaming
(`gjaS_mono`); reflected neutral terms are related to their reflections and
related terms convert to their reifications (`gjaSRR`), with η; a substituted
term is related to its evaluation in a related environment (`gjaS_fund`).
This needs the usual lemmas on renaming and substitution of de Bruijn terms
(`gjaRen_comp`, `gjaRenSub`, `gjaSubRen`, `gjaSubSub`, `gjaSub_var`,
`gjaSub_ren`) and that conversion is stable under renaming
(`gjaConv_ren`).

* `gjaRen_comp`, `gjaRen_id`, `gjaRenSub`, `gjaSubRen`, `gjaSubSub`, `gjaSub_var`, `gjaSub_ren`,
  `gjaRen_nfTm`, **`gjaConv_ren`**
* **`GjaS`**, `gjaS_conv`, `gjaS_mono`, **`gjaSRR`**, `gjaExtS`, **`gjaS_fund`**
* **`gjaConv_norm`**             `GjConv t (gjNfTm (gjNorm t))`
* `gjaConv_iff_norm`              `GjConv t u ↔ gjNorm t = gjNorm u`
* **`gjaConservative_conv`**      `Derivable TT.pres (gjEqJ t u) → GjConv t u`
* **`gjaConv_iff`**               `Derivable TT.pres (gjEqJ t u) ↔ GjConv t u`

Not proved here. Conservativity for judgements other than equations of the
fragment (typing of non-translated terms, equations at dependent types);
dependent types are not normalized.
-/
import TreeCalculus.GatAsst2Conserv

namespace TreeCalculus
namespace Gat

/-! ## Renaming and substitution -/

theorem gjaRen_comp : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ Θ : List GnTy}
    (ρ : GjRen Δ Γ) (ρ' : GjRen Θ Δ), gjRenTm ρ' (gjRenTm ρ t) = gjRenTm (gjRenComp ρ ρ') t
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, @GnTm.lam _ A _ t, _, _, ρ, ρ' => by
    simp only [gjRenTm]
    rw [gjaRen_comp t (gjLift A ρ) (gjLift A ρ'), gjLift_comp]
  | _, _, .app t u, _, _, ρ, ρ' => by simp only [gjRenTm, gjaRen_comp t ρ ρ', gjaRen_comp u ρ ρ']
  | _, _, .pair x y, _, _, ρ, ρ' => by simp only [gjRenTm, gjaRen_comp x ρ ρ', gjaRen_comp y ρ ρ']
  | _, _, .fst t, _, _, ρ, ρ' => by simp only [gjRenTm, gjaRen_comp t ρ ρ']
  | _, _, .snd t, _, _, ρ, ρ' => by simp only [gjRenTm, gjaRen_comp t ρ ρ']
  | _, _, .tt, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _ => rfl
  | _, _, .ite b x y, _, _, ρ, ρ' => by
    simp only [gjRenTm, gjaRen_comp b ρ ρ', gjaRen_comp x ρ ρ', gjaRen_comp y ρ ρ']

theorem gjaRen_id : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A), gjRenTm gjRenId t = t
  | _, _, .var _ => rfl
  | _, _, @GnTm.lam _ A _ t => by simp only [gjRenTm, gjLift_id, gjaRen_id t]
  | _, _, .app t u => by simp only [gjRenTm, gjaRen_id t, gjaRen_id u]
  | _, _, .pair x y => by simp only [gjRenTm, gjaRen_id x, gjaRen_id y]
  | _, _, .fst t => by simp only [gjRenTm, gjaRen_id t]
  | _, _, .snd t => by simp only [gjRenTm, gjaRen_id t]
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .ite b x y => by simp only [gjRenTm, gjaRen_id b, gjaRen_id x, gjaRen_id y]

theorem gjaRenSub : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ Θ : List GnTy}
    (σ : GjSub Δ Γ) (ρ : GjRen Θ Δ),
    gjRenTm ρ (gjSubTm σ t) = gjSubTm (fun C x => gjRenTm ρ (σ C x)) t
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, @GnTm.lam _ A _ t, _, _, σ, ρ => by
    simp only [gjSubTm, gjRenTm]
    rw [gjaRenSub t (gjLiftS A σ) (gjLift A ρ)]
    have e : (fun C x => gjRenTm (gjLift A ρ) (gjLiftS A σ C x)) =
        gjLiftS A (fun C x => gjRenTm ρ (σ C x)) := by
      funext C x
      cases x with
      | zero => rfl
      | succ y =>
        show gjRenTm (gjLift A ρ) (gjRenTm gjWk1 (σ C y)) = gjRenTm gjWk1 (gjRenTm ρ (σ C y))
        rw [gjaRen_comp, gjaRen_comp]
        rfl
    rw [e]
  | _, _, .app t u, _, _, σ, ρ => by simp only [gjSubTm, gjRenTm, gjaRenSub t σ ρ, gjaRenSub u σ ρ]
  | _, _, .pair x y, _, _, σ, ρ => by simp only [gjSubTm, gjRenTm, gjaRenSub x σ ρ, gjaRenSub y σ ρ]
  | _, _, .fst t, _, _, σ, ρ => by simp only [gjSubTm, gjRenTm, gjaRenSub t σ ρ]
  | _, _, .snd t, _, _, σ, ρ => by simp only [gjSubTm, gjRenTm, gjaRenSub t σ ρ]
  | _, _, .tt, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _ => rfl
  | _, _, .ite b x y, _, _, σ, ρ => by
    simp only [gjSubTm, gjRenTm, gjaRenSub b σ ρ, gjaRenSub x σ ρ, gjaRenSub y σ ρ]

theorem gjaSubRen : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ Θ : List GnTy}
    (ρ : GjRen Δ Γ) (τ : GjSub Θ Δ),
    gjSubTm τ (gjRenTm ρ t) = gjSubTm (fun C x => τ C (ρ C x)) t
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, @GnTm.lam _ A _ t, _, _, ρ, τ => by
    simp only [gjSubTm, gjRenTm]
    rw [gjaSubRen t (gjLift A ρ) (gjLiftS A τ)]
    have e : (fun C x => gjLiftS A τ C (gjLift A ρ C x)) = gjLiftS A (fun C x => τ C (ρ C x)) := by
      funext C x
      cases x with
      | zero => rfl
      | succ y => rfl
    rw [e]
  | _, _, .app t u, _, _, ρ, τ => by simp only [gjSubTm, gjRenTm, gjaSubRen t ρ τ, gjaSubRen u ρ τ]
  | _, _, .pair x y, _, _, ρ, τ => by simp only [gjSubTm, gjRenTm, gjaSubRen x ρ τ, gjaSubRen y ρ τ]
  | _, _, .fst t, _, _, ρ, τ => by simp only [gjSubTm, gjRenTm, gjaSubRen t ρ τ]
  | _, _, .snd t, _, _, ρ, τ => by simp only [gjSubTm, gjRenTm, gjaSubRen t ρ τ]
  | _, _, .tt, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _ => rfl
  | _, _, .ite b x y, _, _, ρ, τ => by
    simp only [gjSubTm, gjRenTm, gjaSubRen b ρ τ, gjaSubRen x ρ τ, gjaSubRen y ρ τ]

theorem gjaSubSub : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ Θ : List GnTy}
    (σ : GjSub Δ Γ) (τ : GjSub Θ Δ),
    gjSubTm τ (gjSubTm σ t) = gjSubTm (fun C x => gjSubTm τ (σ C x)) t
  | _, _, .var _, _, _, _, _ => rfl
  | _, _, @GnTm.lam _ A _ t, _, _, σ, τ => by
    simp only [gjSubTm]
    rw [gjaSubSub t (gjLiftS A σ) (gjLiftS A τ)]
    have e : (fun C x => gjSubTm (gjLiftS A τ) (gjLiftS A σ C x)) =
        gjLiftS A (fun C x => gjSubTm τ (σ C x)) := by
      funext C x
      cases x with
      | zero => rfl
      | succ y =>
        show gjSubTm (gjLiftS A τ) (gjRenTm gjWk1 (σ C y)) = gjRenTm gjWk1 (gjSubTm τ (σ C y))
        rw [gjaSubRen, gjaRenSub]
        rfl
    rw [e]
  | _, _, .app t u, _, _, σ, τ => by simp only [gjSubTm, gjaSubSub t σ τ, gjaSubSub u σ τ]
  | _, _, .pair x y, _, _, σ, τ => by simp only [gjSubTm, gjaSubSub x σ τ, gjaSubSub y σ τ]
  | _, _, .fst t, _, _, σ, τ => by simp only [gjSubTm, gjaSubSub t σ τ]
  | _, _, .snd t, _, _, σ, τ => by simp only [gjSubTm, gjaSubSub t σ τ]
  | _, _, .tt, _, _, _, _ => rfl
  | _, _, .ff, _, _, _, _ => rfl
  | _, _, .ite b x y, _, _, σ, τ => by
    simp only [gjSubTm, gjaSubSub b σ τ, gjaSubSub x σ τ, gjaSubSub y σ τ]

theorem gjaSub_var : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A), gjSubTm (fun _ x => .var x) t = t
  | _, _, .var _ => rfl
  | _, _, @GnTm.lam Γ A _ t => by
    simp only [gjSubTm]
    have e : gjLiftS A (fun _ x => GnTm.var x : GjSub Γ Γ) =
        (fun _ x => GnTm.var x : GjSub (A :: Γ) (A :: Γ)) := by
      funext C x
      cases x with
      | zero => rfl
      | succ y => rfl
    rw [e, gjaSub_var t]
  | _, _, .app t u => by simp only [gjSubTm, gjaSub_var t, gjaSub_var u]
  | _, _, .pair x y => by simp only [gjSubTm, gjaSub_var x, gjaSub_var y]
  | _, _, .fst t => by simp only [gjSubTm, gjaSub_var t]
  | _, _, .snd t => by simp only [gjSubTm, gjaSub_var t]
  | _, _, .tt => rfl
  | _, _, .ff => rfl
  | _, _, .ite b x y => by simp only [gjSubTm, gjaSub_var b, gjaSub_var x, gjaSub_var y]

theorem gjaSub_ren : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ : List GnTy} (ρ : GjRen Δ Γ),
    gjSubTm (fun C x => .var (ρ C x)) t = gjRenTm ρ t
  | _, _, .var _, _, _ => rfl
  | _, _, @GnTm.lam _ A _ t, _, ρ => by
    simp only [gjSubTm, gjRenTm]
    have e : gjLiftS A (fun C x => GnTm.var (ρ C x)) = (fun C x => GnTm.var (gjLift A ρ C x)) := by
      funext C x
      cases x with
      | zero => rfl
      | succ y => rfl
    rw [e, gjaSub_ren t (gjLift A ρ)]
  | _, _, .app t u, _, ρ => by simp only [gjSubTm, gjRenTm, gjaSub_ren t ρ, gjaSub_ren u ρ]
  | _, _, .pair x y, _, ρ => by simp only [gjSubTm, gjRenTm, gjaSub_ren x ρ, gjaSub_ren y ρ]
  | _, _, .fst t, _, ρ => by simp only [gjSubTm, gjRenTm, gjaSub_ren t ρ]
  | _, _, .snd t, _, ρ => by simp only [gjSubTm, gjRenTm, gjaSub_ren t ρ]
  | _, _, .tt, _, _ => rfl
  | _, _, .ff, _, _ => rfl
  | _, _, .ite b x y, _, ρ => by simp only [gjSubTm, gjRenTm, gjaSub_ren b ρ, gjaSub_ren x ρ, gjaSub_ren y ρ]

mutual
theorem gjaRen_neTm : ∀ {Δ Γ : List GnTy} (ρ : GjRen Δ Γ) {A : GnTy} (n : GjNe Γ A),
    gjRenTm ρ (gjNeTm n) = gjNeTm (gjRenNe ρ n)
  | _, _, _, _, .var _ => rfl
  | _, _, ρ, _, .app n m => by simp only [gjNeTm, gjRenTm, gjRenNe, gjaRen_neTm ρ n, gjaRen_nfTm ρ m]
  | _, _, ρ, _, .fst n => by simp only [gjNeTm, gjRenTm, gjRenNe, gjaRen_neTm ρ n]
  | _, _, ρ, _, .snd n => by simp only [gjNeTm, gjRenTm, gjRenNe, gjaRen_neTm ρ n]
  | _, _, ρ, _, .ite n x y => by
    simp only [gjNeTm, gjRenTm, gjRenNe, gjaRen_neTm ρ n, gjaRen_nfTm ρ x, gjaRen_nfTm ρ y]
theorem gjaRen_nfTm : ∀ {Δ Γ : List GnTy} (ρ : GjRen Δ Γ) {A : GnTy} (n : GjNf Γ A),
    gjRenTm ρ (gjNfTm n) = gjNfTm (gjRenNf ρ n)
  | _, _, ρ, _, .ne n => by simp only [gjNfTm, gjRenNf, gjaRen_neTm ρ n]
  | _, _, _, _, .tt => rfl
  | _, _, _, _, .ff => rfl
  | _, _, ρ, _, @GjNf.lam _ A _ t => by simp only [gjNfTm, gjRenTm, gjRenNf, gjaRen_nfTm (gjLift A ρ) t]
  | _, _, ρ, _, .pair x y => by simp only [gjNfTm, gjRenTm, gjRenNf, gjaRen_nfTm ρ x, gjaRen_nfTm ρ y]
end

/-- Renaming commutes with the single substitution of β. -/
theorem gjaRen_sg {Γ Δ : List GnTy} {A B : GnTy} (ρ : GjRen Δ Γ) (t : GnTm (B :: Γ) A) (u : GnTm Γ B) :
    gjRenTm ρ (gjSubTm (gjSg u) t) = gjSubTm (gjSg (gjRenTm ρ u)) (gjRenTm (gjLift B ρ) t) := by
  rw [gjaRenSub, gjaSubRen]
  have e : (fun C x => gjRenTm ρ (gjSg u C x)) = (fun C x => gjSg (gjRenTm ρ u) C (gjLift B ρ C x)) := by
    funext C x
    cases x with
    | zero => rfl
    | succ y => rfl
  exact congrArg (fun s => gjSubTm s t) e

/-- **Conversion is stable under renaming.** -/
theorem gjaConv_ren : ∀ {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}, GjConv t u →
    ∀ {Δ : List GnTy} (ρ : GjRen Δ Γ), GjConv (gjRenTm ρ t) (gjRenTm ρ u)
  | _, _, _, _, .refl _, _, _ => .refl _
  | _, _, _, _, .symm h, _, ρ => .symm (gjaConv_ren h ρ)
  | _, _, _, _, .trans h1 h2, _, ρ => .trans (gjaConv_ren h1 ρ) (gjaConv_ren h2 ρ)
  | _, _, _, _, @GjConv.lam _ A _ _ _ h, _, ρ => .lam (gjaConv_ren h (gjLift A ρ))
  | _, _, _, _, .app h1 h2, _, ρ => .app (gjaConv_ren h1 ρ) (gjaConv_ren h2 ρ)
  | _, _, _, _, .pair h1 h2, _, ρ => .pair (gjaConv_ren h1 ρ) (gjaConv_ren h2 ρ)
  | _, _, _, _, .fst h, _, ρ => .fst (gjaConv_ren h ρ)
  | _, _, _, _, .snd h, _, ρ => .snd (gjaConv_ren h ρ)
  | _, _, _, _, .ite h1 h2 h3, _, ρ => .ite (gjaConv_ren h1 ρ) (gjaConv_ren h2 ρ) (gjaConv_ren h3 ρ)
  | _, _, _, _, @GjConv.beta _ A B t u, _, ρ => by
    show GjConv (.app (.lam (gjRenTm (gjLift A ρ) t)) (gjRenTm ρ u)) (gjRenTm ρ (gjSubTm (gjSg u) t))
    rw [gjaRen_sg]
    exact .beta _ _
  | _, _, _, _, @GjConv.eta _ A B t, _, ρ => by
    show GjConv (gjRenTm ρ t) (.lam (.app (gjRenTm (gjLift A ρ) (gjRenTm gjWk1 t)) (.var .zero)))
    have e : gjRenTm (gjLift A ρ) (gjRenTm gjWk1 t) = gjRenTm gjWk1 (gjRenTm ρ t) := by
      rw [gjaRen_comp, gjaRen_comp]
      rfl
    rw [e]
    exact .eta _
  | _, _, _, _, .fstPair _ _, _, _ => .fstPair _ _
  | _, _, _, _, .sndPair _ _, _, _ => .sndPair _ _
  | _, _, _, _, .etaPair _, _, _ => .etaPair _
  | _, _, _, _, .iteT _ _, _, _ => .iteT _ _
  | _, _, _, _, .iteF _ _, _, _ => .iteF _ _

/-! ## The relation between terms and values -/

/-- **Terms related to Kripke values.** -/
@[reducible] def GjaS : (A : GnTy) → {Δ : List GnTy} → GnTm Δ A → GjVal A Δ → Prop
  | .bool, _, t, v => GjConv t (gjNfTm (show GjNf _ .bool from v))
  | .arr A B, Δ, t, f => ∀ (Δ' : List GnTy) (ρ : GjRen Δ' Δ) (u : GnTm Δ' A) (a : GjVal A Δ'),
      GjaS A u a → GjaS B (.app (gjRenTm ρ t) u) (f Δ' ρ a)
  | .prod A B, _, t, p => GjaS A (.fst t) (Prod.fst p) ∧ GjaS B (.snd t) (Prod.snd p)

theorem gjaS_conv : ∀ (A : GnTy) {Δ : List GnTy} {t t' : GnTm Δ A} {v : GjVal A Δ},
    GjConv t t' → GjaS A t v → GjaS A t' v
  | .bool, _, _, _, _, h, hv => GjConv.trans (GjConv.symm h) hv
  | .arr _ B, _, _, _, _, h, hv => fun Δ' ρ u a ha =>
    gjaS_conv B (GjConv.app (gjaConv_ren h ρ) (GjConv.refl u)) (hv Δ' ρ u a ha)
  | .prod A B, _, _, _, _, h, hv => ⟨gjaS_conv A (GjConv.fst h) hv.1, gjaS_conv B (GjConv.snd h) hv.2⟩

theorem gjaS_mono : ∀ (A : GnTy) {Δ Δ' : List GnTy} (ρ : GjRen Δ' Δ) {t : GnTm Δ A} {v : GjVal A Δ},
    GjaS A t v → GjaS A (gjRenTm ρ t) (gjWkVal A ρ v)
  | .bool, _, _, ρ, _, v, h => by
    show GjConv (gjRenTm ρ _) (gjNfTm (gjRenNf ρ (show GjNf _ .bool from v)))
    rw [← gjaRen_nfTm]
    exact gjaConv_ren h ρ
  | .arr _ _, _, _, ρ, t, _, h => fun Δ'' ρ' u a ha => by
    show GjaS _ (.app (gjRenTm ρ' (gjRenTm ρ t)) u) _
    rw [gjaRen_comp]
    exact h Δ'' (gjRenComp ρ ρ') u a ha
  | .prod A B, _, _, ρ, _, _, h => ⟨gjaS_mono A ρ h.1, gjaS_mono B ρ h.2⟩

/-- Reflection and reification, against terms. -/
def GjaSRRProp (A : GnTy) : Prop :=
  (∀ {Δ : List GnTy} (n : GjNe Δ A), GjaS A (gjNeTm n) (gjReflect A n)) ∧
  (∀ {Δ : List GnTy} (t : GnTm Δ A) (v : GjVal A Δ), GjaS A t v → GjConv t (gjNfTm (gjReify A v)))

theorem gjaSRR : ∀ A : GnTy, GjaSRRProp A
  | .bool => ⟨fun _ => GjConv.refl _, fun _ _ h => h⟩
  | .arr A B => by
    obtain ⟨rA, iA⟩ := gjaSRR A
    obtain ⟨rB, iB⟩ := gjaSRR B
    refine ⟨?_, ?_⟩
    · intro Δ n Δ' ρ u a ha
      have h1 := rB (GjNe.app (gjRenNe ρ n) (gjReify A a))
      refine gjaS_conv B ?_ h1
      show GjConv (.app (gjNeTm (gjRenNe ρ n)) (gjNfTm (gjReify A a))) (.app (gjRenTm ρ (gjNeTm n)) u)
      rw [gjaRen_neTm]
      exact GjConv.app (GjConv.refl _) (GjConv.symm (iA u a ha))
    · intro Δ t f h
      have h0 : GjaS A (GnTm.var (GnVar.zero (Γ := Δ))) (gjReflect A (GjNe.var GnVar.zero)) :=
        rA (GjNe.var (GnVar.zero (Γ := Δ)))
      have h1 := h (A :: Δ) gjWk1 (.var .zero) (gjReflect A (GjNe.var GnVar.zero)) h0
      exact GjConv.trans (GjConv.eta t) (GjConv.lam (iB _ _ h1))
  | .prod A B => by
    obtain ⟨rA, iA⟩ := gjaSRR A
    obtain ⟨rB, iB⟩ := gjaSRR B
    exact ⟨fun n => ⟨rA (GjNe.fst n), rB (GjNe.snd n)⟩,
      fun t _ h => GjConv.trans (GjConv.etaPair t) (GjConv.pair (iA _ _ h.1) (iB _ _ h.2))⟩

/-- A substitution extended by a term for the new variable. -/
def gjaExtS {Δ Γ : List GnTy} {B : GnTy} (σ : GjSub Δ Γ) (u : GnTm Δ B) :
    (A : GnTy) → GnVar (B :: Γ) A → GnTm Δ A
  | _, .zero => u
  | _, .succ x => σ _ x

/-- β after substitution under a binder and renaming is the extended substitution. -/
theorem gjaSub_beta {Γ Δ Δ' : List GnTy} {A B : GnTy} (σ : GjSub Δ Γ) (ρ : GjRen Δ' Δ)
    (t : GnTm (A :: Γ) B) (u : GnTm Δ' A) :
    gjSubTm (gjSg u) (gjRenTm (gjLift A ρ) (gjSubTm (gjLiftS A σ) t)) =
      gjSubTm (gjaExtS (fun C x => gjRenTm ρ (σ C x)) u) t := by
  rw [gjaRenSub, gjaSubSub]
  have e : (fun C x => gjSubTm (gjSg u) (gjRenTm (gjLift A ρ) (gjLiftS A σ C x))) =
      gjaExtS (fun C x => gjRenTm ρ (σ C x)) u := by
    funext C x
    cases x with
    | zero => rfl
    | succ y =>
      show gjSubTm (gjSg u) (gjRenTm (gjLift A ρ) (gjRenTm gjWk1 (σ C y))) = gjRenTm ρ (σ C y)
      rw [gjaRen_comp, gjaSubRen, ← gjaSub_ren]
      rfl
  exact congrArg (fun s => gjSubTm s t) e

/-- Related substitutions and environments. -/
def GjaSEnv {Γ Δ : List GnTy} (σ : GjSub Δ Γ) (ρ : GjEnv Γ Δ) : Prop :=
  ∀ (A : GnTy) (x : GnVar Γ A), GjaS A (σ A x) (ρ A x)

/-- **The fundamental lemma**: a substituted term is related to its evaluation in
a related environment. -/
theorem gjaS_fund : ∀ {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) {Δ : List GnTy} (σ : GjSub Δ Γ)
    (ρ : GjEnv Γ Δ), GjaSEnv σ ρ → GjaS A (gjSubTm σ t) (gjEval t ρ)
  | _, _, .var x, _, _, _, h => h _ x
  | _, _, @GnTm.lam _ A B t, Δ, σ, ρ, h => by
    intro Δ' ρ' u a ha
    have hr : GjaSEnv (gjaExtS (fun C x => gjRenTm ρ' (σ C x)) u) (gjExtEnv (gjWkEnv ρ' ρ) a) := by
      intro C x
      cases x with
      | zero => exact ha
      | succ y => exact gjaS_mono C ρ' (h C y)
    have ih := gjaS_fund t _ _ hr
    refine gjaS_conv B ?_ ih
    show GjConv (gjSubTm (gjaExtS (fun C x => gjRenTm ρ' (σ C x)) u) t)
      (.app (.lam (gjRenTm (gjLift A ρ') (gjSubTm (gjLiftS A σ) t))) u)
    rw [← gjaSub_beta σ ρ' t u]
    exact GjConv.symm (GjConv.beta _ _)
  | _, _, .app t u, Δ, σ, ρ, h => by
    have h1 := gjaS_fund t σ ρ h Δ gjRenId (gjSubTm σ u) (gjEval u ρ) (gjaS_fund u σ ρ h)
    rw [gjaRen_id] at h1
    exact h1
  | _, _, @GnTm.pair _ A B x y, _, σ, ρ, h =>
    ⟨gjaS_conv A (GjConv.symm (GjConv.fstPair _ _)) (gjaS_fund x σ ρ h),
      gjaS_conv B (GjConv.symm (GjConv.sndPair _ _)) (gjaS_fund y σ ρ h)⟩
  | _, _, .fst t, _, σ, ρ, h => (gjaS_fund t σ ρ h).1
  | _, _, .snd t, _, σ, ρ, h => (gjaS_fund t σ ρ h).2
  | _, _, .tt, _, _, _, _ => GjConv.refl _
  | _, _, .ff, _, _, _, _ => GjConv.refl _
  | _, _, @GnTm.ite _ A b x y, _, σ, ρ, h => by
    have hb := gjaS_fund b σ ρ h
    have hx := gjaS_fund x σ ρ h
    have hy := gjaS_fund y σ ρ h
    show GjaS A (.ite (gjSubTm σ b) (gjSubTm σ x) (gjSubTm σ y)) (gjIte (gjEval b ρ) (gjEval x ρ) (gjEval y ρ))
    generalize gjEval b ρ = vb at hb ⊢
    cases vb with
    | ne n =>
      refine gjaS_conv A ?_ ((gjaSRR A).1 (GjNe.ite n (gjReify A (gjEval x ρ)) (gjReify A (gjEval y ρ))))
      exact GjConv.ite (GjConv.symm hb) (GjConv.symm ((gjaSRR A).2 _ _ hx))
        (GjConv.symm ((gjaSRR A).2 _ _ hy))
    | tt =>
      exact gjaS_conv A (GjConv.symm (GjConv.trans (GjConv.ite hb (GjConv.refl _) (GjConv.refl _))
        (GjConv.iteT _ _))) hx
    | ff =>
      exact gjaS_conv A (GjConv.symm (GjConv.trans (GjConv.ite hb (GjConv.refl _) (GjConv.refl _))
        (GjConv.iteF _ _))) hy

/-! ## Conservativity over βη -/

/-- **Every term converts to its normal form**, by the fragment's own rules. -/
theorem gjaConv_norm {Γ : List GnTy} {A : GnTy} (t : GnTm Γ A) : GjConv t (gjNfTm (gjNorm t)) := by
  have henv : GjaSEnv (fun _ x => GnTm.var x) (gjEnv0 Γ) := fun C x => (gjaSRR C).1 (GjNe.var x)
  have h := (gjaSRR A).2 _ _ (gjaS_fund t _ _ henv)
  rw [gjaSub_var] at h
  exact h

/-- Conversion is equality of normal forms. -/
theorem gjaConv_iff_norm {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) : GjConv t u ↔ gjNorm t = gjNorm u :=
  ⟨gjNorm_complete, fun h => GjConv.trans (gjaConv_norm t)
    (GjConv.symm (show GjConv u (gjNfTm (gjNorm t)) by rw [h]; exact gjaConv_norm u))⟩

/-- **Conservativity**: an equation between translated fragment terms that
`TT.pres` derives is a βη-conversion of the fragment. -/
theorem gjaConservative_conv {Γ : List GnTy} {A : GnTy} {t u : GnTm Γ A}
    (h : Derivable Examples.TT.pres (gjEqJ t u)) : GjConv t u :=
  (gjaConv_iff_norm t u).2 (gjaConservative h)

/-- **`TT.pres` is conservative over the βη-theory of the simply typed fragment.** -/
theorem gjaConv_iff {Γ : List GnTy} {A : GnTy} (t u : GnTm Γ A) :
    Derivable Examples.TT.pres (gjEqJ t u) ↔ GjConv t u :=
  ⟨gjaConservative_conv, gjConv_derivable⟩

end Gat
end TreeCalculus
