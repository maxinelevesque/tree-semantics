/-
# Generalized algebraic theories: pushouts of extensions of a common base

Two extensions `Q = P ++ E₁` and `R = P ++ E₂` of a presentation `P` (monoids
extended by commutativity, and monoids extended by inverses) have a pushout:
the presentation `S = P ++ E₁ ++ E₂'` (`ggPush`), where `E₂'` is `E₂` with its
own symbols renumbered past `E₁` (`ggShift`: a symbol `f ≥ |P|` of `R`
becomes `f + |E₁|`), with the inclusion `ι₁ : Q → S` (`ggInl`, the identity
of `Q`) and the renumbering `ι₂ : R → S` (`ggInr`).

**Syntax.** Renaming symbols (`ggRenTm`, …, `ggRenJ`) commutes with
substitution (`ggRen_subst`) and so moves derivations (`ggRen_derivable`): if
every declaration of `R` is found, renamed, in `S`, every judgement derivable
in `R` is derivable in `S` after renaming, and the renaming induces a
well-formed morphism `R → S` (`ggRenIdM`, `ggRenIdM_WF`). A declaration of a
well-formed presentation mentions only the symbols before it (`ggSym_of_WF`,
from `ggSym_derivable`), so the renumbering fixes the declarations of `P`.
Hence:
* `S` is well formed when `Q` and `R` are (`ggPush_WF`);
* `ι₁` and `ι₂` are well-formed morphisms (`ggInl_WF`, `ggInr_WF`); `ι₂`
  acts on terms of `R` as the renumbering (`ggInr_tm`);
* the square commutes: `ι₁ ∘ F` and `ι₂ ∘ G` agree on every term and sort
  with the arities of `P`, `F` and `G` being the inclusions of `P`
  (`ggPush_comm_tm`, `ggPush_comm_srt`).

**The universal property for morphisms.** Two well-formed morphisms
`H₁ : Q → T` and `H₂ : R → T` with the same images on the symbols of `P` have
a copairing `[H₁, H₂] : S → T` (`ggCopair`): it is well formed
(`ggCopair_WF`; its obligations are those of `H₁` and the renamed ones of
`H₂`, `ggObl_transfer`), and composed with `ι₁` and `ι₂` it acts on terms as
`H₁` and `H₂` (`ggCopair_inl`, `ggCopair_inr`). Uniqueness is proved only at
the level of images (`ggCopair_unique`): a morphism out of `S` whose images at
the positions of `Q` are those of `H₁`, and at the renumbered positions those
of `H₂`, is the copairing.

**The universal property for models.** A model `M` of `S` restricts along
`ι₁` and `ι₂` to models of `Q` and `R` that interpret every symbol of `P`
identically (`ggPush_restrict`). Conversely, a model `M₁` of `Q` and a model
`M₂` of `R` over the same universe that agree on the symbols of `P` glue to a
model of `S`. Agreement here is strict: the two raw tables `rel k` and `op k`
must be equal for each symbol `k` of `P`, at all arguments, ill-typed ones
included, which is stronger than interpreting `P` the same way on typed
elements (`ggGlue`, `ggGlue_isModel`): symbols of `Q` are read in `M₁`,
symbols of `E₂'` in `M₂` at their original number. The glued model agrees
with `M₁` on the symbols of `Q` (`ggGlue_inl`) and, along the renumbering,
with `M₂` on the symbols of `R` (`ggGlue_inr`). The proof transfers each
declaration's condition along a renaming that matches the two models on its
symbols (`ggRen_declHolds`).

* `ggRenTm`, `ggRenSrt`, `ggRenCtx`, `ggRenDecl`, `ggRenJ`, `ggRen_subst`, **`ggRen_derivable`**
                                  renaming symbols moves derivations
* `ggSymTm`, `ggSymSrt`, `ggSymCtx`, `ggSymDecl`, `ggSym_derivable`, **`ggSym_of_WF`**
                                  declaration `k` of a well-formed presentation uses only symbols `< k`
* `ggShift`, **`ggPush`**, `ggPush_lookup`, **`ggPush_WF`**   the pushout presentation, well formed
* `ggRenIdM`, **`ggRenIdM_WF`**, `ggRenIdM_tm`   the morphism induced by a renaming
* `ggInl`, `ggInr`, **`ggInl_WF`**, **`ggInr_WF`**, `ggInr_tm`   the two legs, well formed
* **`ggPush_comm_tm`**, `ggPush_comm_srt`   **`gmTm ι₁ (gmTm F t) = gmTm ι₂ (gmTm G t)`** for `t` with the
                                  arities of `P`
* `ggTm_transfer`, `ggObl_transfer`, `ggCopair`, **`ggCopair_WF`**, **`ggCopair_inl`**,
  **`ggCopair_inr`**, `ggCopair_unique`   copairing of morphisms
* **`ggPush_restrict`**           a model of `S` restricts to models of `Q` and `R` agreeing on `P`
* `ggGlue`, `ggRen_ev`, `ggRen_srel`, `ggRen_argsRel`, `ggRen_declHolds`
* **`ggGlue_isModel`**, `ggGlue_inl`, `ggGlue_inr`   a compatible pair glues to a model of `S`

Not proved here. Pushouts along morphisms other than inclusions of a common
prefix (general spans `Q ← P → R`, where `P` is not literally a prefix).
Uniqueness of the copairing among morphisms that agree with `H₁` and `H₂`
only on terms (rather than on images). That gluing and restricting are
mutually inverse: the glued model restricts back to the models it was glued
from up to the padding of argument lists that restriction along an identity
introduces, and a model of `S` is recovered from its restrictions on the
symbols of `S`; only the agreements on symbols (`ggGlue_inl`, `ggGlue_inr`,
`ggPush_restrict`) are stated. Models over different universes, homomorphisms
of glued models, and models in sets (the same construction works for them; it
is not written out).
-/
import TreeCalculus.GatMorphExt

namespace TreeCalculus
namespace Gat

universe u

/-! ## Renaming symbols -/

mutual
/-- Rename the operation symbols of a term. -/
def ggRenTm (rn : Nat → Nat) : Tm → Tm
  | .var i => .var i
  | .op f ts => .op (rn f) (ggRenTmL rn ts)
/-- Rename the operation symbols of a list of terms. -/
def ggRenTmL (rn : Nat → Nat) : List Tm → List Tm
  | [] => []
  | t :: ts => ggRenTm rn t :: ggRenTmL rn ts
end

theorem ggRenTmL_eq_map (rn : Nat → Nat) : ∀ ts, ggRenTmL rn ts = ts.map (ggRenTm rn)
  | [] => rfl
  | t :: ts => by simp [ggRenTmL, ggRenTmL_eq_map rn ts]

@[simp] theorem ggRenTm_var (rn : Nat → Nat) (i : Nat) : ggRenTm rn (.var i) = .var i := by
  simp [ggRenTm]

@[simp] theorem ggRenTm_op (rn : Nat → Nat) (f : Nat) (ts : List Tm) :
    ggRenTm rn (.op f ts) = .op (rn f) (ts.map (ggRenTm rn)) := by
  simp [ggRenTm, ggRenTmL_eq_map]

/-- Rename a sort expression. -/
def ggRenSrt (rn : Nat → Nat) (A : Srt) : Srt := ⟨rn A.sym, A.args.map (ggRenTm rn)⟩

/-- Rename a context. -/
def ggRenCtx (rn : Nat → Nat) (Γ : Ctx) : Ctx := Γ.map (ggRenSrt rn)

/-- Rename a declaration. -/
def ggRenDecl (rn : Nat → Nat) : Decl → Decl
  | .sort Δ => .sort (ggRenCtx rn Δ)
  | .op Δ B => .op (ggRenCtx rn Δ) (ggRenSrt rn B)
  | .ax Δ l r A => .ax (ggRenCtx rn Δ) (ggRenTm rn l) (ggRenTm rn r) (ggRenSrt rn A)
  | .sortAx Δ A B => .sortAx (ggRenCtx rn Δ) (ggRenSrt rn A) (ggRenSrt rn B)

/-- Rename a judgement. -/
def ggRenJ (rn : Nat → Nat) : Judgement → Judgement
  | .tele Γ Δ => .tele (ggRenCtx rn Γ) (ggRenCtx rn Δ)
  | .sort Γ A => .sort (ggRenCtx rn Γ) (ggRenSrt rn A)
  | .tm Γ t A => .tm (ggRenCtx rn Γ) (ggRenTm rn t) (ggRenSrt rn A)
  | .tmEq Γ t u A => .tmEq (ggRenCtx rn Γ) (ggRenTm rn t) (ggRenTm rn u) (ggRenSrt rn A)
  | .sortEq Γ A B => .sortEq (ggRenCtx rn Γ) (ggRenSrt rn A) (ggRenSrt rn B)
  | .args Γ σ ts Δ =>
      .args (ggRenCtx rn Γ) (σ.map (ggRenTm rn)) (ts.map (ggRenTm rn)) (ggRenCtx rn Δ)
  | .argsEq Γ σ ss ts Δ =>
      .argsEq (ggRenCtx rn Γ) (σ.map (ggRenTm rn)) (ss.map (ggRenTm rn)) (ts.map (ggRenTm rn))
        (ggRenCtx rn Δ)

mutual
/-- **Renaming commutes with substitution.** -/
theorem ggRen_subst (rn : Nat → Nat) (σ : List Tm) : ∀ t : Tm,
    ggRenTm rn (t.subst σ) = (ggRenTm rn t).subst (σ.map (ggRenTm rn))
  | .var i => by
    simp only [Tm.subst_var, ggRenTm_var, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases σ[i]? <;> simp
  | .op f ts => by
    simp only [Tm.subst_op, ggRenTm_op]
    rw [ggRenL_subst rn σ ts]
theorem ggRenL_subst (rn : Nat → Nat) (σ : List Tm) : ∀ ts : List Tm,
    (ts.map (Tm.subst σ)).map (ggRenTm rn) =
      (ts.map (ggRenTm rn)).map (Tm.subst (σ.map (ggRenTm rn)))
  | [] => rfl
  | t :: ts => by simp only [List.map_cons, ggRen_subst rn σ t, ggRenL_subst rn σ ts]
end

theorem ggRenSrt_subst (rn : Nat → Nat) (σ : List Tm) (A : Srt) :
    ggRenSrt rn (A.subst σ) = (ggRenSrt rn A).subst (σ.map (ggRenTm rn)) := by
  simp only [ggRenSrt, Srt.subst, Tm.substL_eq_map]
  rw [ggRenL_subst]

/-- **Renaming moves derivations**: if every declaration of `R` is found,
renamed, at the renamed position of `S`, every judgement derivable in `R` is
derivable in `S` after renaming. -/
theorem ggRen_derivable {R S : Pres} (rn : Nat → Nat)
    (hRS : ∀ (k : Nat) (D : Decl), R[k]? = some D → S[rn k]? = some (ggRenDecl rn D)) {J : Judgement}
    (hd : Derivable R J) : Derivable S (ggRenJ rn J) := by
  induction hd with
  | teleNil =>
    simp only [ggRenJ, ggRenCtx, List.map_nil]
    exact .teleNil
  | teleCons _ _ ih1 ih2 =>
    simp only [ggRenJ, ggRenCtx, List.map_append, List.map_cons, List.map_nil] at ih1 ih2 ⊢
    exact .teleCons ih1 ih2
  | sortSym hS _ ih =>
    have h := hRS _ _ hS
    simp only [ggRenDecl] at h
    simp only [ggRenJ] at ih ⊢
    exact .sortSym h ih
  | var _ hi ih =>
    simp only [ggRenJ, ggRenCtx, ggRenTm_var, List.map_nil] at ih ⊢
    exact .var ih (by simp [hi])
  | op hf _ ih =>
    have h := hRS _ _ hf
    simp only [ggRenDecl] at h
    simp only [ggRenJ, ggRenTm_op] at ih ⊢
    rw [ggRenSrt_subst]
    exact .op h ih
  | conv _ _ ih1 ih2 =>
    simp only [ggRenJ] at ih1 ih2 ⊢
    exact .conv ih1 ih2
  | refl _ ih =>
    simp only [ggRenJ] at ih ⊢
    exact .refl ih
  | symm _ ih =>
    simp only [ggRenJ] at ih ⊢
    exact .symm ih
  | trans _ _ ih1 ih2 =>
    simp only [ggRenJ] at ih1 ih2 ⊢
    exact .trans ih1 ih2
  | convEq _ _ ih1 ih2 =>
    simp only [ggRenJ] at ih1 ih2 ⊢
    exact .convEq ih1 ih2
  | opCong hf _ ih =>
    have h := hRS _ _ hf
    simp only [ggRenDecl] at h
    simp only [ggRenJ, ggRenTm_op] at ih ⊢
    rw [ggRenSrt_subst]
    exact .opCong h ih
  | ax hk _ ih =>
    have h := hRS _ _ hk
    simp only [ggRenDecl] at h
    simp only [ggRenJ] at ih ⊢
    rw [ggRen_subst, ggRen_subst, ggRenSrt_subst]
    exact .ax h ih
  | sortRefl _ ih =>
    simp only [ggRenJ] at ih ⊢
    exact .sortRefl ih
  | sortSymm _ ih =>
    simp only [ggRenJ] at ih ⊢
    exact .sortSymm ih
  | sortTrans _ _ ih1 ih2 =>
    simp only [ggRenJ] at ih1 ih2 ⊢
    exact .sortTrans ih1 ih2
  | sortCong hS _ ih =>
    have h := hRS _ _ hS
    simp only [ggRenDecl] at h
    simp only [ggRenJ] at ih ⊢
    exact .sortCong h ih
  | sortAx hk _ ih =>
    have h := hRS _ _ hk
    simp only [ggRenDecl] at h
    simp only [ggRenJ] at ih ⊢
    rw [ggRenSrt_subst, ggRenSrt_subst]
    exact .sortAx h ih
  | argsNil _ ih =>
    simp only [ggRenJ, ggRenCtx, List.map_nil] at ih ⊢
    exact .argsNil ih
  | argsCons _ _ ih1 ih2 =>
    simp only [ggRenJ, ggRenCtx, List.map_cons] at ih1 ih2 ⊢
    rw [ggRenSrt_subst] at ih1
    exact .argsCons ih1 ih2
  | argsEqNil _ ih =>
    simp only [ggRenJ, ggRenCtx, List.map_nil] at ih ⊢
    exact .argsEqNil ih
  | argsEqCons _ _ ih1 ih2 =>
    simp only [ggRenJ, ggRenCtx, List.map_cons] at ih1 ih2 ⊢
    rw [ggRenSrt_subst] at ih1
    exact .argsEqCons ih1 ih2

/-- Renaming moves the conditions of a declaration. -/
theorem ggRen_declWF {R S : Pres} (rn : Nat → Nat)
    (hRS : ∀ (k : Nat) (D : Decl), R[k]? = some D → S[rn k]? = some (ggRenDecl rn D)) {D : Decl}
    (hw : D.WF R) : (ggRenDecl rn D).WF S := by
  cases D with
  | sort Δ => exact ggRen_derivable rn hRS hw
  | op Δ B => exact ⟨ggRen_derivable rn hRS hw.1, ggRen_derivable rn hRS hw.2⟩
  | ax Δ l r A =>
    exact ⟨ggRen_derivable rn hRS hw.1, ggRen_derivable rn hRS hw.2.1,
      ggRen_derivable rn hRS hw.2.2.1, ggRen_derivable rn hRS hw.2.2.2⟩
  | sortAx Δ A B =>
    exact ⟨ggRen_derivable rn hRS hw.1, ggRen_derivable rn hRS hw.2.1,
      ggRen_derivable rn hRS hw.2.2⟩

/-! ## Symbols used by a declaration -/

mutual
/-- Every operation symbol of `t` is below `n`. -/
def ggSymTm (n : Nat) : Tm → Bool
  | .var _ => true
  | .op f ts => decide (f < n) && ggSymTmL n ts
/-- `ggSymTm` on a list. -/
def ggSymTmL (n : Nat) : List Tm → Bool
  | [] => true
  | t :: ts => ggSymTm n t && ggSymTmL n ts
end

@[simp] theorem ggSymTm_var (n i : Nat) : ggSymTm n (.var i) = true := by simp [ggSymTm]

theorem ggSymTm_op (n f : Nat) (ts : List Tm) :
    ggSymTm n (.op f ts) = (decide (f < n) && ggSymTmL n ts) := by simp [ggSymTm]

theorem ggSymTmL_iff (n : Nat) : ∀ ts, ggSymTmL n ts = true ↔ ∀ t ∈ ts, ggSymTm n t = true
  | [] => by simp [ggSymTmL]
  | t :: ts => by simp [ggSymTmL, ggSymTmL_iff n ts]

/-- Every symbol of a sort expression is below `n`. -/
def ggSymSrt (n : Nat) (A : Srt) : Bool := decide (A.sym < n) && ggSymTmL n A.args

/-- Every symbol of a context is below `n`. -/
def ggSymCtx (n : Nat) (Γ : Ctx) : Bool := Γ.all (ggSymSrt n)

/-- Every symbol of a declaration is below `n`. -/
def ggSymDecl (n : Nat) : Decl → Bool
  | .sort Δ => ggSymCtx n Δ
  | .op Δ B => ggSymCtx n Δ && ggSymSrt n B
  | .ax Δ l r A => ggSymCtx n Δ && ggSymTm n l && ggSymTm n r && ggSymSrt n A
  | .sortAx Δ A B => ggSymCtx n Δ && ggSymSrt n A && ggSymSrt n B

mutual
theorem ggSymTm_subst {n : Nat} {σ : List Tm} (hσ : ggSymTmL n σ = true) : ∀ t : Tm,
    ggSymTm n t = true → ggSymTm n (t.subst σ) = true
  | .var i, _ => by
    simp only [Tm.subst_var, List.getD_eq_getElem?_getD]
    cases h : σ[i]? with
    | none => simp
    | some s => simpa using (ggSymTmL_iff n σ).1 hσ s (List.mem_of_getElem? h)
  | .op f ts, h => by
    rw [ggSymTm_op, Bool.and_eq_true] at h
    rw [Tm.subst_op, ggSymTm_op, Bool.and_eq_true]
    exact ⟨h.1, ggSymTmL_subst hσ ts h.2⟩
theorem ggSymTmL_subst {n : Nat} {σ : List Tm} (hσ : ggSymTmL n σ = true) : ∀ ts : List Tm,
    ggSymTmL n ts = true → ggSymTmL n (ts.map (Tm.subst σ)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ggSymTmL, Bool.and_eq_true] at h
    simp only [List.map_cons, ggSymTmL, Bool.and_eq_true]
    exact ⟨ggSymTm_subst hσ t h.1, ggSymTmL_subst hσ ts h.2⟩
end

theorem ggSymSrt_subst {n : Nat} {σ : List Tm} (hσ : ggSymTmL n σ = true) (A : Srt)
    (h : ggSymSrt n A = true) : ggSymSrt n (A.subst σ) = true := by
  simp only [ggSymSrt, Srt.subst, Tm.substL_eq_map, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ggSymTmL_subst hσ _ h.2⟩

mutual
theorem ggSymTm_mono {n m : Nat} (hnm : n ≤ m) : ∀ t : Tm, ggSymTm n t = true → ggSymTm m t = true
  | .var _, _ => by simp
  | .op f ts, h => by
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, ggSymTmL_mono hnm ts h.2⟩
theorem ggSymTmL_mono {n m : Nat} (hnm : n ≤ m) : ∀ ts : List Tm,
    ggSymTmL n ts = true → ggSymTmL m ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ggSymTmL, Bool.and_eq_true] at h ⊢
    exact ⟨ggSymTm_mono hnm t h.1, ggSymTmL_mono hnm ts h.2⟩
end

theorem ggSymSrt_mono {n m : Nat} (hnm : n ≤ m) (A : Srt) (h : ggSymSrt n A = true) :
    ggSymSrt m A = true := by
  simp only [ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨by omega, ggSymTmL_mono hnm _ h.2⟩

theorem ggSymCtx_mono {n m : Nat} (hnm : n ≤ m) (Γ : Ctx) (h : ggSymCtx n Γ = true) :
    ggSymCtx m Γ = true :=
  List.all_eq_true.2 fun A hA => ggSymSrt_mono hnm A (List.all_eq_true.1 h A hA)

theorem ggSymDecl_mono {n m : Nat} (hnm : n ≤ m) (D : Decl) (h : ggSymDecl n D = true) :
    ggSymDecl m D = true := by
  cases D with
  | sort Δ => exact ggSymCtx_mono hnm Δ h
  | op Δ B =>
    simp only [ggSymDecl, Bool.and_eq_true] at h ⊢
    exact ⟨ggSymCtx_mono hnm Δ h.1, ggSymSrt_mono hnm B h.2⟩
  | ax Δ l r A =>
    simp only [ggSymDecl, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨ggSymCtx_mono hnm Δ h.1.1.1, ggSymTm_mono hnm l h.1.1.2⟩, ggSymTm_mono hnm r h.1.2⟩,
      ggSymSrt_mono hnm A h.2⟩
  | sortAx Δ A B =>
    simp only [ggSymDecl, Bool.and_eq_true] at h ⊢
    exact ⟨⟨ggSymCtx_mono hnm Δ h.1.1, ggSymSrt_mono hnm A h.1.2⟩, ggSymSrt_mono hnm B h.2⟩

/-- What derivability says about the symbols of a judgement. -/
def ggSymJ (n : Nat) : Judgement → Prop
  | .tele _ Δ => ggSymCtx n Δ = true
  | .sort _ A => ggSymSrt n A = true
  | .tm _ t A => ggSymTm n t = true ∧ ggSymSrt n A = true
  | .tmEq _ t u A => ggSymTm n t = true ∧ ggSymTm n u = true ∧ ggSymSrt n A = true
  | .sortEq _ A B => ggSymSrt n A = true ∧ ggSymSrt n B = true
  | .args _ _ ts _ => ggSymTmL n ts = true
  | .argsEq _ _ ss ts _ => ggSymTmL n ss = true ∧ ggSymTmL n ts = true

/-- **Derivable judgements use only the symbols of the presentation**, when its
declarations do. -/
theorem ggSym_derivable {P : Pres} {n : Nat} (hn : P.length ≤ n)
    (hP : ∀ (k : Nat) (D : Decl), P[k]? = some D → ggSymDecl n D = true) {J : Judgement}
    (hd : Derivable P J) : ggSymJ n J := by
  induction hd with
  | teleNil => simp [ggSymJ, ggSymCtx]
  | teleCons _ _ ih1 ih2 =>
    simp only [ggSymJ, ggSymCtx, List.all_cons, Bool.and_eq_true] at ih1 ih2 ⊢
    exact ⟨ih1, ih2⟩
  | sortSym hS _ ih =>
    simp only [ggSymJ, ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    exact ⟨by have := lt_of_getElem?_some hS; omega, ih⟩
  | var _ hi ih =>
    simp only [ggSymJ, ggSymCtx] at ih ⊢
    exact ⟨ggSymTm_var _ _, List.all_eq_true.1 ih _ (List.mem_of_getElem? hi)⟩
  | @op Γ f Δ B σ hf _ ih =>
    simp only [ggSymJ] at ih ⊢
    have hD := hP f _ hf
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    refine ⟨?_, ggSymSrt_subst ih B hD.2⟩
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by have := lt_of_getElem?_some hf; omega, ih⟩
  | conv _ _ ih1 ih2 =>
    simp only [ggSymJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | refl _ ih =>
    simp only [ggSymJ] at ih ⊢
    exact ⟨ih.1, ih.1, ih.2⟩
  | symm _ ih =>
    simp only [ggSymJ] at ih ⊢
    exact ⟨ih.2.1, ih.1, ih.2.2⟩
  | trans _ _ ih1 ih2 =>
    simp only [ggSymJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2.1, ih1.2.2⟩
  | convEq _ _ ih1 ih2 =>
    simp only [ggSymJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih1.2.1, ih2.2⟩
  | @opCong Γ f Δ B σ τ hf _ ih =>
    simp only [ggSymJ] at ih ⊢
    have hD := hP f _ hf
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    have hfn : f < n := by have := lt_of_getElem?_some hf; omega
    refine ⟨?_, ?_, ggSymSrt_subst ih.1 B hD.2⟩
    · rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hfn, ih.1⟩
    · rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hfn, ih.2⟩
  | @ax Γ k Δ l r A σ hk _ ih =>
    simp only [ggSymJ] at ih ⊢
    have hD := hP k _ hk
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    exact ⟨ggSymTm_subst ih l hD.1.1.2, ggSymTm_subst ih r hD.1.2, ggSymSrt_subst ih A hD.2⟩
  | sortRefl _ ih =>
    simp only [ggSymJ] at ih ⊢
    exact ⟨ih, ih⟩
  | sortSymm _ ih =>
    simp only [ggSymJ] at ih ⊢
    exact ⟨ih.2, ih.1⟩
  | sortTrans _ _ ih1 ih2 =>
    simp only [ggSymJ] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2.2⟩
  | sortCong hS _ ih =>
    simp only [ggSymJ, ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
    have hSn : _ := lt_of_getElem?_some hS
    exact ⟨⟨by omega, ih.1⟩, ⟨by omega, ih.2⟩⟩
  | @sortAx Γ k Δ A B σ hk _ ih =>
    simp only [ggSymJ] at ih ⊢
    have hD := hP k _ hk
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    exact ⟨ggSymSrt_subst ih A hD.1.2, ggSymSrt_subst ih B hD.2⟩
  | argsNil => simp [ggSymJ, ggSymTmL]
  | argsCons _ _ ih1 ih2 =>
    simp only [ggSymJ, ggSymTmL, Bool.and_eq_true] at ih1 ih2 ⊢
    exact ⟨ih1.1, ih2⟩
  | argsEqNil => simp [ggSymJ, ggSymTmL]
  | argsEqCons _ _ ih1 ih2 =>
    simp only [ggSymJ, ggSymTmL, Bool.and_eq_true] at ih1 ih2 ⊢
    exact ⟨⟨ih1.1, ih2.1⟩, ⟨ih1.2.1, ih2.2⟩⟩

/-- **Declaration `k` of a well-formed presentation uses only the symbols
before it.** -/
theorem ggSym_of_WF {P : Pres} (hP : P.WF) : ∀ (k : Nat) (D : Decl), P[k]? = some D → ggSymDecl k D = true := by
  have key : ∀ (n k : Nat) (D : Decl), k < n → P[k]? = some D → ggSymDecl k D = true := by
    intro n
    induction n with
    | zero => intro k D hk; exact absurd hk (Nat.not_lt_zero k)
    | succ n ih =>
      intro k D hk hD
      rcases Nat.lt_or_ge k n with hkn | hkn
      · exact ih k D hkn hD
      · have hkn' : k = n := by omega
        subst hkn'
        have hlen : (P.take k).length ≤ k := by rw [List.length_take]; exact Nat.min_le_left _ _
        have hpre : ∀ (j : Nat) (E : Decl), (P.take k)[j]? = some E → ggSymDecl k E = true := by
          intro j E hE
          have hjl := lt_of_getElem?_some hE
          have hjk : j < k := by simp at hjl; omega
          exact ggSymDecl_mono (Nat.le_of_lt hjk) E (ih j E hjk (gm_get_of_take hE))
        have hw := hP k D hD
        cases D with
        | sort Δ => exact ggSym_derivable hlen hpre hw
        | op Δ B =>
          have h0 : ggSymCtx k Δ = true := ggSym_derivable hlen hpre hw.1
          have h1 : ggSymSrt k B = true := ggSym_derivable hlen hpre hw.2
          simp only [ggSymDecl, Bool.and_eq_true]
          exact ⟨h0, h1⟩
        | ax Δ l r A =>
          have h0 : ggSymCtx k Δ = true := ggSym_derivable hlen hpre hw.1
          have hl : ggSymTm k l = true ∧ ggSymSrt k A = true := ggSym_derivable hlen hpre hw.2.2.1
          have hr : ggSymTm k r = true ∧ ggSymSrt k A = true := ggSym_derivable hlen hpre hw.2.2.2
          simp only [ggSymDecl, Bool.and_eq_true]
          exact ⟨⟨⟨h0, hl.1⟩, hr.1⟩, hl.2⟩
        | sortAx Δ A B =>
          have h0 : ggSymCtx k Δ = true := ggSym_derivable hlen hpre hw.1
          have h1 : ggSymSrt k A = true := ggSym_derivable hlen hpre hw.2.1
          have h2 : ggSymSrt k B = true := ggSym_derivable hlen hpre hw.2.2
          simp only [ggSymDecl, Bool.and_eq_true]
          exact ⟨⟨h0, h1⟩, h2⟩
  intro k D hD
  exact key (k + 1) k D (Nat.lt_succ_self k) hD

mutual
/-- Terms with the arities of `P` use only its symbols. -/
theorem ggSym_of_arity {P : Pres} : ∀ t : Tm, gmArity P t = true → ggSymTm P.length t = true
  | .var _, _ => by simp
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨Δ, B, hf, _⟩ := gmOpArity_some h.1
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨lt_of_getElem?_some hf, ggSymL_of_arity ts h.2⟩
theorem ggSymL_of_arity {P : Pres} : ∀ ts : List Tm, gmArityL P ts = true →
    ggSymTmL P.length ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [ggSymTmL, Bool.and_eq_true]
    exact ⟨ggSym_of_arity t h.1, ggSymL_of_arity ts h.2⟩
end

theorem ggSymSrt_of_arity {P : Pres} (A : Srt) (h : gmAritySrt P A = true) :
    ggSymSrt P.length A = true := by
  simp only [gmAritySrt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨Δ, hS, _⟩ := gmSortArity_some h.1
  simp only [ggSymSrt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨lt_of_getElem?_some hS, ggSymL_of_arity _ h.2⟩

/-! ## Renamings that fix the symbols used -/

section
variable {rn : Nat → Nat} {n : Nat}

mutual
theorem ggRen_id_tm (hrn : ∀ f, f < n → rn f = f) : ∀ t : Tm,
    ggSymTm n t = true → ggRenTm rn t = t
  | .var _, _ => by simp
  | .op f ts, h => by
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ggRenTm_op, hrn f h.1, ggRen_id_tmL hrn ts h.2]
theorem ggRen_id_tmL (hrn : ∀ f, f < n → rn f = f) : ∀ ts : List Tm,
    ggSymTmL n ts = true → ts.map (ggRenTm rn) = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ggSymTmL, Bool.and_eq_true] at h
    simp only [List.map_cons, ggRen_id_tm hrn t h.1, ggRen_id_tmL hrn ts h.2]
end

theorem ggRen_id_srt (hrn : ∀ f, f < n → rn f = f) (A : Srt) (h : ggSymSrt n A = true) :
    ggRenSrt rn A = A := by
  obtain ⟨S, as⟩ := A
  simp only [ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ggRenSrt, hrn S h.1, ggRen_id_tmL hrn as h.2]

theorem ggRen_id_ctx (hrn : ∀ f, f < n → rn f = f) : ∀ Γ : Ctx,
    ggSymCtx n Γ = true → ggRenCtx rn Γ = Γ
  | [], _ => rfl
  | A :: Γ, h => by
    simp only [ggSymCtx, List.all_cons, Bool.and_eq_true] at h
    show ggRenSrt rn A :: ggRenCtx rn Γ = A :: Γ
    rw [ggRen_id_srt hrn A h.1, ggRen_id_ctx hrn Γ h.2]

theorem ggRen_id_decl (hrn : ∀ f, f < n → rn f = f) (D : Decl) (h : ggSymDecl n D = true) :
    ggRenDecl rn D = D := by
  cases D with
  | sort Δ =>
    simp only [ggRenDecl, ggRen_id_ctx hrn Δ h]
  | op Δ B =>
    simp only [ggSymDecl, Bool.and_eq_true] at h
    simp only [ggRenDecl, ggRen_id_ctx hrn Δ h.1, ggRen_id_srt hrn B h.2]
  | ax Δ l r A =>
    simp only [ggSymDecl, Bool.and_eq_true] at h
    simp only [ggRenDecl, ggRen_id_ctx hrn Δ h.1.1.1, ggRen_id_tm hrn l h.1.1.2,
      ggRen_id_tm hrn r h.1.2, ggRen_id_srt hrn A h.2]
  | sortAx Δ A B =>
    simp only [ggSymDecl, Bool.and_eq_true] at h
    simp only [ggRenDecl, ggRen_id_ctx hrn Δ h.1.1, ggRen_id_srt hrn A h.1.2,
      ggRen_id_srt hrn B h.2]

end

/-! ## The pushout presentation -/

/-- The renumbering of the symbols of `R = P ++ E₂` in the pushout: those of
`P` stay, those of `E₂` move past the `e` declarations of `E₁`. -/
def ggShift (p e : Nat) (f : Nat) : Nat := if f < p then f else f + e

/-- **The pushout** of `P ++ E₁ ← P → P ++ E₂`: `P ++ E₁` followed by `E₂`
with its own symbols renumbered. -/
def ggPush (P E1 E2 : Pres) : Pres :=
  (P ++ E1) ++ E2.map (ggRenDecl (ggShift P.length E1.length))

theorem ggTake_append {α : Type _} (L1 L2 : List α) (j : Nat) :
    (L1 ++ L2).take (L1.length + j) = L1 ++ L2.take j := by
  induction L1 with
  | nil => simp
  | cons a L ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show L.length + 1 + j = (L.length + j) + 1 by omega, List.take_succ_cons, ih]

theorem ggMap_take {α β : Type _} (f : α → β) : ∀ (L : List α) (j : Nat),
    (L.map f).take j = (L.take j).map f
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | a :: L, j + 1 => by
    rw [List.map_cons, List.take_succ_cons, List.take_succ_cons, List.map_cons, ggMap_take f L j]

theorem ggPush_take (P E1 E2 : Pres) (j : Nat) :
    (ggPush P E1 E2).take ((P ++ E1).length + j) = ggPush P E1 (E2.take j) := by
  unfold ggPush
  rw [ggTake_append, ggMap_take]

/-- The declarations of `P` use only the symbols of `P`, when `P ++ E` is
well formed. -/
theorem ggSymP_of_WF {P E : Pres} (h : (P ++ E).WF) :
    ∀ (k : Nat) (D : Decl), P[k]? = some D → ggSymDecl P.length D = true := by
  intro k D hk
  exact ggSymDecl_mono (Nat.le_of_lt (lt_of_getElem?_some hk)) D
    (ggSym_of_WF h k D (gm_get_append E hk))

/-- Every declaration of `P ++ E₂` is found, renamed, at its renumbered
position in the pushout. -/
theorem ggPush_lookup {P E1 E2 : Pres} (hsymP : ∀ (k : Nat) (D : Decl), P[k]? = some D → ggSymDecl P.length D = true) :
    ∀ (k : Nat) (D : Decl), (P ++ E2)[k]? = some D →
      (ggPush P E1 E2)[ggShift P.length E1.length k]? =
        some (ggRenDecl (ggShift P.length E1.length) D) := by
  intro k D hk
  rcases Nat.lt_or_ge k P.length with hkp | hkp
  · rw [List.getElem?_append_left hkp] at hk
    have hs : ggShift P.length E1.length k = k := by simp [ggShift, hkp]
    rw [hs, ggRen_id_decl (fun f hf => by simp [ggShift, hf]) D (hsymP k D hk)]
    unfold ggPush
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left hkp]
    exact hk
  · rw [List.getElem?_append_right hkp] at hk
    have hs : ggShift P.length E1.length k = k + E1.length := by
      simp [ggShift, Nat.not_lt.2 hkp]
    rw [hs]
    unfold ggPush
    rw [List.getElem?_append_right (by simp only [List.length_append]; omega), List.getElem?_map]
    have e : k + E1.length - (P ++ E1).length = k - P.length := by
      simp only [List.length_append]; omega
    rw [e, hk] <;> rfl

/-- **The pushout of two well-formed extensions is well formed.** -/
theorem ggPush_WF {P E1 E2 : Pres} (hQ : (P ++ E1).WF) (hR : (P ++ E2).WF) :
    (ggPush P E1 E2).WF := by
  intro k D hk
  rcases Nat.lt_or_ge k (P ++ E1).length with hkq | hkq
  · have hk' : (P ++ E1)[k]? = some D := by
      unfold ggPush at hk
      rwa [List.getElem?_append_left hkq] at hk
    have htake : (ggPush P E1 E2).take k = (P ++ E1).take k := by
      unfold ggPush
      exact List.take_append_of_le_length (Nat.le_of_lt hkq)
    rw [htake]
    exact hQ k D hk'
  · obtain ⟨j, rfl⟩ : ∃ j, k = (P ++ E1).length + j := ⟨k - (P ++ E1).length, by omega⟩
    have hk2 : (E2.map (ggRenDecl (ggShift P.length E1.length)))[j]? = some D := by
      unfold ggPush at hk
      rw [List.getElem?_append_right (by omega)] at hk
      simpa using hk
    rw [List.getElem?_map] at hk2
    cases hD0 : E2[j]? with
    | none => simp [hD0] at hk2
    | some D0 =>
      simp [hD0] at hk2
      subst hk2
      have hR' : (P ++ E2)[P.length + j]? = some D0 := by
        rw [List.getElem?_append_right (by omega)]
        simpa using hD0
      have hw := hR _ _ hR'
      rw [ggTake_append] at hw
      rw [ggPush_take]
      exact ggRen_declWF _ (ggPush_lookup (E1 := E1) (E2 := E2.take j) (ggSymP_of_WF hQ)) hw

/-! ## The two legs -/

/-- The morphism `R → S` induced by a renaming of symbols: each symbol `k` of
`R` to the symbol `rn k`, applied to its argument variables. -/
def ggRenIdM (R : Pres) (rn : Nat → Nat) : GmMorph :=
  (List.range R.length).map fun k => match R[k]? with
    | some D => gmIdImg (rn k) D
    | none => .none

section
variable {R S : Pres} {rn : Nat → Nat}

theorem ggRenIdM_get {k : Nat} {D : Decl} (h : R[k]? = some D) :
    (ggRenIdM R rn)[k]? = some (gmIdImg (rn k) D) := by
  simp [ggRenIdM, List.getElem?_range (lt_of_getElem?_some h), h]

theorem ggRenIdM_sortImg {k : Nat} {Δ : Ctx} (h : R[k]? = some (.sort Δ)) :
    gmSortImg (ggRenIdM R rn) k = ⟨rn k, gmIds Δ.length⟩ := by
  simp [gmSortImg, ggRenIdM_get h, gmIdImg]

theorem ggRenIdM_opImg {f : Nat} {Δ : Ctx} {B : Srt} (h : R[f]? = some (.op Δ B)) :
    gmOpImg (ggRenIdM R rn) f = .op (rn f) (gmIds Δ.length) := by
  simp [gmOpImg, ggRenIdM_get h, gmIdImg]

theorem ggRenIdM_shape : gmShape R (ggRenIdM R rn) = true := by
  simp only [gmShape, Bool.and_eq_true, beq_iff_eq]
  refine ⟨by simp [ggRenIdM], ?_⟩
  apply List.all_eq_true.2
  intro k hk
  obtain ⟨D, hD⟩ : ∃ D, R[k]? = some D := ⟨_, List.getElem?_eq_getElem (List.mem_range.1 hk)⟩
  simp only [hD, ggRenIdM_get hD]
  cases D <;> rfl

mutual
/-- **The induced morphism acts on terms as the renaming.** -/
theorem ggRenIdM_tm : ∀ t : Tm, gmArity R t = true → gmTm (ggRenIdM R rn) t = ggRenTm rn t
  | .var _, _ => by simp
  | .op f ts, h => by
    simp only [gmArity, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨Δ, B, hf, hl0⟩ := gmOpArity_some h1
    have hl : Δ.length = (ts.map (gmTm (ggRenIdM R rn))).length := by rw [List.length_map, hl0]
    rw [gmTm_op, ggRenIdM_opImg hf, gmInst_op, hl, gm_ids_inst, ggRenIdM_tmL ts h2, ggRenTm_op]
theorem ggRenIdM_tmL : ∀ ts : List Tm, gmArityL R ts = true →
    ts.map (gmTm (ggRenIdM R rn)) = ts.map (ggRenTm rn)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [gmArityL, Bool.and_eq_true] at h
    simp only [List.map_cons, ggRenIdM_tm t h.1, ggRenIdM_tmL ts h.2]
end

theorem ggRenIdM_srt (A : Srt) (h : gmAritySrt R A = true) :
    gmSrt (ggRenIdM R rn) A = ggRenSrt rn A := by
  obtain ⟨S, as⟩ := A
  simp only [gmAritySrt, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨Δ, hS, hl0⟩ := gmSortArity_some h1
  have hl : Δ.length = (as.map (gmTm (ggRenIdM R rn))).length := by rw [List.length_map, hl0]
  simp only [gmSrt, gmSrtInst, ggRenIdM_sortImg hS, ggRenSrt]
  rw [hl, gm_ids_inst, ggRenIdM_tmL as h2]

theorem ggRenIdM_ctx (Δ : Ctx) (h : Δ.all (gmAritySrt R) = true) :
    gmCtx (ggRenIdM R rn) Δ = ggRenCtx rn Δ := by
  simp only [gmCtx, ggRenCtx]
  exact List.map_congr_left fun A hA => ggRenIdM_srt A (List.all_eq_true.1 h A hA)

theorem ggRen_ids (rn : Nat → Nat) (n : Nat) : (gmIds n).map (ggRenTm rn) = gmIds n := by
  simp [gmIds]

/-- **A renaming that finds every declaration of a well-formed `R` in `S`
induces a well-formed morphism `R → S`**: its obligations are the renamed
obligations of the identity of `R`. -/
theorem ggRenIdM_WF (hR : R.WF)
    (hRS : ∀ (k : Nat) (D : Decl), R[k]? = some D → S[rn k]? = some (ggRenDecl rn D)) :
    gmWF R S (ggRenIdM R rn) := by
  refine ⟨ggRenIdM_shape, ?_⟩
  intro k D hk
  have hren := ggRen_derivable rn hRS ((gmIdM_WF hR).2 k D hk)
  have har := gm_arity_of_WF hR k D hk
  cases D with
  | sort Δ =>
    simp only [gmArityDecl] at har
    simp only [gmObl, gm_ctx_id Δ har, gm_id_sortImg hk, ggRenJ, ggRenSrt, ggRen_ids] at hren
    simp only [gmObl, ggRenIdM_ctx Δ har, ggRenIdM_sortImg hk]
    exact hren
  | op Δ B =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [gmObl, gm_ctx_id Δ har.1, gm_id_opImg hk, gm_id_srt _ B har.2, ggRenJ, ggRenTm_op,
      ggRen_ids] at hren
    simp only [gmObl, ggRenIdM_ctx Δ har.1, ggRenIdM_opImg hk, ggRenIdM_srt B har.2]
    exact hren
  | ax Δ l r A =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [gmObl, gm_ctx_id Δ har.1.1.1, gm_id_tm _ l har.1.1.2, gm_id_tm _ r har.1.2,
      gm_id_srt _ A har.2, ggRenJ] at hren
    simp only [gmObl, ggRenIdM_ctx Δ har.1.1.1, ggRenIdM_tm l har.1.1.2, ggRenIdM_tm r har.1.2,
      ggRenIdM_srt A har.2]
    exact hren
  | sortAx Δ A B =>
    simp only [gmArityDecl, Bool.and_eq_true] at har
    simp only [gmObl, gm_ctx_id Δ har.1.1, gm_id_srt _ A har.1.2, gm_id_srt _ B har.2,
      ggRenJ] at hren
    simp only [gmObl, ggRenIdM_ctx Δ har.1.1, ggRenIdM_srt A har.1.2, ggRenIdM_srt B har.2]
    exact hren

end

/-- `ι₁ : P ++ E₁ → S`, the identity of `P ++ E₁`. -/
def ggInl (P E1 : Pres) : GmMorph := gmIdM (P ++ E1)

/-- `ι₂ : P ++ E₂ → S`: each symbol to its renumbered symbol. -/
def ggInr (P E1 E2 : Pres) : GmMorph := ggRenIdM (P ++ E2) (ggShift P.length E1.length)

section
variable {P E1 E2 : Pres}

/-- **`ι₁` is well formed.** -/
theorem ggInl_WF (hQ : (P ++ E1).WF) : gmWF (P ++ E1) (ggPush P E1 E2) (ggInl P E1) :=
  gmIncl_WF hQ _

/-- **`ι₂` is well formed.** -/
theorem ggInr_WF (hQ : (P ++ E1).WF) (hR : (P ++ E2).WF) :
    gmWF (P ++ E2) (ggPush P E1 E2) (ggInr P E1 E2) :=
  ggRenIdM_WF hR (ggPush_lookup (ggSymP_of_WF hQ))

/-- **`ι₂` acts on terms of `P ++ E₂` as the renumbering.** -/
theorem ggInr_tm (t : Tm) (h : gmArity (P ++ E2) t = true) :
    gmTm (ggInr P E1 E2) t = ggRenTm (ggShift P.length E1.length) t :=
  ggRenIdM_tm t h

theorem ggInr_srt (A : Srt) (h : gmAritySrt (P ++ E2) A = true) :
    gmSrt (ggInr P E1 E2) A = ggRenSrt (ggShift P.length E1.length) A :=
  ggRenIdM_srt A h

/-- **The square commutes** on terms: `ι₁ ∘ F` and `ι₂ ∘ G` agree on every term
with the arities of `P`, `F` and `G` being the inclusions of `P`. -/
theorem ggPush_comm_tm (t : Tm) (h : gmArity P t = true) :
    gmTm (ggInl P E1) (gmTm (gmIdM P) t) = gmTm (ggInr P E1 E2) (gmTm (gmIdM P) t) := by
  rw [gm_id_tm P t h, ggInl,
    gm_id_tm _ t (gm_arity_mono (fun _ _ hk => gm_get_append E1 hk) t h),
    ggInr_tm t (gm_arity_mono (fun _ _ hk => gm_get_append E2 hk) t h),
    ggRen_id_tm (fun f hf => by simp [ggShift, hf]) t (ggSym_of_arity t h)]

/-- The square commutes on sorts. -/
theorem ggPush_comm_srt (A : Srt) (h : gmAritySrt P A = true) :
    gmSrt (ggInl P E1) (gmSrt (gmIdM P) A) = gmSrt (ggInr P E1 E2) (gmSrt (gmIdM P) A) := by
  rw [gm_id_srt P A h, ggInl,
    gm_id_srt _ A (gm_aritySrt_mono (fun _ _ hk => gm_get_append E1 hk) A h),
    ggInr_srt A (gm_aritySrt_mono (fun _ _ hk => gm_get_append E2 hk) A h),
    ggRen_id_srt (fun f hf => by simp [ggShift, hf]) A (ggSymSrt_of_arity A h)]

end

/-! ## The morphism side: copairing -/

section
variable {F G : GmMorph} {rn : Nat → Nat} {n : Nat}

mutual
/-- If `F` has at `rn j` the image `G` has at `j`, for every symbol `j < n`,
then `F` translates a renamed term as `G` translates the term. -/
theorem ggTm_transfer (hFG : ∀ j, j < n → F[rn j]? = G[j]?) : ∀ t : Tm,
    ggSymTm n t = true → gmTm F (ggRenTm rn t) = gmTm G t
  | .var _, _ => by simp
  | .op f ts, h => by
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : gmOpImg F (rn f) = gmOpImg G f := by simp only [gmOpImg, hFG f h.1]
    rw [ggRenTm_op, gmTm_op, gmTm_op, e, ggTmL_transfer hFG ts h.2]
theorem ggTmL_transfer (hFG : ∀ j, j < n → F[rn j]? = G[j]?) : ∀ ts : List Tm,
    ggSymTmL n ts = true → (ts.map (ggRenTm rn)).map (gmTm F) = ts.map (gmTm G)
  | [], _ => rfl
  | t :: ts, h => by
    simp only [ggSymTmL, Bool.and_eq_true] at h
    simp only [List.map_cons, ggTm_transfer hFG t h.1, ggTmL_transfer hFG ts h.2]
end

theorem ggSrt_transfer (hFG : ∀ j, j < n → F[rn j]? = G[j]?) (A : Srt) (h : ggSymSrt n A = true) :
    gmSrt F (ggRenSrt rn A) = gmSrt G A := by
  simp only [ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at h
  have e : gmSortImg F (rn A.sym) = gmSortImg G A.sym := by simp only [gmSortImg, hFG A.sym h.1]
  simp only [gmSrt, ggRenSrt]
  rw [e, ggTmL_transfer hFG A.args h.2]

theorem ggCtx_transfer (hFG : ∀ j, j < n → F[rn j]? = G[j]?) (Δ : Ctx) (h : ggSymCtx n Δ = true) :
    gmCtx F (ggRenCtx rn Δ) = gmCtx G Δ := by
  simp only [gmCtx, ggRenCtx, List.map_map]
  exact List.map_congr_left fun A hA => ggSrt_transfer hFG A (List.all_eq_true.1 h A hA)

/-- The obligations transfer along the renaming. -/
theorem ggObl_transfer (hFG : ∀ j, j < n → F[rn j]? = G[j]?) (k : Nat) (hk : k < n) (D : Decl)
    (hD : ggSymDecl n D = true) : gmObl F (rn k) (ggRenDecl rn D) = gmObl G k D := by
  have eS : gmSortImg F (rn k) = gmSortImg G k := by simp only [gmSortImg, hFG k hk]
  have eO : gmOpImg F (rn k) = gmOpImg G k := by simp only [gmOpImg, hFG k hk]
  cases D with
  | sort Δ =>
    simp only [ggSymDecl] at hD
    simp only [gmObl, ggRenDecl, ggCtx_transfer hFG Δ hD, eS]
  | op Δ B =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [gmObl, ggRenDecl, ggCtx_transfer hFG Δ hD.1, eO, ggSrt_transfer hFG B hD.2]
  | ax Δ l r A =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [gmObl, ggRenDecl, ggCtx_transfer hFG Δ hD.1.1.1, ggTm_transfer hFG l hD.1.1.2,
      ggTm_transfer hFG r hD.1.2, ggSrt_transfer hFG A hD.2]
  | sortAx Δ A B =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [gmObl, ggRenDecl, ggCtx_transfer hFG Δ hD.1.1, ggSrt_transfer hFG A hD.1.2,
      ggSrt_transfer hFG B hD.2]

end

theorem ggImgKind_ren (rn : Nat → Nat) (D : Decl) (I : GmImg) :
    gmImgKind (ggRenDecl rn D) I = gmImgKind D I := by
  cases D <;> cases I <;> rfl

theorem ggShape_length {P : Pres} {F : GmMorph} (h : gmShape P F = true) : F.length = P.length := by
  simp only [gmShape, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem ggPush_get_inl {P E1 E2 : Pres} {k : Nat} (hk : k < (P ++ E1).length) :
    (ggPush P E1 E2)[k]? = (P ++ E1)[k]? := by
  unfold ggPush
  rw [List.getElem?_append_left hk]

theorem ggPush_get_inr {P E1 E2 : Pres} {j : Nat} {D : Decl}
    (h : (ggPush P E1 E2)[(P ++ E1).length + j]? = some D) :
    ∃ D0, (P ++ E2)[P.length + j]? = some D0 ∧ D = ggRenDecl (ggShift P.length E1.length) D0 := by
  unfold ggPush at h
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map] at h
  cases hD0 : E2[j]? with
  | none => simp [hD0] at h
  | some D0 =>
    simp [hD0] at h
    refine ⟨D0, ?_, h.symm⟩
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hD0

/-- **The copairing** `[H₁, H₂] : S → T` of `H₁ : P ++ E₁ → T` and
`H₂ : P ++ E₂ → T`: the images of `H₁` at the positions of `P ++ E₁`, then
those of `H₂` at the positions of `E₂`. -/
def ggCopair (P E1 : Pres) (H1 H2 : GmMorph) : GmMorph :=
  H1.take (P ++ E1).length ++ H2.drop P.length

section
variable {P E1 E2 T : Pres} {H1 H2 : GmMorph}

theorem ggCopair_get_inl (hl : H1.length = (P ++ E1).length) {k : Nat}
    (hk : k < (P ++ E1).length) : (ggCopair P E1 H1 H2)[k]? = H1[k]? := by
  unfold ggCopair
  have hlt : (H1.take (P ++ E1).length).length = (P ++ E1).length := by
    rw [List.length_take, hl, Nat.min_self]
  rw [List.getElem?_append_left (by rw [hlt]; exact hk), List.getElem?_take_of_lt hk]

theorem ggCopair_get_inr (hl : H1.length = (P ++ E1).length) (j : Nat) :
    (ggCopair P E1 H1 H2)[(P ++ E1).length + j]? = H2[P.length + j]? := by
  unfold ggCopair
  have hlt : (H1.take (P ++ E1).length).length = (P ++ E1).length := by
    rw [List.length_take, hl, Nat.min_self]
  rw [List.getElem?_append_right (by rw [hlt]; omega), hlt, Nat.add_sub_cancel_left,
    List.getElem?_drop]

theorem ggCopair_get_shift (hl : H1.length = (P ++ E1).length)
    (hag : ∀ j, j < P.length → H1[j]? = H2[j]?) :
    ∀ j, j < (P ++ E2).length →
      (ggCopair P E1 H1 H2)[ggShift P.length E1.length j]? = H2[j]? := by
  intro j _
  by_cases hjp : j < P.length
  · have hs : ggShift P.length E1.length j = j := by simp [ggShift, hjp]
    rw [hs, ggCopair_get_inl hl (by simp only [List.length_append]; omega), hag j hjp]
  · have hs : ggShift P.length E1.length j = (P ++ E1).length + (j - P.length) := by
      simp only [ggShift, hjp, List.length_append, ↓reduceIte]; omega
    rw [hs, ggCopair_get_inr hl, show P.length + (j - P.length) = j by omega]

/-- **The copairing is a well-formed morphism** `S → T`, for well-formed
morphisms `H₁`, `H₂` that have the same images on the symbols of `P`. -/
theorem ggCopair_WF (hQ : (P ++ E1).WF) (hR : (P ++ E2).WF) (h1 : gmWF (P ++ E1) T H1)
    (h2 : gmWF (P ++ E2) T H2) (hag : ∀ j, j < P.length → H1[j]? = H2[j]?) :
    gmWF (ggPush P E1 E2) T (ggCopair P E1 H1 H2) := by
  have hl1 := ggShape_length h1.1
  have hl2 := ggShape_length h2.1
  have hFG1 : ∀ j, j < (P ++ E1).length → (ggCopair P E1 H1 H2)[id j]? = H1[j]? :=
    fun j hj => ggCopair_get_inl hl1 hj
  have hFG2 := ggCopair_get_shift (E2 := E2) hl1 hag
  refine ⟨?_, ?_⟩
  · simp only [gmShape, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · simp only [ggCopair, ggPush, List.length_append, List.length_take, List.length_drop,
        List.length_map] at hl1 hl2 ⊢
      omega
    · apply List.all_eq_true.2
      intro k hk
      have hk' := List.mem_range.1 hk
      obtain ⟨D, hD⟩ : ∃ D, (ggPush P E1 E2)[k]? = some D := ⟨_, List.getElem?_eq_getElem hk'⟩
      rcases Nat.lt_or_ge k (P ++ E1).length with hkq | hkq
      · have hD' : (P ++ E1)[k]? = some D := by rw [← ggPush_get_inl hkq]; exact hD
        obtain ⟨I, hI, hK⟩ := gmShape_get h1.1 hD'
        rw [hD, ggCopair_get_inl hl1 hkq, hI]
        exact hK
      · obtain ⟨j, rfl⟩ : ∃ j, k = (P ++ E1).length + j := ⟨k - (P ++ E1).length, by omega⟩
        obtain ⟨D0, hR', hDe⟩ := ggPush_get_inr hD
        obtain ⟨I, hI, hK⟩ := gmShape_get h2.1 hR'
        rw [hD, ggCopair_get_inr hl1, hI, hDe]
        show gmImgKind (ggRenDecl (ggShift P.length E1.length) D0) I = true
        rw [ggImgKind_ren]
        exact hK
  · intro k D hk
    rcases Nat.lt_or_ge k (P ++ E1).length with hkq | hkq
    · have hD' : (P ++ E1)[k]? = some D := by rw [← ggPush_get_inl hkq]; exact hk
      have hsym : ggSymDecl (P ++ E1).length D = true :=
        ggSymDecl_mono (Nat.le_of_lt hkq) D (ggSym_of_WF hQ k D hD')
      have e := ggObl_transfer hFG1 k hkq D hsym
      rw [ggRen_id_decl (rn := id) (fun _ _ => rfl) D hsym] at e
      have := h1.2 k D hD'
      rw [← e] at this
      exact this
    · obtain ⟨j, rfl⟩ : ∃ j, k = (P ++ E1).length + j := ⟨k - (P ++ E1).length, by omega⟩
      obtain ⟨D0, hR', rfl⟩ := ggPush_get_inr hk
      have hlt : P.length + j < (P ++ E2).length := lt_of_getElem?_some hR'
      have hsym : ggSymDecl (P ++ E2).length D0 = true :=
        ggSymDecl_mono (Nat.le_of_lt hlt) D0 (ggSym_of_WF hR _ D0 hR')
      have e := ggObl_transfer hFG2 (P.length + j) hlt D0 hsym
      have hs : ggShift P.length E1.length (P.length + j) = (P ++ E1).length + j := by
        simp only [ggShift, List.length_append]
        split <;> omega
      rw [hs] at e
      rw [e]
      exact h2.2 _ D0 hR'

/-- **The copairing composed with `ι₁` is `H₁`**, on terms of `P ++ E₁`. -/
theorem ggCopair_inl (hl : H1.length = (P ++ E1).length) (t : Tm)
    (ht : gmArity (P ++ E1) t = true) :
    gmTm (ggCopair P E1 H1 H2) (gmTm (ggInl P E1) t) = gmTm H1 t := by
  rw [ggInl, gm_id_tm _ t ht]
  have e := ggTm_transfer (rn := id) (fun j hj => ggCopair_get_inl (H2 := H2) hl hj) t
    (ggSym_of_arity t ht)
  rwa [ggRen_id_tm (rn := id) (fun _ _ => rfl) t (ggSym_of_arity t ht)] at e

/-- **The copairing composed with `ι₂` is `H₂`**, on terms of `P ++ E₂`. -/
theorem ggCopair_inr (hl : H1.length = (P ++ E1).length)
    (hag : ∀ j, j < P.length → H1[j]? = H2[j]?) (t : Tm) (ht : gmArity (P ++ E2) t = true) :
    gmTm (ggCopair P E1 H1 H2) (gmTm (ggInr P E1 E2) t) = gmTm H2 t := by
  rw [ggInr_tm t ht]
  exact ggTm_transfer (ggCopair_get_shift hl hag) t (ggSym_of_arity t ht)

/-- A morphism out of the pushout is determined by its images: the copairing
is the only list of images that has the images of `H₁` at the positions of
`P ++ E₁` and those of `H₂` at the renumbered positions of `E₂`. -/
theorem ggCopair_unique (hl : H1.length = (P ++ E1).length) {H : GmMorph}
    (hH1 : ∀ k, k < (P ++ E1).length → H[k]? = H1[k]?)
    (hH2 : ∀ j, H[(P ++ E1).length + j]? = H2[P.length + j]?) :
    H = ggCopair P E1 H1 H2 := by
  apply List.ext_getElem?
  intro k
  rcases Nat.lt_or_ge k (P ++ E1).length with hk | hk
  · rw [hH1 k hk, ggCopair_get_inl hl hk]
  · obtain ⟨j, rfl⟩ : ∃ j, k = (P ++ E1).length + j := ⟨k - (P ++ E1).length, by omega⟩
    rw [hH2 j, ggCopair_get_inr hl j]

end

/-! ## Models: restriction and gluing -/

section
variable {V : Type u} [Inhabited V]

/-- **A model of the pushout restricts to a compatible pair**: its
restrictions along `ι₁` and `ι₂` are models of `P ++ E₁` and `P ++ E₂` that
interpret every symbol of `P` in the same way. -/
theorem ggPush_restrict {P E1 E2 : Pres} {M : Model V} (hQ : (P ++ E1).WF) (hR : (P ++ E2).WF)
    (hM : M.IsModel (ggPush P E1 E2)) :
    (gmModel (ggInl P E1) M).IsModel (P ++ E1) ∧ (gmModel (ggInr P E1 E2) M).IsModel (P ++ E2) ∧
      ∀ k, k < P.length → (gmModel (ggInl P E1) M).rel k = (gmModel (ggInr P E1 E2) M).rel k ∧
        (gmModel (ggInl P E1) M).op k = (gmModel (ggInr P E1 E2) M).op k := by
  have hS := Pres.scoped_of_WF (ggPush_WF hQ hR)
  refine ⟨gm_isModel hS (ggInl_WF hQ) hM, gm_isModel hS (ggInr_WF hQ hR) hM, ?_⟩
  intro k hk
  obtain ⟨D, hD⟩ : ∃ D, P[k]? = some D := ⟨_, List.getElem?_eq_getElem hk⟩
  have h1 : (ggInl P E1)[k]? = some (gmIdImg k D) := gmIdM_get (gm_get_append E1 hD)
  have h2 : (ggInr P E1 E2)[k]? = some (gmIdImg k D) := by
    unfold ggInr
    rw [ggRenIdM_get (gm_get_append E2 hD)]
    simp [ggShift, hk]
  have e1 : gmSortImg (ggInl P E1) k = gmSortImg (ggInr P E1 E2) k := by
    simp only [gmSortImg, h1, h2]
  have e2 : gmOpImg (ggInl P E1) k = gmOpImg (ggInr P E1 E2) k := by
    simp only [gmOpImg, h1, h2]
  exact ⟨by simp only [gmModel, e1], by simp only [gmModel, e2]⟩

/-- **Gluing** two models: symbols below `q` are read in `M₁`, the others in
`M₂`, `e` places back. -/
def ggGlue (q e : Nat) (M1 M2 : Model V) : Model V where
  rel k := if k < q then M1.rel k else M2.rel (k - e)
  op k := if k < q then M1.op k else M2.op (k - e)

/-! ### Transfer of model conditions along a renaming -/

mutual
theorem ggRen_ev (M M' : Model V) (rn : Nat → Nat) (n : Nat)
    (hag : ∀ j, j < n → M'.rel (rn j) = M.rel j ∧ M'.op (rn j) = M.op j) : ∀ t : Tm, ggSymTm n t = true → ∀ ρ : List V,
    M'.ev ρ (ggRenTm rn t) = M.ev ρ t
  | .var _, _, ρ => by simp
  | .op f ts, h, ρ => by
    rw [ggSymTm_op, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ggRenTm_op, Model.ev_op, Model.ev_op, (hag f h.1).2, ggRen_evL M M' rn n hag ts h.2 ρ]
theorem ggRen_evL (M M' : Model V) (rn : Nat → Nat) (n : Nat)
    (hag : ∀ j, j < n → M'.rel (rn j) = M.rel j ∧ M'.op (rn j) = M.op j) : ∀ ts : List Tm, ggSymTmL n ts = true → ∀ ρ : List V,
    M'.evL ρ (ts.map (ggRenTm rn)) = M.evL ρ ts
  | [], _, ρ => by simp
  | t :: ts, h, ρ => by
    simp only [ggSymTmL, Bool.and_eq_true] at h
    rw [List.map_cons, Model.evL_cons, Model.evL_cons, ggRen_ev M M' rn n hag t h.1 ρ,
      ggRen_evL M M' rn n hag ts h.2 ρ]
end

theorem ggRen_srel (M M' : Model V) (rn : Nat → Nat) (n : Nat)
    (hag : ∀ j, j < n → M'.rel (rn j) = M.rel j ∧ M'.op (rn j) = M.op j) (A : Srt) (hA : ggSymSrt n A = true) :
    ∀ ρ : List V, M'.srel (ggRenSrt rn A) ρ = M.srel A ρ := by
  intro ρ
  simp only [ggSymSrt, Bool.and_eq_true, decide_eq_true_eq] at hA
  simp only [Model.srel, ggRenSrt]
  rw [(hag A.sym hA.1).1, ggRen_evL M M' rn n hag A.args hA.2 ρ]

theorem ggRen_argsRel (M M' : Model V) (rn : Nat → Nat) (n : Nat)
    (hag : ∀ j, j < n → M'.rel (rn j) = M.rel j ∧ M'.op (rn j) = M.op j) : ∀ Δ : Ctx, ggSymCtx n Δ = true → ∀ η xs ys : List V,
    (M'.argsRel (ggRenCtx rn Δ) η xs ys ↔ M.argsRel Δ η xs ys)
  | [], _, η, xs, ys => by cases xs <;> cases ys <;> simp [Model.argsRel, ggRenCtx]
  | A :: Δ, h, η, xs, ys => by
    simp only [ggSymCtx, List.all_cons, Bool.and_eq_true] at h
    cases xs with
    | nil => cases ys <;> simp [Model.argsRel, ggRenCtx]
    | cons x xs =>
      cases ys with
      | nil => simp [Model.argsRel, ggRenCtx]
      | cons y ys =>
        show M'.argsRel (ggRenSrt rn A :: ggRenCtx rn Δ) η (x :: xs) (y :: ys) ↔ _
        rw [Model.argsRel_cons_cons, Model.argsRel_cons_cons, ggRen_srel M M' rn n hag A h.1,
          ggRen_argsRel M M' rn n hag Δ h.2 η xs ys]

/-- **A declaration's condition moves along a renaming** that matches the two
models on its symbols. -/
theorem ggRen_declHolds (M M' : Model V) (rn : Nat → Nat) (n : Nat)
    (hag : ∀ j, j < n → M'.rel (rn j) = M.rel j ∧ M'.op (rn j) = M.op j) (k : Nat) (hk : k < n) (D : Decl) (hD : ggSymDecl n D = true) :
    M'.DeclHolds (rn k) (ggRenDecl rn D) ↔ M.DeclHolds k D := by
  cases D with
  | sort Δ =>
    simp only [ggSymDecl] at hD
    simp only [Model.DeclHolds, ggRenDecl, Model.envRel, ggRen_argsRel M M' rn n hag Δ hD,
      (hag k hk).1]
  | op Δ B =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [Model.DeclHolds, ggRenDecl, Model.envRel, ggRen_argsRel M M' rn n hag Δ hD.1,
      ggRen_srel M M' rn n hag B hD.2, (hag k hk).2]
  | ax Δ l r A =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [Model.DeclHolds, ggRenDecl, Model.envRel, ggRen_argsRel M M' rn n hag Δ hD.1.1.1,
      ggRen_srel M M' rn n hag A hD.2, ggRen_ev M M' rn n hag l hD.1.1.2,
      ggRen_ev M M' rn n hag r hD.1.2]
  | sortAx Δ A B =>
    simp only [ggSymDecl, Bool.and_eq_true] at hD
    simp only [Model.DeclHolds, ggRenDecl, Model.envRel, ggRen_argsRel M M' rn n hag Δ hD.1.1,
      ggRen_srel M M' rn n hag A hD.1.2, ggRen_srel M M' rn n hag B hD.2]


/-! ### Gluing -/

omit [Inhabited V] in
/-- The glued model agrees with `M₁` on the symbols of `P ++ E₁`. -/
theorem ggGlue_inl {q e : Nat} {M1 M2 : Model V} {k : Nat} (hk : k < q) :
    (ggGlue q e M1 M2).rel k = M1.rel k ∧ (ggGlue q e M1 M2).op k = M1.op k := by
  simp [ggGlue, hk]

omit [Inhabited V] in
/-- The glued model agrees, along the renumbering, with `M₂` on the symbols of
`P ++ E₂`, when `M₁` and `M₂` agree on the symbols of `P`. -/
theorem ggGlue_inr {P E1 E2 : Pres} {M1 M2 : Model V}
    (hag : ∀ k, k < P.length → M1.rel k = M2.rel k ∧ M1.op k = M2.op k) {k : Nat}
    (_hk : k < (P ++ E2).length) :
    (ggGlue (P ++ E1).length E1.length M1 M2).rel (ggShift P.length E1.length k) = M2.rel k ∧
      (ggGlue (P ++ E1).length E1.length M1 M2).op (ggShift P.length E1.length k) = M2.op k := by
  by_cases hkp : k < P.length
  · have hs : ggShift P.length E1.length k = k := by simp [ggShift, hkp]
    have hq : k < (P ++ E1).length := by simp only [List.length_append]; omega
    rw [hs]
    simp only [ggGlue, hq, ↓reduceIte]
    exact hag k hkp
  · have hs : ggShift P.length E1.length k = k + E1.length := by simp [ggShift, hkp]
    rw [hs]
    simp [ggGlue, hkp]

/-- **A compatible pair glues to a model of the pushout**: a model of
`P ++ E₁` and a model of `P ++ E₂` that agree on the symbols of `P` give a
model of `ggPush P E₁ E₂`. -/
theorem ggGlue_isModel {P E1 E2 : Pres} {M1 M2 : Model V} (hQ : (P ++ E1).WF) (hR : (P ++ E2).WF)
    (hM1 : M1.IsModel (P ++ E1)) (hM2 : M2.IsModel (P ++ E2))
    (hag : ∀ k, k < P.length → M1.rel k = M2.rel k ∧ M1.op k = M2.op k) :
    (ggGlue (P ++ E1).length E1.length M1 M2).IsModel (ggPush P E1 E2) where
  symm := by
    intro S as x y h
    by_cases hS : S < (P ++ E1).length
    · simp only [ggGlue, hS, ↓reduceIte] at h ⊢
      exact hM1.symm _ _ _ _ h
    · simp only [ggGlue, hS, ↓reduceIte] at h ⊢
      exact hM2.symm _ _ _ _ h
  trans := by
    intro S as x y z h1 h2
    by_cases hS : S < (P ++ E1).length
    · simp only [ggGlue, hS, ↓reduceIte] at h1 h2 ⊢
      exact hM1.trans _ _ _ _ _ h1 h2
    · simp only [ggGlue, hS, ↓reduceIte] at h1 h2 ⊢
      exact hM2.trans _ _ _ _ _ h1 h2
  decl := by
    intro k D hk
    by_cases hkq : k < (P ++ E1).length
    · have hk' : (P ++ E1)[k]? = some D := by
        unfold ggPush at hk
        rwa [List.getElem?_append_left hkq] at hk
      have hag1 : ∀ j, j < (P ++ E1).length →
          (ggGlue (P ++ E1).length E1.length M1 M2).rel (id j) = M1.rel j ∧
            (ggGlue (P ++ E1).length E1.length M1 M2).op (id j) = M1.op j :=
        fun j hj => ggGlue_inl hj
      have hsym : ggSymDecl (P ++ E1).length D = true :=
        ggSymDecl_mono (Nat.le_of_lt hkq) D (ggSym_of_WF hQ k D hk')
      have e := ggRen_declHolds M1 (ggGlue (P ++ E1).length E1.length M1 M2) id _ hag1 k hkq D hsym
      rw [ggRen_id_decl (rn := id) (fun _ _ => rfl) D hsym] at e
      exact e.2 (hM1.decl k D hk')
    · obtain ⟨j, rfl⟩ : ∃ j, k = (P ++ E1).length + j := ⟨k - (P ++ E1).length, by omega⟩
      have hk2 : (E2.map (ggRenDecl (ggShift P.length E1.length)))[j]? = some D := by
        unfold ggPush at hk
        rw [List.getElem?_append_right (by omega)] at hk
        simpa using hk
      rw [List.getElem?_map] at hk2
      cases hD0 : E2[j]? with
      | none => simp [hD0] at hk2
      | some D0 =>
        simp [hD0] at hk2
        subst hk2
        have hR' : (P ++ E2)[P.length + j]? = some D0 := by
          rw [List.getElem?_append_right (by omega)]
          simpa using hD0
        have hlt : P.length + j < (P ++ E2).length := lt_of_getElem?_some hR'
        have hsym : ggSymDecl (P ++ E2).length D0 = true :=
          ggSymDecl_mono (Nat.le_of_lt hlt) D0 (ggSym_of_WF hR _ D0 hR')
        have e := ggRen_declHolds M2 (ggGlue (P ++ E1).length E1.length M1 M2)
          (ggShift P.length E1.length) _ (fun j' hj' => ggGlue_inr hag hj') (P.length + j) hlt
          D0 hsym
        have hs : ggShift P.length E1.length (P.length + j) = (P ++ E1).length + j := by
          simp only [ggShift, List.length_append]
          split <;> omega
        rw [hs] at e
        exact e.2 (hM2.decl _ D0 hR')

end

end Gat
end TreeCalculus
