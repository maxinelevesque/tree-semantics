/-
# Data migration beyond Δ: examples

Worked examples for `GatMigHom` (homomorphisms and Δ_F on them),
`GatMigSigma` (Σ_F along an extension by equations) and `GatMigPush`
(pushouts of extensions), on monoids, commutative monoids and groups.

**Homomorphisms.** Doubling `n ↦ 2n` is a homomorphism of the group
`(ℤ, +, 0, -)` to itself (`dbl_hom`); Δ along the inclusion of monoids into
groups makes it a homomorphism of the restricted monoids (`dbl_mon`). Adding
one is not a homomorphism (`succ_not_hom`), so the conditions are not empty.

**Σ_F.** Commutative monoids are monoids extended by the equation
`x y = y x` (`cmonE`); the extension is simply sorted and by an equation
between terms of monoids (`cmon_simple`, `cmon_ext`). The free monoid on `ℕ`
(lists under concatenation, `freeMon`) is a monoid; `Σ_F` of it identifies
`[1, 2]` with `[2, 1]` (`free_comm`) and does not identify `[1]` with `[2]`
(`free_not_collapse`), which follows from the adjunction: the sum of a list is
a homomorphism of monoids to `(ℕ, +, 0)` (`sum_hom`), which is commutative, so
it is a homomorphism out of `Σ_F` (`sigma_sum`, `ggQuot_hom`).

**Pushout.** Merging commutative monoids and groups over monoids gives
abelian groups (`abGrp`, `abGrp_eq`: the inverse moves from symbol 6 to 7),
well formed by the general theorem (`abGrp_wf`) and, independently, accepted
by the checker (`abGrp_check`). Both legs are well formed, the square commutes
as data (`square_data`), the copairing of the legs is the identity
(`copair_id`, `copair_wf`), commutativity moves along `ι₁` (`comm_ab`) and the
left-inverse law along `ι₂` (`linv_ab`, with the inverse renumbered:
`inr_linv`). A judgement that uses both legs, `x, y ⊢ (x y) x⁻¹ = y`, has a
derivation accepted by the checker in the pushout (`merged_check`). The
integers, as a commutative monoid and as a group, glue to a model of the
pushout (`intAb_model`) whose symbol 7 is negation (`intAb_inv`).

* `dbl_hom`, **`dbl_mon`**, `succ_not_hom`
* `cmonE`, `cmon_wf`, `cmon_simple`, `cmon_ext`, `freeMon`, `freeMon_model`, `natAdd`,
  `natAdd_model`, `sum_hom`, `sum_hom'`, **`sigma_sum`**, **`free_comm`**, **`free_not_collapse`**,
  `free_unit`
* `grpE`, `grp_eq`, `abGrp`, **`abGrp_eq`**, **`abGrp_wf`**, `abGrp_check`, `inl_wf`, `inr_wf`,
  **`square_data`**, `copair_id`, `copair_wf`, `comm_ab`, `linv_ab`, `inr_linv`,
  **`merged_check`**, `intGrp_cmon`,
  **`intAb_model`**, `intAb_inv`

Not proved here. That `(x y) x⁻¹ = y` is not derivable in groups alone (that
needs a non-abelian model); that `Σ_F` of the free monoid is exactly the free
commutative monoid (that related lists are permutations of each other).
-/
import TreeCalculus.GatMigSigma
import TreeCalculus.GatMigPush
import TreeCalculus.GatMorphExamples

namespace TreeCalculus
namespace Gat
namespace GgExamples

open Examples

/-! ## Homomorphisms: doubling in ℤ -/

/-- **Doubling is a group homomorphism** of `(ℤ, +, 0, -)`. -/
theorem dbl_hom : ggSetIsHom GmExamples.Grp.pres GmExamples.Grp.intGrp GmExamples.Grp.intGrp
    (fun n => 2 * n) := by
  refine ⟨?_, ?_⟩
  · intro S Δ _ ρ _ x hx
    simpa [GmExamples.Grp.intGrp] using hx
  · intro f Δ B hf ρ hρ
    rcases f with _ | _ | _ | _ | _ | _ | _ | _ | _ | f <;>
      simp [GmExamples.Grp.pres, Mon.pres] at hf
    all_goals
      obtain ⟨rfl, rfl⟩ := hf
      rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, ρ⟩⟩⟩ <;>
        simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel,
          GmExamples.Grp.intGrp, Mon.M] at hρ ⊢ <;> omega

/-- **Δ along the inclusion of monoids into groups**: doubling is a
homomorphism of the restricted monoids (`ggSetIsHom_gm`). -/
theorem dbl_mon : ggSetIsHom Mon.pres (gmSetModel GmExamples.Grp.incl GmExamples.Grp.intGrp)
    (gmSetModel GmExamples.Grp.incl GmExamples.Grp.intGrp) (fun n => 2 * n) :=
  ggSetIsHom_gm Mon.pres_wf GmExamples.Grp.pres_wf GmExamples.Grp.incl_wf
    GmExamples.Grp.intGrp_model GmExamples.Grp.intGrp_model dbl_hom

/-- Adding one is not a homomorphism: it does not preserve the unit. -/
theorem succ_not_hom :
    ¬ ggSetIsHom GmExamples.Grp.pres GmExamples.Grp.intGrp GmExamples.Grp.intGrp (fun n => n + 1) := by
  intro h
  have := h.2 1 [] Mon.M rfl [] trivial
  simp [GmExamples.Grp.intGrp] at this

/-! ## Σ_F: the commutative quotient of a free monoid -/

/-- Commutativity, the extension of monoids to commutative monoids. -/
def cmonE : Pres := [.ax [Mon.M, Mon.M] (Mon.mul (v 0) (v 1)) (Mon.mul (v 1) (v 0)) Mon.M]

theorem cmon_wf : (Mon.pres ++ cmonE).WF :=
  checkPres_sound (dss := autoPres (Mon.pres ++ cmonE)) (by decide +kernel)

theorem cmon_simple : ggSimple (Mon.pres ++ cmonE) = true := by decide +kernel

/-- Commutativity is an equation between terms of monoids. -/
theorem cmon_ext : ggEqExt Mon.pres cmonE := by
  intro D hD
  simp only [cmonE, List.mem_singleton] at hD
  subst hD
  exact ⟨_, _, _, _, rfl,
    check_sound (tmD Mon.pres [Mon.M, Mon.M] (Mon.mul (v 0) (v 1))) (by decide +kernel),
    check_sound (tmD Mon.pres [Mon.M, Mon.M] (Mon.mul (v 1) (v 0))) (by decide +kernel)⟩

/-- The free monoid on `ℕ`: lists under concatenation. -/
def freeMon : SetModel (List Nat) where
  mem S _ _ := S = 0
  op f as := match f, as with
    | 2, [a, b] => a ++ b
    | _, _ => []

theorem freeMon_model : freeMon.IsModel Mon.pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [Mon.pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, ρ⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, freeMon,
           Mon.M, Mon.e, Mon.mul, v] at hρ ⊢)

/-- The commutative monoid `(ℕ, +, 0)`. -/
def natAdd : SetModel Nat where
  mem S _ _ := S = 0
  op f as := match f, as with
    | 2, [a, b] => a + b
    | _, _ => 0

theorem natAdd_model : natAdd.IsModel (Mon.pres ++ cmonE) := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [cmonE, Mon.pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, ρ⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, natAdd,
           Mon.M, Mon.e, Mon.mul, v] at hρ ⊢ <;> omega)

/-- **The sum of a list is a homomorphism of monoids** `freeMon → (ℕ, +, 0)`. -/
theorem sum_hom : ggSetIsHom Mon.pres freeMon natAdd List.sum := by
  refine ⟨?_, ?_⟩
  · intro S Δ _ ρ _ x hx
    simpa [freeMon, natAdd] using hx
  · intro f Δ B hf ρ hρ
    rcases f with _ | _ | _ | _ | _ | _ | f <;> simp [Mon.pres] at hf
    all_goals
      obtain ⟨rfl, rfl⟩ := hf
      rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, ρ⟩⟩⟩ <;>
        simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, freeMon,
          natAdd, Mon.M] at hρ ⊢

theorem sum_hom' : ggIsHom Mon.pres freeMon.toModel natAdd.toModel List.sum :=
  (ggSetIsHom_iff Mon.pres_wf freeMon_model
    (fun k D hk => natAdd_model k D (gm_get_append cmonE hk))).1 sum_hom

/-- **By the adjunction, the sum is a homomorphism out of `Σ_F freeMon`**, a
homomorphism of commutative monoids. -/
theorem sigma_sum : ggIsHom (Mon.pres ++ cmonE) (ggSigmaModel (Mon.pres ++ cmonE) freeMon.toModel)
    natAdd.toModel List.sum :=
  (ggSigma_adj Mon.pres_wf cmon_ext cmon_simple (SetModel.toModel_isModel freeMon_model)
    (SetModel.toModel_isModel natAdd_model)).2 sum_hom'

/-- The unit `freeMon → Δ_F Σ_F freeMon` (the identity function). -/
theorem free_unit : ggIsHom Mon.pres freeMon.toModel
    (gmModel (gmIdM Mon.pres) (ggSigmaModel (Mon.pres ++ cmonE) freeMon.toModel)) id :=
  ggSigma_unit Mon.pres_wf cmon_ext cmon_simple (SetModel.toModel_isModel freeMon_model)

/-- **In `Σ_F freeMon`, `[1, 2]` and `[2, 1]` are equal**: an instance of
commutativity. -/
theorem free_comm : ggQuot (Mon.pres ++ cmonE) freeMon.toModel 0 [1, 2] [2, 1] := by
  have h : ggQuot (Mon.pres ++ cmonE) freeMon.toModel Mon.M.sym
      (freeMon.toModel.ev [[1], [2]] (Mon.mul (v 0) (v 1)))
      (freeMon.toModel.ev [[1], [2]] (Mon.mul (v 1) (v 0))) :=
    ggQuot.ax (k := 6) (Δ := [Mon.M, Mon.M]) rfl rfl (fun i A' hA' => by
      have hA : A' = Mon.M := by
        have := List.mem_of_getElem? hA'
        simpa using this
      subst hA
      exact ggQuot.base rfl (And.intro rfl rfl))
  simpa [freeMon, SetModel.toModel, Mon.M, Mon.mul] using h

/-- **`Σ_F freeMon` does not identify `[1]` and `[2]`**: the sum, a
homomorphism out of it, separates them (`ggQuot_hom`). -/
theorem free_not_collapse : ¬ ggQuot (Mon.pres ++ cmonE) freeMon.toModel 0 [1] [2] := by
  intro hq
  have h := ggQuot_hom Mon.pres_wf cmon_ext cmon_simple (SetModel.toModel_isModel freeMon_model)
    (SetModel.toModel_isModel natAdd_model) sum_hom' hq
  obtain ⟨e, _⟩ := h
  simp at e

/-! ## The pushout: commutative monoids and groups give abelian groups -/

/-- Inverses and their laws, the extension of monoids to groups. -/
def grpE : Pres :=
  [ .op [Mon.M] Mon.M,
    .ax [Mon.M] (Mon.mul (GmExamples.Grp.inv (v 0)) (v 0)) Mon.e Mon.M,
    .ax [Mon.M] (Mon.mul (v 0) (GmExamples.Grp.inv (v 0))) Mon.e Mon.M ]

theorem grp_eq : Mon.pres ++ grpE = GmExamples.Grp.pres := rfl

theorem grp_wf : (Mon.pres ++ grpE).WF := GmExamples.Grp.pres_wf

/-- **Abelian groups**, the pushout. -/
def abGrp : Pres := ggPush Mon.pres cmonE grpE

/-- The inverse in the pushout, symbol 7. -/
def inv7 (a : Tm) : Tm := .op 7 [a]

/-- **The pushout as data**: monoids, commutativity, and the group
declarations with the inverse renumbered from 6 to 7. -/
theorem abGrp_eq : abGrp = Mon.pres ++ cmonE ++
    [ .op [Mon.M] Mon.M,
      .ax [Mon.M] (Mon.mul (inv7 (v 0)) (v 0)) Mon.e Mon.M,
      .ax [Mon.M] (Mon.mul (v 0) (inv7 (v 0))) Mon.e Mon.M ] := rfl

/-- **The pushout is well formed** (`ggPush_WF`). -/
theorem abGrp_wf : abGrp.WF := ggPush_WF cmon_wf grp_wf

/-- The checker accepts it too, independently of the general theorem. -/
theorem abGrp_check : checkPres abGrp (autoPres abGrp) = true := by decide +kernel

theorem inl_wf : gmWF (Mon.pres ++ cmonE) abGrp (ggInl Mon.pres cmonE) := ggInl_WF cmon_wf

theorem inr_wf : gmWF (Mon.pres ++ grpE) abGrp (ggInr Mon.pres cmonE grpE) :=
  ggInr_WF cmon_wf grp_wf

/-- **The square commutes as data**: `ι₁ ∘ incl` and `ι₂ ∘ incl` are the same
list of images. -/
theorem square_data : gmComp (ggInl Mon.pres cmonE) (gmIdM Mon.pres) =
    gmComp (ggInr Mon.pres cmonE grpE) (gmIdM Mon.pres) := by decide +kernel

/-- `x, y ⊢ x y = y x` in commutative monoids. -/
def commJ : Judgement := .tmEq [Mon.M, Mon.M] (Mon.mul (v 0) (v 1)) (Mon.mul (v 1) (v 0)) Mon.M

theorem comm_cmon : Derivable (Mon.pres ++ cmonE) commJ :=
  check_sound (axD (Mon.pres ++ cmonE) [Mon.M, Mon.M] 6 [v 0, v 1]) (by decide +kernel)

/-- Commutativity moved along `ι₁` (`gm_derivable_WF`). -/
theorem comm_ab : Derivable abGrp (gmJ (ggInl Mon.pres cmonE) commJ) :=
  gm_derivable_WF cmon_wf abGrp_wf inl_wf comm_cmon trivial

/-- `x ⊢ x⁻¹ x = e` in groups. -/
def linvJ : Judgement := .tmEq [Mon.M] (Mon.mul (GmExamples.Grp.inv (v 0)) (v 0)) Mon.e Mon.M

theorem linv_grp : Derivable (Mon.pres ++ grpE) linvJ :=
  check_sound (axD (Mon.pres ++ grpE) [Mon.M] 7 [v 0]) (by decide +kernel)

/-- The left-inverse law moved along `ι₂`. -/
theorem linv_ab : Derivable abGrp (gmJ (ggInr Mon.pres cmonE grpE) linvJ) :=
  gm_derivable_WF grp_wf abGrp_wf inr_wf linv_grp trivial

/-- Along `ι₂` the inverse becomes symbol 7. -/
theorem inr_linv : gmTm (ggInr Mon.pres cmonE grpE) (Mon.mul (GmExamples.Grp.inv (v 0)) (v 0)) =
    Mon.mul (inv7 (v 0)) (v 0) := by decide +kernel

/-- The copairing of the two legs is the identity of the pushout, as data. -/
theorem copair_id : ggCopair Mon.pres cmonE (ggInl Mon.pres cmonE) (ggInr Mon.pres cmonE grpE) =
    gmIdM abGrp := by decide +kernel

/-- And it is well formed (`ggCopair_WF`): the legs agree on monoids. -/
theorem copair_wf : gmWF abGrp abGrp
    (ggCopair Mon.pres cmonE (ggInl Mon.pres cmonE) (ggInr Mon.pres cmonE grpE)) :=
  ggCopair_WF cmon_wf grp_wf inl_wf inr_wf (by decide +kernel)

/-- A derivation of `x, y ⊢ (x y) x⁻¹ = y` in abelian groups: commutativity
(from `ι₁`), associativity, the right-inverse law (from `ι₂`) and the right
unit law. -/
def mergedD : Deriv :=
  let x := v 0
  let y := v 1
  let Γ : Ctx := [Mon.M, Mon.M]
  .trans (Mon.mul (Mon.mul y x) (inv7 x))
    (.opCong (eqsD abGrp Γ [axD abGrp Γ 6 [x, y], reflD abGrp Γ (inv7 x)]))
    (.trans (Mon.mul y (Mon.mul x (inv7 x)))
      (axD abGrp Γ 5 [y, x, inv7 x])
      (.trans (Mon.mul y Mon.e)
        (.opCong (eqsD abGrp Γ [reflD abGrp Γ y, axD abGrp Γ 9 [x]]))
        (axD abGrp Γ 4 [y])))

/-- **The checker accepts it in the pushout.** -/
theorem merged_check :
    check abGrp (.tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) (v 1)) (inv7 (v 0))) (v 1) Mon.M)
      mergedD = true := by decide +kernel

/-- The integers are a commutative monoid. -/
theorem intGrp_cmon : GmExamples.Grp.intGrp.IsModel (Mon.pres ++ cmonE) := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> simp [cmonE, Mon.pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, ρ⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel,
           GmExamples.Grp.intGrp, Mon.M, Mon.e, Mon.mul, v] at hρ ⊢ <;> omega)

/-- **The integers as a commutative monoid and as a group glue to an abelian
group** (`ggGlue_isModel`). -/
theorem intAb_model : (ggGlue (Mon.pres ++ cmonE).length cmonE.length
    GmExamples.Grp.intGrp.toModel GmExamples.Grp.intGrp.toModel).IsModel abGrp :=
  ggGlue_isModel cmon_wf grp_wf (SetModel.toModel_isModel intGrp_cmon)
    (SetModel.toModel_isModel GmExamples.Grp.intGrp_model) (fun _ _ => ⟨rfl, rfl⟩)

/-- In the glued model, symbol 7 is negation. -/
theorem intAb_inv (a : Int) : (ggGlue (Mon.pres ++ cmonE).length cmonE.length
    GmExamples.Grp.intGrp.toModel GmExamples.Grp.intGrp.toModel).op 7 [a] = -a := rfl

end GgExamples
end Gat
end TreeCalculus
