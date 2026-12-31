/-
# Generalized algebraic theories: examples of morphisms

Three morphisms of presentations, each checked by evaluating `gmCheck` and
`gmRegular` in the kernel (`decide +kernel`), with derivations transported
along them and models migrated along them.

* `Grp.pres`, `Grp.pres_wf`       groups: monoids extended by an inverse and its two laws
* **`Grp.incl_check`**, `Grp.incl_wf'`   the inclusion of monoids into groups (`gmIdM Mon.pres`),
                                  the canonical morphism into an extension, is well formed: by
                                  evaluation, and by `gmIncl_WF`
* `Grp.unitMid_grp`, `Grp.unitMid_grp_direct`   a derivation in monoids, transported to groups
* `Grp.intGrp_model`, **`Grp.intMon_model`**, `Grp.intMon_mul`   `(ℤ, +, 0, -)` is a group, and
                                  its restriction along the inclusion is a monoid with the same
                                  multiplication
* **`CatCwF.check_ok`**           the category of contexts of a CwF: `Ob ↦ Con`, `Hom ↦ Sub`,
                                  `id ↦ id`, `∘ ↦ ∘`, the category axioms to the CwF axioms
* `CatCwF.idId_cwf`, `CatCwF.idId_cwf_direct`, `CatCwF.idId_cwf_derivable`
                                  `id ∘ (id ∘ f) = f` transported to substitutions: as a tree
                                  (`gmD_ok`), by evaluation, and by `gm_derivable_WF`
* `CatCwF.idId_holds`             so it holds for substitutions in every model of the CwF
                                  presentation (semantic transport, `gm_holds_of_derivable`)
* **`CatOp.check_ok`**            the opposite category, `Hom a b ↦ Hom b a`; the unit laws swap and
                                  associativity maps to its own instance read backwards
* **`CatOp.op_op`**               `gmComp CatOp.F CatOp.F = gmIdM Cat.pres`, as data
* `CatOp.opop_wf`, `CatOp.opop_wf'`   the composite is well formed, by `gmComp_WF` and by
                                  `gmComp_WF_of_WF` (no fitting hypothesis)
* `CatOp.preCatOp_model`, `CatOp.preCatOp_hom`   the opposite of the thin category `(ℕ, ≤)` is a
                                  category, whose `Hom a b` is inhabited when `b ≤ a`
* `monId_check`, `catId_check`    the identity morphisms are well formed
* `Unshaped.F_obl`, **`Unshaped.F_rejected`**, `Unshaped.F_not_wf`, `Unshaped.comp_obl_not_derivable`
                                  a morphism missing a sort image meets every obligation but is
                                  rejected by the shape condition; composed with a well-formed
                                  morphism it would give an obligation that fails

Not proved here. Morphisms whose obligations need a conversion (none of
these do), and examples with sort axioms.
-/
import TreeCalculus.GatMorphPresup
import TreeCalculus.GatExamples

namespace TreeCalculus
namespace Gat
namespace GmExamples

open Examples

/-! ## Identities -/

theorem monId_check : gmCheck Mon.pres Mon.pres (gmIdM Mon.pres) (gmInclD Mon.pres Mon.pres) = true := by
  decide +kernel

theorem catId_check : gmCheck Cat.pres Cat.pres (gmIdM Cat.pres) (gmInclD Cat.pres Cat.pres) = true := by
  decide +kernel

/-! ## Monoids into groups -/

namespace Grp

/-- The inverse. -/
def inv (a : Tm) : Tm := .op 6 [a]

/-- **The theory of groups**: monoids, an inverse, and its two laws. -/
def pres : Pres :=
  Mon.pres ++
  [ .op [Mon.M] Mon.M,                                                -- 6  inv
    .ax [Mon.M] (Mon.mul (inv (v 0)) (v 0)) Mon.e Mon.M,             -- 7  x⁻¹ x = e
    .ax [Mon.M] (Mon.mul (v 0) (inv (v 0))) Mon.e Mon.M ]            -- 8  x x⁻¹ = e

theorem pres_scoped : pres.scoped = true := by decide +kernel

theorem pres_wf : pres.WF := checkPres_sound (dss := autoPres pres) (by decide +kernel)

/-- The inclusion of monoids into groups: the identity of `Mon.pres`. -/
def incl : GmMorph := gmIdM Mon.pres

/-- As data: each symbol goes to itself. -/
theorem incl_eq : incl = [.sort Mon.M, .op Mon.e, .op (Mon.mul (v 0) (v 1)), .none, .none, .none] := by
  decide +kernel

/-- Derivations of its obligations. -/
def inclD : List Deriv := gmInclD pres Mon.pres

/-- **The inclusion of monoids into groups is well formed.** -/
theorem incl_check : gmCheck Mon.pres pres incl inclD = true := by decide +kernel

theorem incl_regular : gmRegular Mon.pres inclD = true := by decide +kernel

theorem incl_wf : gmWF Mon.pres pres incl := gmCheck_sound incl_check

/-- The same from the general theorem on extensions (`gmIncl_WF`), without
evaluation. -/
theorem incl_wf' : gmWF Mon.pres pres incl := gmIncl_WF Mon.pres_wf _

/-- The judgement `x, y : M ⊢ (x e) y = x y : M` of `Mon.unitMid_check`. -/
def unitMidJ : Judgement := .tmEq [Mon.M, Mon.M] (Mon.mul (Mon.mul (v 0) Mon.e) (v 1)) (Mon.mul (v 0) (v 1)) Mon.M

/-- A derivation in monoids, transported to groups by `gmD_ok`. -/
theorem unitMid_grp :
    check pres (gmJ incl unitMidJ) (gmD Mon.pres pres incl inclD unitMidJ Mon.unitMid) = true :=
  gmD_ok Mon.pres_scoped pres_scoped incl_check incl_regular _ Mon.unitMid_check trivial

/-- The same, by evaluation: the translated judgement is the judgement itself. -/
theorem unitMid_grp_direct : check pres unitMidJ (gmD Mon.pres pres incl inclD unitMidJ Mon.unitMid) = true := by
  decide +kernel

/-- `(ℤ, +, 0, -)`. -/
def intGrp : SetModel Int where
  mem S _ _ := S = 0
  op f as := match f, as with
    | 2, [a, b] => a + b
    | 6, [a] => -a
    | _, _ => 0

theorem intGrp_model : intGrp.IsModel pres := by
  intro k D hk
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [pres, Mon.pres] at hk <;> subst hk
  all_goals first
    | trivial
    | (intro ρ hρ
       rcases ρ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, ρ⟩⟩⟩⟩ <;>
         simp [SetModel.inCtx, SetModel.argsIn, SetModel.inSort, SetModel.toModel, intGrp, Mon.M,
           Mon.e, Mon.mul, inv, v] at hρ ⊢ <;> omega)

/-- **The restriction of the group `ℤ` to the theory of monoids is a monoid**
(`gmSet_isModel`). -/
theorem intMon_model : (gmSetModel incl intGrp).IsModel Mon.pres :=
  gmSet_isModel pres_scoped incl_wf intGrp_model

/-- Its multiplication is the group's. -/
theorem intMon_mul (a b : Int) : (gmSetModel incl intGrp).op 2 [a, b] = a + b := rfl

end Grp

/-! ## Categories into categories with families -/

namespace CatCwF

/-- `Ob ↦ Con`, `Hom a b ↦ Sub a b`, `id ↦ id`, `g ∘ f ↦ g ∘ f`. -/
def F : GmMorph :=
  [ .sort CwF.Con, .sort (CwF.Sub (v 0) (v 1)), .op (CwF.idS (v 0)),
    .op (CwF.compS (v 0) (v 1) (v 2) (v 3) (v 4)), .none, .none, .none ]

/-- The obligations: the two sorts, the two operations, and the three category
axioms as instances of the CwF axioms 6, 7, 8. -/
def ds : List Deriv :=
  let Q := CwF.pres
  let Δa := gmCtx F Cat.Γf
  let Δ6 := gmCtx F [Cat.Ob, Cat.Ob, Cat.Ob, Cat.Ob, Cat.Hom (v 0) (v 1), Cat.Hom (v 1) (v 2),
    Cat.Hom (v 2) (v 3)]
  [ sortD Q [] CwF.Con,
    sortD Q (gmCtx F [Cat.Ob, Cat.Ob]) (CwF.Sub (v 0) (v 1)),
    tmD Q (gmCtx F [Cat.Ob]) (CwF.idS (v 0)),
    tmD Q (gmCtx F [Cat.Ob, Cat.Ob, Cat.Ob, Cat.Hom (v 0) (v 1), Cat.Hom (v 1) (v 2)])
      (CwF.compS (v 0) (v 1) (v 2) (v 3) (v 4)),
    axD Q Δa 6 [v 0, v 1, v 2],
    axD Q Δa 7 [v 0, v 1, v 2],
    axD Q Δ6 8 [v 0, v 1, v 2, v 3, v 4, v 5, v 6] ]

/-- **The category of contexts and substitutions of a CwF.** -/
theorem check_ok : gmCheck Cat.pres CwF.pres F ds = true := by decide +kernel

theorem regular : gmRegular Cat.pres ds = true := by decide +kernel

theorem wf : gmWF Cat.pres CwF.pres F := gmCheck_sound check_ok

/-- The judgement of `Cat.idId_check`. -/
def idIdJ : Judgement := .tmEq Cat.Γf Cat.lhs (v 2) (Cat.Hom (v 0) (v 1))

/-- `id ∘ (id ∘ f) = f`, transported to substitutions. -/
theorem idId_cwf : check CwF.pres (gmJ F idIdJ) (gmD Cat.pres CwF.pres F ds idIdJ Cat.idId) = true :=
  gmD_ok Cat.pres_scoped CwF.pres_scoped check_ok regular _ Cat.idId_check trivial

/-- The same, by evaluation, at the translated judgement written out. -/
theorem idId_cwf_direct :
    check CwF.pres
      (.tmEq [CwF.Con, CwF.Con, CwF.Sub (v 0) (v 1)]
        (CwF.compS (v 0) (v 1) (v 1) (CwF.compS (v 0) (v 1) (v 1) (v 2) (CwF.idS (v 1))) (CwF.idS (v 1)))
        (v 2) (CwF.Sub (v 0) (v 1)))
      (gmD Cat.pres CwF.pres F ds idIdJ Cat.idId) = true := by
  decide +kernel

/-- The same at the level of derivability, by the transport for every
well-formed morphism (`gm_derivable_WF`), which needs no regularity. -/
theorem idId_cwf_derivable : Derivable CwF.pres (gmJ F idIdJ) :=
  gm_derivable_WF Cat.pres_wf CwF.pres_wf wf Cat.idId_derivable trivial

/-- In every model of the CwF presentation, `id ∘ (id ∘ σ) = σ` for
substitutions, by semantic transport. -/
theorem idId_holds {V : Type} [Inhabited V] (M : Model V) (hM : M.IsModel CwF.pres) :
    M.Holds (gmJ F idIdJ) :=
  gm_holds_of_derivable Cat.pres_scoped CwF.pres_scoped wf hM trivial Cat.idId_derivable

end CatCwF

/-! ## The opposite category -/

namespace CatOp

/-- `Hom a b ↦ Hom b a`, `id ↦ id`, `comp a b c f g ↦ comp c b a g f`. -/
def F : GmMorph :=
  [ .sort Cat.Ob, .sort (Cat.Hom (v 1) (v 0)), .op (Cat.idt (v 0)),
    .op (Cat.comp (v 2) (v 1) (v 0) (v 4) (v 3)), .none, .none, .none ]

/-- The obligations: the right unit law maps to an instance of the left one and
back, associativity to an instance of itself read backwards. -/
def ds : List Deriv :=
  let Q := Cat.pres
  let Δa := gmCtx F Cat.Γf
  let Δ6 := gmCtx F [Cat.Ob, Cat.Ob, Cat.Ob, Cat.Ob, Cat.Hom (v 0) (v 1), Cat.Hom (v 1) (v 2),
    Cat.Hom (v 2) (v 3)]
  [ sortD Q [] Cat.Ob,
    sortD Q (gmCtx F [Cat.Ob, Cat.Ob]) (Cat.Hom (v 1) (v 0)),
    tmD Q (gmCtx F [Cat.Ob]) (Cat.idt (v 0)),
    tmD Q (gmCtx F [Cat.Ob, Cat.Ob, Cat.Ob, Cat.Hom (v 0) (v 1), Cat.Hom (v 1) (v 2)])
      (Cat.comp (v 2) (v 1) (v 0) (v 4) (v 3)),
    axD Q Δa 5 [v 1, v 0, v 2],
    axD Q Δa 4 [v 1, v 0, v 2],
    .symm (axD Q Δ6 6 [v 3, v 2, v 1, v 0, v 6, v 5, v 4]) ]

/-- **The opposite category is a morphism `Cat → Cat`.** -/
theorem check_ok : gmCheck Cat.pres Cat.pres F ds = true := by decide +kernel

theorem regular : gmRegular Cat.pres ds = true := by decide +kernel

theorem wf : gmWF Cat.pres Cat.pres F := gmCheck_sound check_ok

/-- **The opposite of the opposite is the identity**, as data. -/
theorem op_op : gmComp F F = gmIdM Cat.pres := by decide +kernel

theorem fits : gmFitsPres F Cat.pres = true := by decide +kernel

/-- The composite is well formed by the general theorem. -/
theorem opop_wf : gmWF Cat.pres Cat.pres (gmComp F F) :=
  gmComp_WF wf check_ok regular Cat.pres_scoped Cat.pres_scoped fits

/-- The same by `gmComp_WF_of_WF`, with no fitting hypothesis. -/
theorem opop_wf' : gmWF Cat.pres Cat.pres (gmComp F F) :=
  gmComp_WF_of_WF Cat.pres_wf Cat.pres_wf Cat.pres_wf wf wf

/-- **The opposite of the thin category `(ℕ, ≤)` is a category.** -/
theorem preCatOp_model : (gmSetModel F Cat.preCat).IsModel Cat.pres :=
  gmSet_isModel Cat.pres_scoped wf Cat.preCat_model

/-- Its `Hom a b` is inhabited (by `0`) exactly when `b ≤ a`. -/
theorem preCatOp_hom (a b x : Nat) : (gmSetModel F Cat.preCat).mem 1 [a, b] x ↔ (b ≤ a ∧ x = 0) :=
  Iff.rfl

end CatOp

/-! ## Why morphisms must have the shape of their source -/

namespace Unshaped

/-- Two closed sorts. -/
def A : Srt := ⟨0, []⟩
def B : Srt := ⟨1, []⟩

/-- A sort and a constant of it. -/
def P : Pres := [.sort [], .op [] A]

/-- Two sorts and a constant of the second. -/
def R : Pres := [.sort [], .sort [], .op [] B]

/-- An endomorphism of `P` with no image for its sort symbol: `gmSortImg`
reads the missing image as the default `⟨0, []⟩ = A`, so every obligation of
`F` holds (`F_obl`). -/
def F : GmMorph := [.none, .op (.op 1 [])]

/-- `A ↦ B`, the constant to the constant of `R`: well formed (`G_wf`). -/
def G : GmMorph := [.sort B, .op (.op 2 [])]

/-- Without the shape condition `F` would be well formed: each obligation is
derivable in `P`. -/
theorem F_obl : ∀ (k : Nat) (D : Decl), P[k]? = some D → Derivable P (gmObl F k D) := by
  intro k D hk
  rcases k with _ | _ | k <;> simp [P] at hk <;> subst hk
  · exact check_sound (sortD P [] A) (by decide +kernel)
  · exact check_sound (tmD P [] (.op 1 [])) (by decide +kernel)

/-- **The shape condition rejects `F`**: no derivations make `gmCheck` accept it. -/
theorem F_unshaped : gmShape P F = false := by decide +kernel

theorem F_rejected (ds : List Deriv) : gmCheck P P F ds = false := by
  simp [gmCheck, F_unshaped]

theorem F_not_wf : ¬ gmWF P P F := fun h => by
  have := h.1
  rw [F_unshaped] at this
  cases this

theorem R_scoped : R.scoped = true := by decide +kernel

theorem G_wf : gmWF P R G :=
  gmCheck_sound (ds := [sortD R [] B, tmD R [] (.op 2 [])]) (by decide +kernel)

/-- The composite keeps the missing image of `F`. -/
theorem comp_eq : gmComp G F = [.none, .op (.op 2 [])] := by decide +kernel

/-- Its obligation for the constant is `⊢ op 2 [] : A`. -/
theorem comp_obl : gmObl (gmComp G F) 1 (.op [] A) = .tm [] (.op 2 []) A := rfl

/-- A model of `R` in sets in which `A` is empty and `B` is everything. -/
def N : SetModel Nat where
  mem S _ _ := S = 1
  op _ _ := 0

theorem N_model : N.IsModel R := by
  intro k D hk
  rcases k with _ | _ | _ | k <;> simp [R] at hk <;> subst hk
  · trivial
  · trivial
  · intro ρ _
    exact rfl

/-- **The obligation of the composite fails**: `⊢ op 2 [] : A` is not
derivable in `R`. So, before the shape condition, a composite of two
morphisms meeting every obligation could fail one. -/
theorem comp_obl_not_derivable : ¬ Derivable R (gmObl (gmComp G F) 1 (.op [] A)) := by
  rw [comp_obl]
  intro h
  have H := SetModel.gat_sound R_scoped N_model h [] trivial
  exact absurd (show (0 : Nat) = 1 from H) (by decide)

end Unshaped

end GmExamples
end Gat
end TreeCalculus
