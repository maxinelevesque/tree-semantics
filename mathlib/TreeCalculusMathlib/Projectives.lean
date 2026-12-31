import TreeCalculusMathlib.Classifier
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace TreeCalculus.Tree.RObj
open Expr

/-- A cover permits cancellation of uniform entailment after precomposition. -/
theorem cover_cancel_half {A X Y : RObj} (C : FRel A X) (hC : IsCoverR C)
    (F G : FRel X Y)
    (h : ∃ e, ∀ a y c, (comp F C).F a y c →
      ∃ d, Eval e c d ∧ (comp G C).F a y d) :
    ∃ e, ∀ x y c, F.F x y c → ∃ d, Eval e c d ∧ G.F x y d := by
  obtain ⟨eC, heC⟩ := hC
  obtain ⟨eF, heF⟩ := F.strict
  obtain ⟨vC, hvC⟩ := C.sv
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨rG, hrG⟩ := G.rel
  obtain ⟨e, he⟩ := h
  let bT := compT eC (compT fstT eF)
  let dT := compT e (pairT bT idT)
  refine ⟨compT rG (pairT
    (compT sX (compT vC (pairT bT (compT fstT dT))))
    (pairT (compT sndT eF) (compT sndT dT))), ?_⟩
  intro x y c hc
  obtain ⟨u, v, huv, hxx, hyy⟩ := heF x y c hc
  obtain ⟨a, b, hb, hCb⟩ := heC x u hxx
  obtain ⟨d, hd, x', b', c', hdc, hCb', hGc'⟩ := he a y (fork b c)
    ⟨x, b, c, rfl, hCb, hc⟩
  subst hdc
  obtain ⟨q, hq, hxx'⟩ := hvC a x x' b b' hCb hCb'
  obtain ⟨sq, hsq, hx'x⟩ := hsX x x' q hxx'
  obtain ⟨out, hout, hGout⟩ := hrG x' x y y sq v c' hx'x hyy hGc'
  exact ⟨out, by dsimp [bT, dT]; ev', hGout⟩

/-- The concrete covers are exactly the categorical epimorphisms. -/
theorem isCoverR_iff_epi {A X : RObj} (C : FRel A X) :
    IsCoverR C ↔ Epi (C := RObj) (Mor.of C : A ⟶ X) := by
  constructor
  · intro hC
    constructor
    intro Y f g h
    revert h
    exact Quotient.inductionOn₂ f g fun F G h =>
      Mor.sound ⟨cover_cancel_half C hC F G (Mor.exact h).1,
        cover_cancel_half C hC G F (Mor.exact h).2⟩
  · intro hC
    let := hC
    have hs := Mor.sound ((lands_iff_square C (imPred C)).mp (lands_imPred C))
    have ht : @CategoryStruct.comp RObj _ A X one (Mor.of C) (Mor.of (toOne X)) =
        Mor.of (toOne A) := Mor.toOne_unique _ _
    have he : (Mor.of (chi (imPred C)) : X ⟶ omega) =
        @CategoryStruct.comp RObj _ X one omega (Mor.of (toOne X)) (Mor.of tru) := by
      apply (cancel_epi (C := RObj) (Mor.of C : A ⟶ X)).mp
      change @CategoryStruct.comp RObj _ _ _ _ (Mor.of C) (Mor.of (chi (imPred C))) = _ at hs
      rw [← Category.assoc, ht]
      exact hs
    have hsq : (comp (chi (imPred C)) (idRel X)).Equiv (comp tru (toOne X)) := by
      apply Mor.exact
      change (𝟙 X) ≫ (Mor.of (chi (imPred C)) : X ⟶ omega) = _
      rw [Category.id_comp, he]
      rfl
    obtain ⟨e, he⟩ := (lands_iff_square (idRel X) (imPred C)).mpr hsq
    exact ⟨e, fun x a ha => by
      obtain ⟨b, hb, y, hy⟩ := he x x a ha
      exact ⟨y, b, hb, hy⟩⟩

/-- Partitioned assemblies are projective with respect to every Mathlib epi. -/
theorem partitioned_isProjective {Q : Asm} (hQ : Asm.Partitioned Q) :
    Projective (ofAsm Q) := by
  constructor
  intro Y X f e he
  have hrep : Epi (C := RObj) (Mor.of (Mor.rep e) : Y ⟶ X) :=
    (Mor.of_rep e).symm ▸ he
  obtain ⟨H, hH⟩ := partitioned_projective hQ (Mor.rep e)
    ((isCoverR_iff_epi _).mpr hrep) (Mor.rep f)
  refine ⟨Mor.of H, ?_⟩
  rw [← Mor.of_rep e, ← Mor.of_rep f]
  exact Mor.sound hH

instance (X : RObj) : Projective (ofAsm (covAsm X)) :=
  partitioned_isProjective (covAsm_partitioned X)

instance (X : RObj) : Epi (C := RObj) (Mor.of (covRel X) : ofAsm (covAsm X) ⟶ X) :=
  (isCoverR_iff_epi _).mp (covRel_cover X)

/-- The canonical cover is a Mathlib projective presentation. -/
def projectivePresentation (X : RObj) : ProjectivePresentation X where
  p := ofAsm (covAsm X)
  f := Mor.of (covRel X)

instance : EnoughProjectives RObj := ⟨fun X => ⟨projectivePresentation X⟩⟩

/-- Every categorical arrow lifts to a tracked function between its canonical covers. -/
theorem cover_lift {X Y : RObj} (F : X ⟶ Y) :
    ∃ f : Asm.Hom (covAsm X) (covAsm Y),
      inclusion.map f ≫ Mor.of (covRel Y) = Mor.of (covRel X) ≫ F := by
  obtain ⟨f, hf⟩ := mor_lift (Mor.rep F)
  refine ⟨f, ?_⟩
  rw [← Mor.of_rep F]
  exact Mor.sound hf

/-- A tracked function respecting the equality predicates descends uniquely.
This is a quotient-descent statement; it is not the exact-completion
universal property for functors into arbitrary exact categories. -/
theorem tracked_descends_unique {X Y : RObj} (f : Asm.Hom (covAsm X) (covAsm Y))
    (hresp : ∃ e, ∀ (p p' : (covAsm X).carrier) c, X.E p.1.1 p'.1.1 c →
      ∃ d, Eval e (fork p.1.2 (fork p'.1.2 c)) d ∧ Y.E (f.fn p).1.1 (f.fn p').1.1 d) :
    ∃! F : X ⟶ Y, Mor.of (covRel X) ≫ F = inclusion.map f ≫ Mor.of (covRel Y) := by
  obtain ⟨F, hF⟩ := mor_of_tracked f hresp
  have hF' : @CategoryStruct.comp RObj _ _ _ _ (Mor.of (covRel X)) (Mor.of F) =
      inclusion.map f ≫ Mor.of (covRel Y) := (Mor.sound hF).symm
  refine ⟨Mor.of F, hF', fun G hG => ?_⟩
  exact (cancel_epi (C := RObj) (Mor.of (covRel X) : ofAsm (covAsm X) ⟶ X)).mp
    (hG.trans hF'.symm)

end TreeCalculus.Tree.RObj
