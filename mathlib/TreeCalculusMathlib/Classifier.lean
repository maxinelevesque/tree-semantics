import TreeCalculusMathlib.FiniteLimits
import Mathlib.CategoryTheory.Subobject.Classifier.Defs

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Tree.RObj

noncomputable def Mor.rep {X Y : RObj} (f : X ⟶ Y) : FRel X Y := Quotient.out f

@[simp] theorem Mor.of_rep {X Y : RObj} (f : X ⟶ Y) : Mor.of (Mor.rep f) = f :=
  Quotient.out_eq f

/-- The core and Mathlib notions of a monomorphism coincide. -/
theorem isMono_iff_mono {S X : RObj} (M : FRel S X) :
    IsMono M ↔ Mono (C := RObj) (Mor.of M : S ⟶ X) := by
  constructor
  · intro h
    constructor
    intro Z f g hh
    revert hh
    exact Quotient.inductionOn₂ f g fun F G hh => Mor.sound (h Z F G (Mor.exact hh))
  · intro h Z F G hh
    let := h
    apply Mor.exact
    apply (cancel_mono (C := RObj) (Mor.of M : S ⟶ X)).mp
    change Mor.of (comp M F) = Mor.of (comp M G)
    exact Mor.sound hh

/-- With a terminal lower-left corner, only the upper factorization carries data. -/
theorem isPullback_of_unique_toOne {S X Ω : RObj} (m : S ⟶ X) (χ : X ⟶ Ω)
    (truth : one ⟶ Ω)
    (w : m ≫ χ = Mor.of (toOne S) ≫ truth)
    (h : ∀ (Z : RObj) (f : Z ⟶ X), f ≫ χ = Mor.of (toOne Z) ≫ truth →
      ∃! k : Z ⟶ S, k ≫ m = f) :
    IsPullback m (Mor.of (toOne S)) χ truth := by
  classical
  have hh (s : PullbackCone χ truth) : ∃! k : s.pt ⟶ S, k ≫ m = s.fst :=
    h s.pt s.fst (s.condition.trans (congrArg (· ≫ truth) (Mor.toOne_unique s.snd _)))
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun s => Classical.choose (hh s))
    (fun s => (Classical.choose_spec (hh s)).1)
    (fun s => Mor.toOne_unique _ _)
    (fun s k hk _ => (Classical.choose_spec (hh s)).2 k hk))

/-- The classifier square for a strict predicate is a Mathlib pullback. -/
theorem predicate_isPullback {X : RObj} (P : SPred X) :
    IsPullback (C := RObj) (Mor.of (incl P) : sub P ⟶ X) (Mor.of (toOne (sub P)))
      (Mor.of (chi P)) (Mor.of tru) := by
  apply isPullback_of_unique_toOne _ _ _ (Mor.sound (classifier_pullback P).1)
  intro Z f
  refine Quotient.inductionOn f (fun F hh => ?_)
  obtain ⟨H, hH, huniq⟩ := (classifier_pullback P).2 Z F (Mor.exact hh)
  refine ⟨Mor.of H, Mor.sound hH, ?_⟩
  intro k hk
  revert hk
  exact Quotient.inductionOn k fun K hk => Mor.sound (huniq K (Mor.exact hk))

/-- An arbitrary mono is isomorphic over its codomain to its predicate inclusion. -/
theorem mono_image_factor {S X : RObj} (M : FRel S X) [Mono (C := RObj) (Mor.of M : S ⟶ X)] :
    ∃ (j : S ⟶ sub (imPred M)) (j' : sub (imPred M) ⟶ S),
      j ≫ Mor.of (incl (imPred M)) = Mor.of M ∧ j ≫ j' = 𝟙 S ∧ j' ≫ j = 𝟙 _ := by
  obtain ⟨J, J', h₁, h₂, h₃⟩ := mono_is_subobject M ((isMono_iff_mono M).mpr inferInstance)
  exact ⟨Mor.of J, Mor.of J', Mor.sound h₁, Mor.sound h₂, Mor.sound h₃⟩

/-- Classify a monomorphism by the predicate of its image. -/
noncomputable def characteristic {S X : RObj} (m : S ⟶ X) : X ⟶ omega :=
  Mor.of (chi (imPred (Mor.rep m)))

theorem characteristic_isPullback {S X : RObj} (m : S ⟶ X) [Mono m] :
    IsPullback m (Mor.of (toOne S)) (characteristic m) (Mor.of tru) := by
  let M := Mor.rep m
  have hm : Mor.of M = m := Mor.of_rep m
  let : Mono (C := RObj) (Mor.of M : S ⟶ X) := hm.symm ▸ (inferInstance : Mono m)
  obtain ⟨j, j', hj, h₁, h₂⟩ := mono_image_factor M
  have hjm : j ≫ Mor.of (incl (imPred M)) = m := hj.trans hm
  have hj'm : j' ≫ m = Mor.of (incl (imPred M)) := by
    rw [← hjm, ← Category.assoc, h₂, Category.id_comp]
  have hp := predicate_isPullback (imPred M)
  apply isPullback_of_unique_toOne _ _ _
  · change m ≫ Mor.of (chi (imPred M)) = _
    rw [← hjm, Category.assoc, hp.w, ← Category.assoc]
    exact congrArg (fun f : S ⟶ one => f ≫ (Mor.of tru : one ⟶ omega))
      (Mor.toOne_unique (j ≫ Mor.of (toOne (sub (imPred M)))) (Mor.of (toOne S)))
  · intro Z f hf
    have h : f ≫ Mor.of (chi (imPred M)) = Mor.of (toOne Z) ≫ Mor.of tru := hf
    obtain ⟨k, hk, _⟩ := hp.exists_lift f (Mor.of (toOne Z)) h
    refine ⟨k ≫ j', ?_, fun l hl => (cancel_mono m).mp (hl.trans ?_)⟩
    · change (k ≫ j') ≫ m = f
      rw [Category.assoc, hj'm]; exact hk
    · rw [Category.assoc, hj'm]; exact hk.symm

/-- Uniqueness of characteristic morphisms for arbitrary Mathlib monomorphisms. -/
theorem characteristic_unique {S X : RObj} (m : S ⟶ X) [Mono m]
    (χ' : X ⟶ omega) (hpb : IsPullback m (Mor.of (toOne S)) χ' (Mor.of tru)) :
    χ' = characteristic m := by
  let M := Mor.rep m
  let C := Mor.rep χ'
  have hm : Mor.of M = m := Mor.of_rep m
  have hc : Mor.of C = χ' := Mor.of_rep χ'
  let : Mono (C := RObj) (Mor.of M : S ⟶ X) := hm.symm ▸ (inferInstance : Mono m)
  obtain ⟨j, j', hj, _, h₂⟩ := mono_image_factor M
  have hjm : j ≫ Mor.of (incl (imPred M)) = m := hj.trans hm
  have hj'm : j' ≫ m = Mor.of (incl (imPred M)) := by
    rw [← hjm, ← Category.assoc, h₂, Category.id_comp]
  have hsq : (comp C (incl (imPred M))).Equiv
      (comp tru (toOne (sub (imPred M)))) := by
    apply Mor.exact
    change @CategoryStruct.comp RObj _ _ _ _ (Mor.of (incl (imPred M))) (Mor.of C) = _
    rw [hc, ← hj'm, Category.assoc, hpb.w, ← Category.assoc]
    exact congrArg (fun f : sub (imPred M) ⟶ one => f ≫ (Mor.of tru : one ⟶ omega))
      (Mor.toOne_unique (j' ≫ Mor.of (toOne S)) (Mor.of (toOne (sub (imPred M)))))
  have huniv (Z : RObj) (F : FRel Z X)
      (hs : (comp C F).Equiv (comp tru (toOne Z))) : Lands F (imPred M) := by
    have he := Mor.sound hs
    change @CategoryStruct.comp RObj _ _ _ _ (Mor.of F) (Mor.of C) =
      @CategoryStruct.comp RObj _ _ _ _ (Mor.of (toOne Z)) (Mor.of tru) at he
    rw [hc] at he
    obtain ⟨k, hk, _⟩ := hpb.exists_lift (Mor.of F) (Mor.of (toOne Z)) he
    apply lands_of_factor F (imPred M) (Mor.rep (k ≫ j))
    apply Mor.exact
    change @CategoryStruct.comp RObj _ _ _ _ (Mor.of (Mor.rep (k ≫ j)))
      (Mor.of (incl (imPred M))) = Mor.of F
    rw [Mor.of_rep, Category.assoc, hjm]
    exact hk
  exact hc.symm.trans (Mor.sound (chi_unique (imPred M) C hsq huniv))

/-- The core truth-value object is a Mathlib subobject classifier. -/
noncomputable def subobjectClassifier : CategoryTheory.Subobject.Classifier RObj :=
  CategoryTheory.Subobject.Classifier.mkOfTerminalΩ₀ one oneIsTerminal omega (Mor.of tru)
    (fun m _ => characteristic m)
    (fun m _ => characteristic_isPullback m)
    (fun m _ χ' h => characteristic_unique m χ' h)

instance : HasSubobjectClassifier RObj := ⟨⟨subobjectClassifier⟩⟩

end TreeCalculus.Tree.RObj
