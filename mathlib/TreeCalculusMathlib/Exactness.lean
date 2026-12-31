/-
# The topos is exact, and its projectives are the partitioned assemblies

Checked against Mathlib v4.34.1.

By the characterization of Carboni and Vitale, a category is the exact (ex/lex)
completion of its full subcategory of projectives when it is exact, has enough
projectives, and its projectives are closed under finite limits. This module
proves the three hypotheses for `RObj`, from the concrete constructions of
`TreeCalculus/Exactness.lean`:

* `balanced : Balanced RObj`          a monomorphism that is an epimorphism is an isomorphism
* `epi_of_isPullback`                 **epimorphisms are stable under pullback** (for any category
                                      with enough projectives: `epi_of_isPullback_of_enoughProjectives`)
* `ERel.quotMap`, `ERel.isKernelPair`, `ERel.isCoequalizer`
                                      the quotient by a realized equivalence relation: the relation
                                      is the kernel pair of the projection, and the projection is
                                      its coequalizer
* `regularEpiOfCover`, `isRegularEpiCategory : IsRegularEpiCategory RObj`
                                      **every epimorphism is regular**
* `equivalenceRelation_effective`    **every equivalence relation is effective**, and its quotient
                                      map is universally an effective epimorphism
* `hasCoequalizer_of_isKernelPair`, `isRegularEpi_of_isPullback`, `regularCategory`
                                      **the topos is regular**
* `asmOneIsTerminal`, `asmProdIsLimit`, `asmEqzIsLimit`
                                      the inclusion of assemblies preserves the terminal object,
                                      binary products and equalizers
* `PartitionedPresented`, `projective_iff`
                                      **the projectives are exactly the objects isomorphic to
                                      partitioned assemblies**
* `projective_closed`                 **the projectives are closed under the terminal object,
                                      binary products and equalizers**
* `collapseNat_epi_not_mono`          a quotient map that is not a monomorphism

What is stated in Mathlib's own classes, and what is not. `Balanced`,
`IsRegularEpiCategory`, `RegularEpi`, `IsRegularEpi`, `EffectiveEpi`,
`IsPullback`, `IsPushout`, `Projective` and `EnoughProjectives` are used as they
are. Mathlib v4.34.1 also defines `CategoryTheory.Regular`, `EquivalenceRelation`,
`EffectiveEquivalenceRelation`, `IsUniversallyEffectiveEquivalenceRelationCategory`
and `IsKernelPair`, but in modules (`RegularCategory.Basic`, `EquivalenceRelation`,
`Limits.Shapes.KernelPair`, `MorphismProperty.Limits`) outside the part of Mathlib
compiled for this project, which the bridge does not compile. So
`regularCategory` states the three fields of `Regular` (with `IsKernelPair f a b`
written out as its definition `IsPullback a b f f`), and
`equivalenceRelation_effective` takes the fields of `EquivalenceRelation p₁ p₂` as
hypotheses and concludes the fields of `UniversallyEffectiveEquivalenceRelation
p₁ p₂`; the instances themselves are not declared. Closure of the projectives under
finite limits is stated for the three shapes from which finite limits are built,
not as `ObjectProperty.IsClosedUnderFiniteLimits`. Mathlib has no construction of
the exact completion, no universal property for it, and no Carboni–Vitale theorem;
the conclusion that `RObj` is the ex/lex completion of its partitioned assemblies
is therefore not formalized and is used as standard.
-/
import TreeCalculusMathlib.Projectives
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Balanced

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Tree.RObj

/-! ## Bookkeeping on the quotient category -/

theorem Mor.of_comp {X Y Z : RObj} (F : FRel X Y) (G : FRel Y Z) :
    (Mor.of F ≫ Mor.of G : X ⟶ Z) = Mor.of (RObj.comp G F) := rfl

theorem Mor.of_id (X : RObj) : (Mor.of (idRel X) : X ⟶ X) = 𝟙 X := rfl

theorem Mor.of_pair {X Y Z : RObj} (F : FRel Z X) (G : FRel Z Y) :
    Mor.pair (Mor.of F) (Mor.of G) = Mor.of (pairR F G) := rfl

/-- An injective cover is an isomorphism. -/
theorem isIso_of_injective_cover {X Y : RObj} (F : FRel X Y) (hi : F.Injective)
    (hc : IsCoverR F) : IsIso (C := RObj) (Mor.of F : X ⟶ Y) :=
  ⟨⟨Mor.of (F.conv hi hc), Mor.sound (FRel.conv_left F hi hc),
    Mor.sound (FRel.conv_right F hi hc)⟩⟩

/-- **The topos is balanced.** A monomorphism that is an epimorphism is an
isomorphism: it is injective and a cover, and its converse is its inverse. -/
instance balanced : Balanced RObj where
  isIso_of_mono_of_epi {X Y} f _ _ := by
    rw [← Mor.of_rep f] at *
    have hM := (isMono_iff_mono (Mor.rep f)).mpr inferInstance
    exact isIso_of_injective_cover _ (mono_injective _ hM)
      ((isCoverR_iff_epi _).mpr inferInstance)

/-! ## Epimorphisms are stable under pullback -/

/-- In any category with enough projectives, epimorphisms are stable under base
change: lift a projective cover of the new domain along the given epimorphism,
then into the pullback. (This is `IsStableUnderBaseChange` for the class of
epimorphisms, stated with `IsPullback` directly.) -/
theorem epi_of_isPullback_of_enoughProjectives {C : Type*} [Category C] [EnoughProjectives C]
    {X Y Y' S : C} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X}
    (sq : IsPullback f' g' g f) [Epi g] : Epi g' := by
  let l := Projective.factorThru (Projective.π X ≫ f) g
  have hl : l ≫ g = Projective.π X ≫ f := Projective.factorThru_comp _ _
  exact epi_of_epi_fac (sq.lift_snd l (Projective.π X) hl)

/-- **Epimorphisms of the topos are stable under pullback.** -/
theorem epi_of_isPullback {X Y Y' S : RObj} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y}
    {g' : Y' ⟶ X} (sq : IsPullback f' g' g f) [Epi g] : Epi g' :=
  epi_of_isPullback_of_enoughProjectives sq

/-! ## A pullback criterion -/

/-- A commuting square whose top-left corner admits factorizations, and whose
two legs are jointly monic, is a pullback. -/
theorem isPullback_of_exists {W X Y Z : RObj} {fst : W ⟶ X} {snd : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : fst ≫ f = snd ≫ g)
    (hex : ∀ (T : RObj) (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
      ∃ l : T ⟶ W, l ≫ fst = a ∧ l ≫ snd = b)
    (huniq : ∀ (T : RObj) (l l' : T ⟶ W), l ≫ fst = l' ≫ fst → l ≫ snd = l' ≫ snd → l = l') :
    IsPullback fst snd f g := by
  classical
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd w)
    (PullbackCone.IsLimit.mk w
      (fun s => Classical.choose (hex s.pt s.fst s.snd s.condition))
      (fun s => (Classical.choose_spec (hex s.pt s.fst s.snd s.condition)).1)
      (fun s => (Classical.choose_spec (hex s.pt s.fst s.snd s.condition)).2)
      (fun s m h1 h2 => huniq _ _ _
        (h1.trans (Classical.choose_spec (hex s.pt s.fst s.snd s.condition)).1.symm)
        (h2.trans (Classical.choose_spec (hex s.pt s.fst s.snd s.condition)).2.symm)))

/-- Inclusions of subobjects are monomorphisms in Mathlib's sense. -/
instance incl_mono' {X : RObj} (P : SPred X) : Mono (C := RObj) (Mor.of (incl P) : sub P ⟶ X) :=
  (isMono_iff_mono (incl P)).mp fun _ H K h => incl_mono P H K h

/-! ## Quotients by realized equivalence relations -/

namespace ERel

variable {X : RObj} (R : ERel X)

/-- The first projection of the relation object. -/
def leg1 : R.obj ⟶ X := Mor.of (incl R.pred) ≫ Mor.of (fstR X X)

/-- The second projection of the relation object. -/
def leg2 : R.obj ⟶ X := Mor.of (incl R.pred) ≫ Mor.of (sndR X X)

/-- The projection onto the quotient, as a morphism. -/
def quotMap : X ⟶ R.quot := Mor.of R.proj

instance : Epi R.quotMap := (isCoverR_iff_epi _).mp R.proj_cover

theorem leg_w : R.leg1 ≫ R.quotMap = R.leg2 ≫ R.quotMap := Mor.sound R.proj_coeq

/-- The two projections of the relation object are jointly monic. -/
theorem legs_ext {T : RObj} (l l' : T ⟶ R.obj) (h1 : l ≫ R.leg1 = l' ≫ R.leg1)
    (h2 : l ≫ R.leg2 = l' ≫ R.leg2) : l = l' := by
  apply (cancel_mono (C := RObj) (Mor.of (incl R.pred) : R.obj ⟶ prod X X)).mp
  have e1 := Mor.pair_unique (l ≫ R.leg1) (l ≫ R.leg2) (l ≫ Mor.of (incl R.pred))
    (by rw [Category.assoc]; rfl) (by rw [Category.assoc]; rfl)
  have e2 := Mor.pair_unique (l ≫ R.leg1) (l ≫ R.leg2) (l' ≫ Mor.of (incl R.pred))
    (by rw [Category.assoc]; exact h1.symm) (by rw [Category.assoc]; exact h2.symm)
  exact e1.trans e2.symm

/-- Two morphisms identified by the projection factor through the relation. -/
theorem exists_lift {T : RObj} (a b : T ⟶ X) (h : a ≫ R.quotMap = b ≫ R.quotMap) :
    ∃ l : T ⟶ R.obj, l ≫ R.leg1 = a ∧ l ≫ R.leg2 = b := by
  rw [← Mor.of_rep a, ← Mor.of_rep b] at h ⊢
  have hL := R.lands_of_proj (Mor.rep a) (Mor.rep b) (Mor.exact h)
  have hf : (Mor.of (factor _ _ hL) ≫ Mor.of (incl R.pred) : T ⟶ prod X X) =
      Mor.of (pairR (Mor.rep a) (Mor.rep b)) := Mor.sound (factor_spec _ _ hL)
  refine ⟨Mor.of (factor _ _ hL), ?_, ?_⟩
  · rw [leg1, ← Category.assoc, hf]; exact Mor.sound (fst_pair _ _)
  · rw [leg2, ← Category.assoc, hf]; exact Mor.sound (snd_pair _ _)

/-- **The relation is the kernel pair of the projection onto the quotient.** -/
theorem isKernelPair : IsPullback R.leg1 R.leg2 R.quotMap R.quotMap :=
  isPullback_of_exists R.leg_w (fun _ a b h => R.exists_lift a b h)
    (fun _ l l' h1 h2 => R.legs_ext l l' h1 h2)

/-- **The projection is the coequalizer of the relation.** -/
noncomputable def isCoequalizer : IsColimit (Cofork.ofπ R.quotMap R.leg_w) :=
  Cofork.IsColimit.mk' _ fun s => by
    have hc : (Mor.of (comp (Mor.rep s.π) (comp (fstR X X) (incl R.pred))) : R.obj ⟶ s.pt) =
        Mor.of (comp (Mor.rep s.π) (comp (sndR X X) (incl R.pred))) := by
      have h := s.condition
      rw [← Mor.of_rep s.π] at h
      exact h
    have hR := R.respects_of_coeq (Mor.rep s.π) (Mor.exact hc)
    have hd : R.quotMap ≫ Mor.of (R.desc _ hR) = s.π :=
      (Mor.sound (R.desc_spec _ hR)).trans (Mor.of_rep s.π)
    refine ⟨Mor.of (R.desc _ hR), hd, fun {m} hm => ?_⟩
    exact (cancel_epi R.quotMap).mp (hm.trans hd.symm)

end ERel

/-! ## Every epimorphism is regular -/

/-- **A cover is the coequalizer of its kernel.** -/
noncomputable def regularEpiOfCover {Y X : RObj} (C : FRel Y X) (hC : IsCoverR C) :
    RegularEpi (C := RObj) (Mor.of C : Y ⟶ X) := by
  let K := kerRel C
  have hiso : IsIso (C := RObj) (Mor.of (kerTo C) : K.quot ⟶ X) :=
    isIso_of_injective_cover _ (kerTo_injective C) (kerTo_cover C hC)
  have hfac : K.quotMap ≫ Mor.of (kerTo C) = Mor.of C := Mor.sound (kerTo_proj C)
  refine RegularEpi.ofArrowIso (f := K.quotMap) (Arrow.isoMk (Iso.refl _)
    (asIso (Mor.of (kerTo C))) (by simp [hfac])) ?_
  exact Cofork.IsColimit.regularEpi K.isCoequalizer

/-- **Every epimorphism of the topos is regular.** -/
instance isRegularEpiCategory : IsRegularEpiCategory RObj where
  regularEpiOfEpi f hf := by
    rw [← Mor.of_rep f] at hf ⊢
    exact ⟨⟨regularEpiOfCover _ ((isCoverR_iff_epi _).mpr hf)⟩⟩

/-- The regular epimorphisms of the topos are its epimorphisms. -/
theorem regularEpi_eq_epimorphisms :
    MorphismProperty.regularEpi RObj = MorphismProperty.epimorphisms RObj := by
  ext X Y f
  constructor
  · intro h
    exact RegularEpi.epi f (IsRegularEpi.getStruct (h := h) f)
  · intro h
    have : Epi f := h
    exact IsRegularEpiCategory.regularEpiOfEpi f

/-! ## Every equivalence relation is effective -/

/-- A reflexive pair with a coequalizer is a pushout of itself along the
coequalizer: a cocone on the span is forced to have equal legs. -/
theorem isPushout_of_reflexive_coequalizer {C : Type*} [Category C] {S X B : C}
    {p₁ p₂ : S ⟶ X} {π : X ⟶ B} (r : X ⟶ S) (hr₁ : r ≫ p₁ = 𝟙 X) (hr₂ : r ≫ p₂ = 𝟙 X)
    (w : p₁ ≫ π = p₂ ≫ π) (hcq : IsColimit (Cofork.ofπ π w)) : IsPushout p₁ p₂ π π := by
  have key : ∀ s : PushoutCocone p₁ p₂, s.inl = s.inr := fun s => by
    have h := congrArg (r ≫ ·) s.condition
    simpa only [← Category.assoc, hr₁, hr₂, Category.id_comp] using h
  have hd : ∀ s : PushoutCocone p₁ p₂, p₁ ≫ s.inl = p₂ ≫ s.inl := fun s => by
    have h := s.condition
    rw [← key s] at h
    exact h
  exact IsPushout.of_isColimit (c := PushoutCocone.mk π π w)
    (PushoutCocone.IsColimit.mk w (fun s => Cofork.IsColimit.desc hcq s.inl (hd s))
      (fun s => Cofork.IsColimit.π_desc' hcq _ _)
      (fun s => (Cofork.IsColimit.π_desc' hcq _ _).trans (key s))
      (fun s m h1 _ => Cofork.IsColimit.hom_ext hcq
        (h1.trans (Cofork.IsColimit.π_desc' hcq _ _).symm)))

theorem equiv_of_comp_eq {X Y Z : RObj} {F : FRel X Y} {G : FRel Y Z} {H : FRel X Z}
    (h : (Mor.of F ≫ Mor.of G : X ⟶ Z) = Mor.of H) : (comp G F).Equiv H := Mor.exact h

/-- **Every equivalence relation of the topos is effective, and its quotient
map is universally an effective epimorphism.** The hypotheses are, field by
field, Mathlib's `EquivalenceRelation p₁ p₂`: the pair is jointly monic, and
reflexivity, symmetry and transitivity are witnessed by morphisms `r`, `s` and
`t`, the last on a limiting pullback cone of `p₂` and `p₁`. The conclusion is,
field by field, Mathlib's `UniversallyEffectiveEquivalenceRelation p₁ p₂`: a
morphism `π` whose kernel pair is `(p₁, p₂)`, which makes the square a
pushout (so `π` is their coequalizer), and every pullback of which is an
effective epimorphism. The quotient is `ERel.quot` of `ERel.ofPair`. -/
theorem equivalenceRelation_effective {S X : RObj} (p₁ p₂ : S ⟶ X)
    (hjm : ∀ (T : RObj) (g h : T ⟶ S), g ≫ p₁ = h ≫ p₁ → g ≫ p₂ = h ≫ p₂ → g = h)
    (r : X ⟶ S) (hr₁ : r ≫ p₁ = 𝟙 X) (hr₂ : r ≫ p₂ = 𝟙 X)
    (s : S ⟶ S) (hs₁ : s ≫ p₁ = p₂) (hs₂ : s ≫ p₂ = p₁)
    (c : PullbackCone p₂ p₁) (hc : IsLimit c) (t : c.pt ⟶ S)
    (ht₁ : t ≫ p₁ = c.fst ≫ p₁) (ht₂ : t ≫ p₂ = c.snd ≫ p₂) :
    ∃ (B : RObj) (π : X ⟶ B) (w : p₁ ≫ π = p₂ ≫ π),
      IsPullback p₁ p₂ π π ∧ IsPushout p₁ p₂ π π ∧ Nonempty (IsColimit (Cofork.ofπ π w))
      ∧ ∀ ⦃X' Y' : RObj⦄ (i₁ : X' ⟶ X) (i₂ : Y' ⟶ B) (f' : X' ⟶ Y'),
          IsPullback f' i₁ i₂ π → EffectiveEpi f' := by
  let P1 := Mor.rep p₁
  let P2 := Mor.rep p₂
  have e1 : (Mor.of P1 : S ⟶ X) = p₁ := Mor.of_rep p₁
  have e2 : (Mor.of P2 : S ⟶ X) = p₂ := Mor.of_rep p₂
  -- reflexivity and symmetry, as equivalences of functional relations
  have hR : ∃ Rr : FRel X S, (comp P1 Rr).Equiv (idRel X) ∧ (comp P2 Rr).Equiv (idRel X) :=
    ⟨Mor.rep r, equiv_of_comp_eq (by rw [Mor.of_rep, e1, hr₁]; rfl),
      equiv_of_comp_eq (by rw [Mor.of_rep, e2, hr₂]; rfl)⟩
  have hS : ∃ Sm : FRel S S, (comp P1 Sm).Equiv P2 ∧ (comp P2 Sm).Equiv P1 :=
    ⟨Mor.rep s, equiv_of_comp_eq (by rw [Mor.of_rep, e1, e2, hs₁]),
      equiv_of_comp_eq (by rw [Mor.of_rep, e1, e2, hs₂])⟩
  -- transitivity: the composable pairs map into the given pullback
  let Q := ERel.composable P1 P2
  let fstW : sub Q ⟶ S := Mor.of (incl Q) ≫ Mor.of (fstR S S)
  let sndW : sub Q ⟶ S := Mor.of (incl Q) ≫ Mor.of (sndR S S)
  have hW : fstW ≫ p₂ = sndW ≫ p₁ := by
    rw [← e1, ← e2, Category.assoc, Category.assoc]
    exact Mor.sound (eqz_cond (comp P2 (fstR S S)) (comp P1 (sndR S S)))
  let u := PullbackCone.IsLimit.lift hc fstW sndW hW
  have hu1 : u ≫ c.fst = fstW := PullbackCone.IsLimit.lift_fst hc _ _ _
  have hu2 : u ≫ c.snd = sndW := PullbackCone.IsLimit.lift_snd hc _ _ _
  have hT : ∃ T : FRel (sub Q) S,
      (comp P1 T).Equiv (comp P1 (comp (fstR S S) (incl Q)))
      ∧ (comp P2 T).Equiv (comp P2 (comp (sndR S S) (incl Q))) := by
    refine ⟨Mor.rep (u ≫ t), equiv_of_comp_eq ?_, equiv_of_comp_eq ?_⟩
    · rw [Mor.of_rep, e1, Category.assoc, ht₁, ← Category.assoc, hu1]
      show fstW ≫ p₁ = _
      rw [← e1]; rfl
    · rw [Mor.of_rep, e2, Category.assoc, ht₂, ← Category.assoc, hu2]
      show sndW ≫ p₂ = _
      rw [← e2]; rfl
  -- the relation, and the identification of `S` with its relation object
  let R := ERel.ofPair P1 P2 hR hS hT
  let M := pairR P1 P2
  have hpair : (Mor.of M : S ⟶ prod X X) = Mor.pair p₁ p₂ := by rw [← e1, ← e2]; rfl
  have hMono : Mono (C := RObj) (Mor.of M : S ⟶ prod X X) := by
    constructor
    intro T g h hgh
    rw [hpair] at hgh
    apply hjm
    · rw [← Mor.pair_fst p₁ p₂, ← Category.assoc, hgh, Category.assoc]
    · rw [← Mor.pair_snd p₁ p₂, ← Category.assoc, hgh, Category.assoc]
  obtain ⟨j, j', hj, hjj', hj'j⟩ := mono_image_factor M
  have hl1 : j ≫ R.leg1 = p₁ := by
    show j ≫ (Mor.of (incl (imPred M)) ≫ Mor.of (fstR X X)) = p₁
    rw [← Category.assoc, hj, hpair, Mor.pair_fst]
  have hl2 : j ≫ R.leg2 = p₂ := by
    show j ≫ (Mor.of (incl (imPred M)) ≫ Mor.of (sndR X X)) = p₂
    rw [← Category.assoc, hj, hpair, Mor.pair_snd]
  have hm1 : j' ≫ p₁ = R.leg1 := by
    rw [← hl1, ← Category.assoc, hj'j, Category.id_comp]
  have hm2 : j' ≫ p₂ = R.leg2 := by
    rw [← hl2, ← Category.assoc, hj'j, Category.id_comp]
  have w : p₁ ≫ R.quotMap = p₂ ≫ R.quotMap := by
    rw [← hl1, ← hl2, Category.assoc, Category.assoc, R.leg_w]
  have hcq : IsColimit (Cofork.ofπ R.quotMap w) :=
    Cofork.IsColimit.mk' _ fun s => by
      have hs : R.leg1 ≫ s.π = R.leg2 ≫ s.π := by
        rw [← hm1, ← hm2, Category.assoc, Category.assoc]
        exact congrArg (j' ≫ ·) s.condition
      refine ⟨Cofork.IsColimit.desc R.isCoequalizer s.π hs,
        Cofork.IsColimit.π_desc' R.isCoequalizer _ _, fun {m} hm => ?_⟩
      exact (cancel_epi R.quotMap).mp
        (hm.trans (Cofork.IsColimit.π_desc' R.isCoequalizer _ _).symm)
  refine ⟨R.quot, R.quotMap, w, ?_, ?_, ⟨hcq⟩, ?_⟩
  · refine isPullback_of_exists w (fun T a b h => ?_) (fun T l l' h1 h2 => hjm T l l' h1 h2)
    obtain ⟨l, hl1', hl2'⟩ := R.exists_lift a b h
    exact ⟨l ≫ j', by rw [Category.assoc, hm1, hl1'], by rw [Category.assoc, hm2, hl2']⟩
  · exact isPushout_of_reflexive_coequalizer r hr₁ hr₂ w hcq
  · intro X' Y' i₁ i₂ f' H
    have : Epi f' := epi_of_isPullback H.flip
    have := IsRegularEpiCategory.regularEpiOfEpi f'
    infer_instance

/-! ## The topos is regular -/

/-- **Kernel pairs have coequalizers.** A kernel pair is an equivalence
relation, and equivalence relations are effective. -/
theorem hasCoequalizer_of_isKernelPair {W X Y : RObj} {f : X ⟶ Y} {a b : W ⟶ X}
    (h : IsPullback a b f f) : HasCoequalizer a b := by
  have pb := IsPullback.of_hasPullback b a
  obtain ⟨B, π, w, _, _, ⟨hcq⟩, _⟩ := equivalenceRelation_effective a b
    (fun _ g k h1 h2 => h.hom_ext h1 h2)
    (h.lift (𝟙 X) (𝟙 X) rfl) (h.lift_fst _ _ _) (h.lift_snd _ _ _)
    (h.lift b a h.w.symm) (h.lift_fst _ _ _) (h.lift_snd _ _ _)
    pb.cone pb.isLimit
    (h.lift (pullback.fst b a ≫ a) (pullback.snd b a ≫ b) (by
      rw [Category.assoc, Category.assoc, h.w, ← Category.assoc, pullback.condition,
        Category.assoc, h.w]))
    (h.lift_fst _ _ _) (h.lift_snd _ _ _)
  exact ⟨⟨⟨Cofork.ofπ π w, hcq⟩⟩⟩

/-- **Regular epimorphisms are stable under pullback.** -/
theorem isRegularEpi_of_isPullback {X Y Y' S : RObj} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y}
    {g' : Y' ⟶ X} (sq : IsPullback f' g' g f) [IsRegularEpi g] : IsRegularEpi g' := by
  have : Epi g := RegularEpi.epi g (IsRegularEpi.getStruct g)
  have : Epi g' := epi_of_isPullback sq
  exact IsRegularEpiCategory.regularEpiOfEpi g'

/-- **The topos is a regular category**, in the sense of Mathlib's class
`CategoryTheory.Regular`: finite limits, coequalizers of kernel pairs, and
regular epimorphisms stable under pullback. -/
theorem regularCategory : HasFiniteLimits RObj
    ∧ (∀ {W X Y : RObj} {f : X ⟶ Y} {a b : W ⟶ X}, IsPullback a b f f → HasCoequalizer a b)
    ∧ (∀ {X Y Y' S : RObj} {f : X ⟶ S} {g : Y ⟶ S} {f' : Y' ⟶ Y} {g' : Y' ⟶ X},
        IsPullback f' g' g f → IsRegularEpi g → IsRegularEpi g') :=
  ⟨inferInstance, hasCoequalizer_of_isKernelPair, fun sq _ => isRegularEpi_of_isPullback sq⟩

/-! ## The projectives are the partitioned assemblies, closed under finite limits -/

/-- The terminal assembly is terminal in the topos. -/
noncomputable def asmOneIsTerminal : IsTerminal (ofAsm Asm.one) :=
  have : IsIso (C := RObj) (Mor.of (toOne (ofAsm Asm.one)) : ofAsm Asm.one ⟶ one) :=
    isIso_of_injective_cover _ toOne_asmOne_injective toOne_asmOne_cover
  oneIsTerminal.ofIso (asIso (Mor.of (toOne (ofAsm Asm.one)) : ofAsm Asm.one ⟶ one)).symm

instance isIso_prodCompare (Q1 Q2 : Asm) : IsIso (C := RObj)
    (Mor.of (prodCompare Q1 Q2) : ofAsm (Asm.prod Q1 Q2) ⟶ prod (ofAsm Q1) (ofAsm Q2)) :=
  isIso_of_injective_cover _ (prodCompare_injective Q1 Q2) (prodCompare_cover Q1 Q2)

/-- **The product of assemblies is a product in the topos**, also after
replacing the factors by isomorphic objects. -/
noncomputable def asmProdIsLimit {X Y : RObj} {Q1 Q2 : Asm} (eX : X ≅ ofAsm Q1)
    (eY : Y ≅ ofAsm Q2) :
    IsLimit (BinaryFan.mk (Mor.of (graph (Asm.fst Q1 Q2)) ≫ eX.inv)
      (Mor.of (graph (Asm.snd Q1 Q2)) ≫ eY.inv)) := by
  let φ := asIso (C := RObj) (Mor.of (prodCompare Q1 Q2) : ofAsm (Asm.prod Q1 Q2) ⟶ prod (ofAsm Q1) (ofAsm Q2))
  have h1 : φ.hom ≫ Mor.of (fstR _ _) = Mor.of (graph (Asm.fst Q1 Q2)) := by
    show Mor.pair (Mor.of (graph _)) (Mor.of (graph _)) ≫ _ = _
    exact Mor.pair_fst _ _
  have h2 : φ.hom ≫ Mor.of (sndR _ _) = Mor.of (graph (Asm.snd Q1 Q2)) := by
    show Mor.pair (Mor.of (graph _)) (Mor.of (graph _)) ≫ _ = _
    exact Mor.pair_snd _ _
  have i1 : φ.inv ≫ Mor.of (graph (Asm.fst Q1 Q2)) = Mor.of (fstR _ _) := by
    rw [← h1, Iso.inv_hom_id_assoc]
  have i2 : φ.inv ≫ Mor.of (graph (Asm.snd Q1 Q2)) = Mor.of (sndR _ _) := by
    rw [← h2, Iso.inv_hom_id_assoc]
  refine BinaryFan.isLimitMk (fun s => Mor.pair (s.fst ≫ eX.hom) (s.snd ≫ eY.hom) ≫ φ.inv)
    (fun s => ?_) (fun s => ?_) (fun s m hm1 hm2 => ?_)
  · rw [Category.assoc, ← Category.assoc φ.inv, i1, ← Category.assoc, Mor.pair_fst,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, ← Category.assoc φ.inv, i2, ← Category.assoc, Mor.pair_snd,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.eq_comp_inv]
    apply Mor.pair_unique
    · rw [Category.assoc, h1, ← hm1, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    · rw [Category.assoc, h2, ← hm2, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]

instance isIso_eqzCompare {Q1 Q2 : Asm} (φ ψ : Asm.Hom Q1 Q2) : IsIso (C := RObj)
    (Mor.of (eqzCompare φ ψ) : ofAsm (Asm.eqz φ ψ) ⟶ sub (eqPred (graph φ) (graph ψ))) :=
  isIso_of_injective_cover _ (eqzCompare_injective φ ψ) (eqzCompare_cover φ ψ)

theorem asmEqz_w {X Y : RObj} {Q1 Q2 : Asm} (eX : X ≅ ofAsm Q1) (eY : Y ≅ ofAsm Q2)
    (a b : X ⟶ Y) (φ ψ : Asm.Hom Q1 Q2) (ha : eX.inv ≫ a ≫ eY.hom = Mor.of (graph φ))
    (hb : eX.inv ≫ b ≫ eY.hom = Mor.of (graph ψ)) :
    (Mor.of (graph (Asm.eqzMap φ ψ)) ≫ eX.inv) ≫ a =
      (Mor.of (graph (Asm.eqzMap φ ψ)) ≫ eX.inv) ≫ b := by
  rw [← cancel_mono eY.hom, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ha, hb]
  exact Mor.sound ((graph_comp _ _).symm.trans
    (by rw [Asm.eqz_cond φ ψ]; exact graph_comp _ _))

/-- **The equalizer of assemblies is an equalizer in the topos**, also after
replacing the objects by isomorphic ones. -/
noncomputable def asmEqzIsLimit {X Y : RObj} {Q1 Q2 : Asm} (eX : X ≅ ofAsm Q1) (eY : Y ≅ ofAsm Q2)
    (a b : X ⟶ Y) (φ ψ : Asm.Hom Q1 Q2) (ha : eX.inv ≫ a ≫ eY.hom = Mor.of (graph φ))
    (hb : eX.inv ≫ b ≫ eY.hom = Mor.of (graph ψ)) :
    IsLimit (Fork.ofι _ (asmEqz_w eX eY a b φ ψ ha hb)) := by
  let κ := asIso (C := RObj) (Mor.of (eqzCompare φ ψ) : ofAsm (Asm.eqz φ ψ) ⟶ sub (eqPred (graph φ) (graph ψ)))
  have hκ : κ.hom ≫ Mor.of (incl (eqPred (graph φ) (graph ψ))) = Mor.of (graph (Asm.eqzMap φ ψ)) :=
    Mor.sound (factor_spec _ _ (eqzMap_lands φ ψ))
  refine Fork.isLimitOfIsos (equalizerFork (graph φ) (graph ψ)) (equalizerIsLimit _ _) _
    eX.symm eY.symm κ.symm ?_ ?_ ?_
  · change eX.inv ≫ a = Mor.of (graph φ) ≫ eY.inv
    rw [← ha]; simp
  · change eX.inv ≫ b = Mor.of (graph ψ) ≫ eY.inv
    rw [← hb]; simp
  · change κ.inv ≫ (Mor.of (graph (Asm.eqzMap φ ψ)) ≫ eX.inv) =
      Mor.of (incl (eqPred (graph φ) (graph ψ))) ≫ eX.inv
    rw [← hκ, ← Category.assoc, Iso.inv_hom_id_assoc]

/-- An object presented by a partitioned assembly: isomorphic to the
inclusion of one. -/
def PartitionedPresented (X : RObj) : Prop :=
  ∃ Q : Asm, Asm.Partitioned Q ∧ Nonempty (X ≅ ofAsm Q)

/-- Terminal objects are partitioned. -/
theorem partitionedPresented_of_isTerminal {T : RObj} (hT : IsTerminal T) :
    PartitionedPresented T :=
  ⟨Asm.one, Asm.one_partitioned, ⟨hT.uniqueUpToIso asmOneIsTerminal⟩⟩

/-- **Binary products of partitioned objects are partitioned.** -/
theorem partitionedPresented_of_isLimit_binaryFan {X Y : RObj} (hX : PartitionedPresented X)
    (hY : PartitionedPresented Y) {c : BinaryFan X Y} (hc : IsLimit c) :
    PartitionedPresented c.pt := by
  obtain ⟨Q1, h1, ⟨eX⟩⟩ := hX
  obtain ⟨Q2, h2, ⟨eY⟩⟩ := hY
  exact ⟨Asm.prod Q1 Q2, Asm.prod_partitioned h1 h2,
    ⟨hc.conePointUniqueUpToIso (asmProdIsLimit eX eY)⟩⟩

/-- **Equalizers of morphisms between partitioned objects are partitioned.** -/
theorem partitionedPresented_of_isLimit_fork {X Y : RObj} (hX : PartitionedPresented X)
    (hY : PartitionedPresented Y) {a b : X ⟶ Y} {c : Fork a b} (hc : IsLimit c) :
    PartitionedPresented c.pt := by
  obtain ⟨Q1, h1, ⟨eX⟩⟩ := hX
  obtain ⟨Q2, h2, ⟨eY⟩⟩ := hY
  let φ : Asm.Hom Q1 Q2 := inclusion.preimage (eX.inv ≫ a ≫ eY.hom)
  let ψ : Asm.Hom Q1 Q2 := inclusion.preimage (eX.inv ≫ b ≫ eY.hom)
  have ha : eX.inv ≫ a ≫ eY.hom = Mor.of (graph φ) := (inclusion.map_preimage _).symm
  have hb : eX.inv ≫ b ≫ eY.hom = Mor.of (graph ψ) := (inclusion.map_preimage _).symm
  exact ⟨Asm.eqz φ ψ, Asm.eqz_partitioned h1 φ ψ,
    ⟨hc.conePointUniqueUpToIso (asmEqzIsLimit eX eY a b φ ψ ha hb)⟩⟩

/-- **The projective objects of the topos are exactly the objects presented by
partitioned assemblies.** A projective object is a retract of its canonical
partitioned cover, hence the equalizer of an idempotent on it, hence
partitioned. -/
theorem projective_iff (X : RObj) : Projective X ↔ PartitionedPresented X := by
  constructor
  · intro _
    let π0 : ofAsm (covAsm X) ⟶ X := Mor.of (covRel X)
    let sct : X ⟶ ofAsm (covAsm X) := Projective.factorThru (𝟙 X) π0
    have hsct : sct ≫ π0 = 𝟙 X := Projective.factorThru_comp _ _
    have : IsSplitMono sct := IsSplitMono.mk' ⟨π0, hsct⟩
    have hQ : PartitionedPresented (ofAsm (covAsm X)) :=
      ⟨covAsm X, covAsm_partitioned X, ⟨Iso.refl _⟩⟩
    exact partitionedPresented_of_isLimit_fork hQ hQ (isSplitMonoEqualizes sct)
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    exact Projective.of_iso e.symm (partitioned_isProjective hQ)

/-- **The projectives are closed under finite limits**: under terminal objects,
binary products and equalizers, from which all finite limits are built. -/
theorem projective_closed :
    (∀ {T : RObj}, IsTerminal T → Projective T)
    ∧ (∀ {X Y : RObj} [Projective X] [Projective Y] {c : BinaryFan X Y}, IsLimit c →
        Projective c.pt)
    ∧ (∀ {X Y : RObj} [Projective X] [Projective Y] {a b : X ⟶ Y} {c : Fork a b}, IsLimit c →
        Projective c.pt) := by
  refine ⟨fun hT => (projective_iff _).mpr (partitionedPresented_of_isTerminal hT),
    fun {X Y} _ _ c hc => (projective_iff _).mpr ?_, fun {X Y} _ _ a b c hc => (projective_iff _).mpr ?_⟩
  · exact partitionedPresented_of_isLimit_binaryFan ((projective_iff X).mp inferInstance)
      ((projective_iff Y).mp inferInstance) hc
  · exact partitionedPresented_of_isLimit_fork ((projective_iff X).mp inferInstance)
      ((projective_iff Y).mp inferInstance) hc

/-! ## A genuine quotient -/

/-- **Non-triviality.** Collapsing the natural numbers to a point is an
epimorphism of the topos and not a monomorphism: the quotients constructed here
identify points. -/
theorem collapseNat_epi_not_mono :
    Epi (ERel.quotMap collapseNat) ∧ ¬ Mono (ERel.quotMap collapseNat) :=
  ⟨inferInstance, fun h => collapseNat_proj.2 ((isMono_iff_mono _).mpr h)⟩

end TreeCalculus.Tree.RObj
