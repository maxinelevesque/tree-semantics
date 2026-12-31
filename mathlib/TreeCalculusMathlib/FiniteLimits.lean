import TreeCalculusMathlib.Category
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Tree.RObj

/-- Pairing descends to the quotient of functional relations. -/
def Mor.pair {X Y Z : RObj} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ prod X Y :=
  Quotient.liftOn₂ f g (fun F G => Mor.of (pairR F G))
    (fun _ _ _ _ hF hG => Mor.sound (pair_congr hF hG))

theorem Mor.pair_fst {X Y Z : RObj} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Mor.pair f g ≫ Mor.of (fstR X Y) = f :=
  Quotient.inductionOn₂ f g fun F G => Mor.sound (fst_pair F G)

theorem Mor.pair_snd {X Y Z : RObj} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Mor.pair f g ≫ Mor.of (sndR X Y) = g :=
  Quotient.inductionOn₂ f g fun F G => Mor.sound (snd_pair F G)

theorem Mor.pair_unique {X Y Z : RObj} (f : Z ⟶ X) (g : Z ⟶ Y)
    (h : Z ⟶ prod X Y) (h₁ : h ≫ Mor.of (fstR X Y) = f)
    (h₂ : h ≫ Mor.of (sndR X Y) = g) : h = Mor.pair f g := by
  revert h₁ h₂
  exact Quotient.inductionOn₃ h f g fun H F G h₁ h₂ =>
    Mor.sound (RObj.pair_unique H (Mor.exact h₁) (Mor.exact h₂))

/-- The core product realizes Mathlib's binary-product universal property. -/
def productIsLimit (X Y : RObj) :
    IsLimit (BinaryFan.mk (C := RObj) (Mor.of (fstR X Y) : prod X Y ⟶ X)
      (Mor.of (sndR X Y) : prod X Y ⟶ Y)) :=
  BinaryFan.isLimitMk (fun s => Mor.pair s.fst s.snd)
    (fun s => Mor.pair_fst s.fst s.snd) (fun s => Mor.pair_snd s.fst s.snd)
    (fun s m h₁ h₂ => Mor.pair_unique s.fst s.snd m h₁ h₂)

instance : HasTerminal RObj := by
  let (X : RObj) : Nonempty (X ⟶ one) := ⟨Mor.of (toOne X)⟩
  let (X : RObj) : Subsingleton (X ⟶ one) := ⟨Mor.toOne_unique⟩
  exact hasTerminal_of_unique one

instance (X Y : RObj) : HasLimit (CategoryTheory.Limits.pair X Y) :=
  ⟨⟨_, productIsLimit X Y⟩⟩

instance : HasBinaryProducts RObj := hasBinaryProducts_of_hasLimit_pair RObj

instance : HasFiniteProducts RObj := hasFiniteProducts_of_has_binary_and_terminal

/-- A fork formed from representatives of two quotient morphisms. -/
def equalizerFork {X Y : RObj} (F G : FRel X Y) : Fork (C := RObj) (Mor.of F : X ⟶ Y) (Mor.of G : X ⟶ Y) :=
  Fork.ofι (Mor.of (incl (eqPred F G))) (Mor.sound (eqz_cond F G))

/-- Exact factorization through the core equalizer, at the quotient level. -/
theorem equalizer_existsUnique {X Y Z : RObj} (F G : FRel X Y) (h : Z ⟶ X)
    (hh : h ≫ Mor.of F = h ≫ Mor.of G) :
    ∃! k : Z ⟶ sub (eqPred F G), k ≫ Mor.of (incl (eqPred F G)) = h := by
  revert hh
  refine Quotient.inductionOn h fun H hh => ?_
  obtain ⟨K, hK, huniq⟩ := eqz_universal F G H (Mor.exact hh)
  refine ⟨Mor.of K, Mor.sound hK, ?_⟩
  intro k hk
  revert hk
  exact Quotient.inductionOn k fun K' hk => Mor.sound (huniq K' (Mor.exact hk))

noncomputable def equalizerIsLimit {X Y : RObj} (F G : FRel X Y) :
    IsLimit (equalizerFork F G) :=
  Fork.IsLimit.ofExistsUnique (fun s => equalizer_existsUnique F G s.ι s.condition)

instance {X Y : RObj} (f g : X ⟶ Y) : HasLimit (parallelPair f g) := by
  exact Quotient.inductionOn₂ f g fun F G => ⟨⟨_, equalizerIsLimit F G⟩⟩

instance : HasEqualizers RObj := hasEqualizers_of_hasLimit_parallelPair RObj

/-- The realizability category has all finite limits in Mathlib's sense. -/
instance : HasFiniteLimits RObj := hasFiniteLimits_of_hasEqualizers_and_finite_products

end TreeCalculus.Tree.RObj
