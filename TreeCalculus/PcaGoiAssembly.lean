/-
# Concrete products, restrictions, and covers of generic assemblies

**`generic`** is the assembly of PCA elements realized by themselves.
**`asmProd`**, `asmFst`, `asmSnd`, and **`asmPair`** give binary products;
`asmPair_unique` proves their universal property. **`restrict`** keeps
exactly the realizers of a subset. **`Cover`** is the usual uniform
realizer-lifting condition, and **`cover_descend`** factors tracked maps
constant on a cover's fibers. `imageAsm` realizes an image point by any
realizer of one of its preimages.

Prior work. These are the standard assembly constructions used in
Longley, Realizability Toposes and Language Semantics (1995), chapter 2.
The converse below uses products, restrictions, and covers; preservation
of products alone is not asserted to transport a partial application
domain. Johnstone, Geometric morphisms of realizability toposes (2013),
https://www.tac.mta.ca/tac/volumes/28/9/28-09.pdf, concerns the further
topos-level comparison, which is outside the present construction.

Not proved here. This module does not axiomatize all regular categories,
identify covers categorically with regular epimorphisms, or construct
full realizability toposes or geometric morphisms.
-/
import TreeCalculus.AsmGenMor
import TreeCalculus.PcaCanonicalNum

namespace TreeCalculus.Goi

noncomputable section

/-- PCA elements, each realized by exactly itself. -/
def generic (P : Pk1Pca) : AsmGen.Asm P :=
  ⟨P.A, fun x a => x = a, fun x => ⟨x, rfl⟩⟩

/-- Every element realizes every point of a codiscrete assembly. -/
def codiscrete (P : Pk1Pca) (X : Type) : AsmGen.Asm P :=
  ⟨X, fun _ _ => True, fun _ => ⟨P.k, trivial⟩⟩

/-- Every function into a codiscrete assembly is tracked. -/
def toCodiscrete {P : Pk1Pca} {X : AsmGen.Asm P} {Y : Type}
    (f : X.carrier → Y) : AsmGen.Hom X (codiscrete P Y) :=
  ⟨f, P.iE, fun _ a _ => ⟨a, P.iE_app a, trivial⟩⟩

/-- The product uses the committed Curry pairing of realizers. -/
def asmProd {P : Pk1Pca} (X Y : AsmGen.Asm P) : AsmGen.Asm P where
  carrier := X.carrier × Y.carrier
  real xy p := ∃ a b, X.real xy.1 a ∧ Y.real xy.2 b ∧ p = pcn14Pair P a b
  inhab := by
    intro xy
    obtain ⟨a, ha⟩ := X.inhab xy.1
    obtain ⟨b, hb⟩ := Y.inhab xy.2
    exact ⟨pcn14Pair P a b, a, b, ha, hb, rfl⟩

/-- The first projection is tracked by the Curry first projection. -/
def asmFst {P : Pk1Pca} (X Y : AsmGen.Asm P) : AsmGen.Hom (asmProd X Y) X :=
  ⟨Prod.fst, pcn14Fst P, by
    rintro xy p ⟨a, b, ha, _, rfl⟩
    exact ⟨a, pcn14Fst_spec P a b, ha⟩⟩

/-- The second projection is tracked by the Curry second projection. -/
def asmSnd {P : Pk1Pca} (X Y : AsmGen.Asm P) : AsmGen.Hom (asmProd X Y) Y :=
  ⟨Prod.snd, pcn14Snd P, by
    rintro xy p ⟨a, b, _, hb, rfl⟩
    exact ⟨b, pcn14Snd_spec P a b, hb⟩⟩

/-- Pairing two tracked maps is tracked by pairing their computed outputs. -/
def asmPair {P : Pk1Pca} {Z X Y : AsmGen.Asm P}
    (f : AsmGen.Hom Z X) (g : AsmGen.Hom Z Y) : AsmGen.Hom Z (asmProd X Y) :=
  ⟨fun z => (f.fn z, g.fn z), by
    obtain ⟨s, hs⟩ := f.tracked
    obtain ⟨t, ht⟩ := g.tracked
    refine ⟨pcn14Lam P (pcn14Empty P)
      (pcn14PairTm P (.app (.const s) (.var none)) (.app (.const t) (.var none))), ?_⟩
    intro z a ha
    obtain ⟨b, hab, hb⟩ := hs z a ha
    obtain ⟨c, hac, hc⟩ := ht z a ha
    exact ⟨pcn14Pair P b c, pcn14Lam_spec P (pcn14PairTm_ev P
      (.app (.const _) (.var none) hab) (.app (.const _) (.var none) hac)),
      b, c, hb, hc, rfl⟩⟩

/-- First projection of a paired assembly map. -/
theorem asmFst_pair {P : Pk1Pca} {Z X Y : AsmGen.Asm P}
    (f : AsmGen.Hom Z X) (g : AsmGen.Hom Z Y) :
    AsmGen.comp (asmFst X Y) (asmPair f g) = f := AsmGen.Hom.ext rfl

/-- Second projection of a paired assembly map. -/
theorem asmSnd_pair {P : Pk1Pca} {Z X Y : AsmGen.Asm P}
    (f : AsmGen.Hom Z X) (g : AsmGen.Hom Z Y) :
    AsmGen.comp (asmSnd X Y) (asmPair f g) = g := AsmGen.Hom.ext rfl

/-- The two projection equations determine the map into the product. -/
theorem asmPair_unique {P : Pk1Pca} {Z X Y : AsmGen.Asm P}
    (h : AsmGen.Hom Z (asmProd X Y)) (f : AsmGen.Hom Z X) (g : AsmGen.Hom Z Y)
    (hf : AsmGen.comp (asmFst X Y) h = f)
    (hg : AsmGen.comp (asmSnd X Y) h = g) : h = asmPair f g := by
  apply AsmGen.Hom.ext
  funext z
  exact Prod.ext (congrArg (fun k => k.fn z) hf) (congrArg (fun k => k.fn z) hg)

/-- Restriction to a subset changes no realizers at its retained points. -/
def restrict {P : Pk1Pca} (X : AsmGen.Asm P) (S : X.carrier → Prop) : AsmGen.Asm P :=
  ⟨Subtype S, fun x a => X.real x.val a, fun x => X.inhab x.val⟩

/-- The inclusion of a restricted assembly is tracked by identity. -/
def restrictIncl {P : Pk1Pca} (X : AsmGen.Asm P) (S : X.carrier → Prop) :
    AsmGen.Hom (restrict X S) X :=
  ⟨Subtype.val, P.iE, fun _ a ha => ⟨a, P.iE_app a, ha⟩⟩

/-- A map whose values lie in a subset factors through the restriction. -/
def restrictLift {P : Pk1Pca} {Z X : AsmGen.Asm P} (f : AsmGen.Hom Z X)
    (S : X.carrier → Prop) (h : ∀ z, S (f.fn z)) : AsmGen.Hom Z (restrict X S) :=
  ⟨fun z => ⟨f.fn z, h z⟩, f.tracked⟩

/-- Uniform lifting of every target realizer to a realizer of a preimage. -/
def Cover {P : Pk1Pca} {X Y : AsmGen.Asm P} (f : AsmGen.Hom X Y) : Prop :=
  ∃ t, ∀ y a, Y.real y a →
    ∃ x b, f.fn x = y ∧ P.app t a b ∧ X.real x b

/-- A cover is surjective on its underlying sets. -/
theorem cover_surjective {P : Pk1Pca} {X Y : AsmGen.Asm P}
    {f : AsmGen.Hom X Y} (h : Cover f) : ∀ y, ∃ x, f.fn x = y := by
  intro y
  obtain ⟨a, ha⟩ := Y.inhab y
  obtain ⟨t, ht⟩ := h
  obtain ⟨x, _, hx, _, _⟩ := ht y a ha
  exact ⟨x, hx⟩

/-- Descent along a cover: the descended underlying function is tracked. -/
def cover_descend {P : Pk1Pca} {X Y Z : AsmGen.Asm P}
    (f : AsmGen.Hom X Y) (hf : Cover f) (g : AsmGen.Hom X Z)
    (k : Y.carrier → Z.carrier) (hk : ∀ x, g.fn x = k (f.fn x)) :
    AsmGen.Hom Y Z :=
  ⟨k, by
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := g.tracked
    obtain ⟨u, hu⟩ := pk2ComposeRealizers P t s
    refine ⟨u, fun y a ha => ?_⟩
    obtain ⟨x, b, hx, hab, hb⟩ := hs y a ha
    obtain ⟨c, hbc, hc⟩ := ht x b hb
    rw [hk, hx] at hc
    exact ⟨c, hu a b c hab hbc, hc⟩⟩

/-- The image assembly of a surjection, before forgetting preimage realizers. -/
def imageAsm {P : Pk1Pca} {X Y : AsmGen.Asm P} (f : AsmGen.Hom X Y)
    (hs : ∀ y, ∃ x, f.fn x = y) : AsmGen.Asm P where
  carrier := Y.carrier
  real y a := ∃ x, f.fn x = y ∧ X.real x a
  inhab := by
    intro y
    obtain ⟨x, hx⟩ := hs y
    obtain ⟨a, ha⟩ := X.inhab x
    exact ⟨a, x, hx, ha⟩

/-- A map factors through its image with the same input realizer. -/
def imageMap {P : Pk1Pca} {X Y : AsmGen.Asm P} (f : AsmGen.Hom X Y) (hs) :
    AsmGen.Hom X (imageAsm f hs) :=
  ⟨f.fn, P.iE, fun x a ha => ⟨a, P.iE_app a, x, rfl, ha⟩⟩

end

end TreeCalculus.Goi
