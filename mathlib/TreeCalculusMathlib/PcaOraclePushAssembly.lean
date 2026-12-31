/-
# Assembly-level transport, through actual tracked maps

Relations and tracked functions are parameters here, so no large new category
framework is needed. Transport uses EVERY representative of an applicative
morphism; its tracking theorem applies the morphism's actual application
tracker. Identity/composition are proved for realization relations, and
realized comparisons lift uniformly. The tree specialization constructs the
repository's actual Tree.Asm and Tree.Asm.Hom, not a parallel target category.

Not proved here. No adjoints, geometric morphisms, topos construction or topos
equivalence. An assembly transport theorem alone supplies none of these.
-/
import TreeCalculusMathlib.PcaOraclePushTree

set_option backward.isDefEq.respectTransparency false

namespace TreeCalculus.Bridge

def popTracked (P : Pk1Pca) {X Y : Type} (ρ : X → P.A → Prop) (σ : Y → P.A → Prop)
    (f : X → Y) (e : P.A) : Prop :=
  ∀ x a, ρ x a → ∃ b, P.app e a b ∧ σ (f x) b

def popTransport {P Q : Pk1Pca} (γ : Pk1Mor P Q) {X : Type}
    (ρ : X → P.A → Prop) (x : X) (b : Q.A) : Prop :=
  ∃ a, ρ x a ∧ γ.rel a b

theorem popTransport_inhabited {P Q : Pk1Pca} (γ : Pk1Mor P Q) {X : Type}
    (ρ : X → P.A → Prop) (hρ : ∀ x, ∃ a, ρ x a) (x : X) :
    ∃ b, popTransport γ ρ x b := by
  obtain ⟨a, ha⟩ := hρ x
  obtain ⟨b, hb⟩ := γ.total a
  exact ⟨b, a, ha, hb⟩

theorem popTransport_identity (P : Pk1Pca) {X : Type} (ρ : X → P.A → Prop) :
    popTransport (pk1MorId P) ρ = ρ := by
  funext x a
  apply propext
  simp [popTransport, pk1MorId]

theorem popTransport_composition {P Q R : Pk1Pca} (γ : Pk1Mor P Q) (δ : Pk1Mor Q R)
    {X : Type} (ρ : X → P.A → Prop) :
    popTransport (pk2MorComp γ δ) ρ = popTransport δ (popTransport γ ρ) := by
  funext x c
  apply propext
  change (∃ a, ρ x a ∧ ∃ b, γ.rel a b ∧ δ.rel b c) ↔
    (∃ b, (∃ a, ρ x a ∧ γ.rel a b) ∧ δ.rel b c)
  constructor
  · rintro ⟨a, ha, b, hab, hbc⟩
    exact ⟨b, ⟨a, ha, hab⟩, hbc⟩
  · rintro ⟨b, ⟨a, ha, hab⟩, hbc⟩
    exact ⟨a, ha, b, hab, hbc⟩

/-- No representative is chosen uniformly as a function of x. -/
theorem popTracked_transport {P Q : Pk1Pca} (γ : Pk1Mor P Q) {X Y : Type}
    {ρ : X → P.A → Prop} {σ : Y → P.A → Prop} {f : X → Y} {e : P.A}
    (he : popTracked P ρ σ f e) :
    ∃ t : Q.A, popTracked Q (popTransport γ ρ) (popTransport γ σ) f t := by
  obtain ⟨eΓ, heΓ⟩ := γ.total e
  obtain ⟨r, hr⟩ := γ.realized
  let body : Pk1Tm Q.A (Option Empty) := .app (.app (.const r) (.const eΓ)) (.var none)
  refine ⟨pcn14Lam Q (pcn14Empty Q) body, ?_⟩
  rintro x aΓ ⟨a, ha, haΓ⟩
  obtain ⟨b, heb, hb⟩ := he x a ha
  obtain ⟨re, out, h1, h2, hout⟩ := hr e a b eΓ aΓ heb heΓ haΓ
  exact ⟨out, pcn14Lam_spec Q
    (.app (.app (.const _) (.const _) h1) (.var none) h2), b, hb, hout⟩

theorem popTracked_composition (P : Pk1Pca) {X Y Z : Type}
    {ρ : X → P.A → Prop} {σ : Y → P.A → Prop} {τ : Z → P.A → Prop}
    {f : X → Y} {g : Y → Z} {e d : P.A}
    (he : popTracked P ρ σ f e) (hd : popTracked P σ τ g d) :
    ∃ t, popTracked P ρ τ (g ∘ f) t := by
  obtain ⟨t, ht⟩ := pk2ComposeRealizers P d e
  refine ⟨t, fun x a ha => ?_⟩
  obtain ⟨b, hab, hb⟩ := he x a ha
  obtain ⟨c, hbc, hc⟩ := hd (f x) b hb
  exact ⟨c, ht a b c hab hbc, hc⟩

theorem popTransport_comparison {P Q : Pk1Pca} {γ δ : Pk1Mor P Q}
    (h : Pk1Le Q γ.rel δ.rel) {X : Type} (ρ : X → P.A → Prop) :
    ∃ t, popTracked Q (popTransport γ ρ) (popTransport δ ρ) id t := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rintro x b ⟨a, ha, hab⟩
  obtain ⟨c, hbc, hac⟩ := ht a b hab
  exact ⟨c, hbc, a, ha, hac⟩

/-- Every one of the four applicative comparisons has an assembly-level
tracked identity map. Opposing arrows alone would not prove this result. -/
theorem popAssembly_roundtrip {P Q : Pk1Pca}
    (F : Pk1Mor P Q) (G : Pk1Mor Q P)
    (h1 : Pk1Le P (fun a b => a = b) (pk1Comp F.rel G.rel))
    (h2 : Pk1Le P (pk1Comp F.rel G.rel) (fun a b => a = b))
    (h3 : Pk1Le Q (fun a b => a = b) (pk1Comp G.rel F.rel))
    (h4 : Pk1Le Q (pk1Comp G.rel F.rel) (fun a b => a = b))
    {X Y : Type} (ρ : X → P.A → Prop) (σ : Y → Q.A → Prop) :
    (∃ t, popTracked P ρ (popTransport G (popTransport F ρ)) id t) ∧
    (∃ t, popTracked P (popTransport G (popTransport F ρ)) ρ id t) ∧
    (∃ t, popTracked Q σ (popTransport F (popTransport G σ)) id t) ∧
    (∃ t, popTracked Q (popTransport F (popTransport G σ)) σ id t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [popTransport_identity, popTransport_composition] using
      popTransport_comparison (γ := pk1MorId P) (δ := pk2MorComp F G) h1 ρ
  · simpa only [popTransport_identity, popTransport_composition] using
      popTransport_comparison (γ := pk2MorComp F G) (δ := pk1MorId P) h2 ρ
  · simpa only [popTransport_identity, popTransport_composition] using
      popTransport_comparison (γ := pk1MorId Q) (δ := pk2MorComp G F) h3 σ
  · simpa only [popTransport_identity, popTransport_composition] using
      popTransport_comparison (γ := pk2MorComp G F) (δ := pk1MorId Q) h4 σ

def popToTreeAssembly {P : Pk1Pca} (γ : Pk1Mor P pk1Tree) (X : Type)
    (ρ : X → P.A → Prop) (hρ : ∀ x, ∃ a, ρ x a) : Tree.Asm where
  carrier := X
  real := popTransport γ ρ
  inhab := popTransport_inhabited γ ρ hρ

def popToTreeAssembly_map {P : Pk1Pca} (γ : Pk1Mor P pk1Tree) {X Y : Type}
    (ρ : X → P.A → Prop) (σ : Y → P.A → Prop)
    (hρ : ∀ x, ∃ a, ρ x a) (hσ : ∀ y, ∃ a, σ y a)
    (f : X → Y) (e : P.A) (he : popTracked P ρ σ f e) :
    Tree.Asm.Hom (popToTreeAssembly γ X ρ hρ) (popToTreeAssembly γ Y σ hσ) where
  fn := f
  tracked := popTracked_transport γ he

/-- Comparisons, not bare opposing arrows, yield these tracked identity maps. -/
theorem popTreeAssembly_comparisons {P : Pk1Pca} (γ δ : Pk1Mor P pk1Tree)
    (h : Pk1Le pk1Tree γ.rel δ.rel) (h' : Pk1Le pk1Tree δ.rel γ.rel)
    (X : Type) (ρ : X → P.A → Prop) (hρ : ∀ x, ∃ a, ρ x a) :
    (∃ f : Tree.Asm.Hom (popToTreeAssembly γ X ρ hρ) (popToTreeAssembly δ X ρ hρ), f.fn = id) ∧
    (∃ g : Tree.Asm.Hom (popToTreeAssembly δ X ρ hρ) (popToTreeAssembly γ X ρ hρ), g.fn = id) := by
  obtain ⟨t, ht⟩ := popTransport_comparison h ρ
  obtain ⟨s, hs⟩ := popTransport_comparison h' ρ
  exact ⟨⟨⟨id, t, ht⟩, rfl⟩, ⟨⟨id, s, hs⟩, rfl⟩⟩

end TreeCalculus.Bridge
