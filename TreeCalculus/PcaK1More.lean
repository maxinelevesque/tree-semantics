/-
# Composition of applicative morphisms

This module formalizes part of Longley's theory of applicative morphisms
(thesis, 1994): relational composition has a uniform application realizer,
and applicative equivalence is transitive. Comparisons use the PCA preorder,
not equality of relations.

* **`pk2MorComp`**: applicative morphisms compose with relational composite.
* **`pk2Equiv_trans`**: `Pk1Equiv P Q → Pk1Equiv Q R → Pk1Equiv P R`.
* **`pk2Equiv_of_exact`**: mutually inverse exact morphisms induce
  applicative equivalence.

Not proved here. Curry numerals, initiality of K1 among decidable morphisms,
and the relativized oracle example are not established in this module.
The later `PcaCanonical*` modules establish the first two; the oracle
example remains open.
-/
import TreeCalculus.PcaK1

namespace TreeCalculus

/-- Composition of unary realizers is realized uniformly. -/
theorem pk2ComposeRealizers (P : Pk1Pca) (f g : P.A) :
    ∃ h, ∀ x y z, P.app g x y → P.app f y z → P.app h x z := by
  let body : Pk1Tm P.A (Option Empty) :=
    .app (.const f) (.app (.const g) (.var none))
  obtain ⟨h, -, hh⟩ := pk1Lam_spec P (fun e : Empty => e.elim) body
  exact ⟨h, fun x y z hxy hyz => hh x z (.app (.const _) (.app (.const _) (.var none) hxy) hyz)⟩

/-- Compose two relation comparisons. -/
theorem pk2Le_trans {X : Type} {P : Pk1Pca} {α β γ : X → P.A → Prop}
    (h : Pk1Le P α β) (h' : Pk1Le P β γ) : Pk1Le P α γ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  obtain ⟨t, ht⟩ := pk2ComposeRealizers P g f
  refine ⟨t, fun x a ha => ?_⟩
  obtain ⟨b, hab, hb⟩ := hf x a ha
  obtain ⟨c, hbc, hc⟩ := hg x b hb
  exact ⟨c, ht a b c hab hbc, hc⟩

/-- Applicative morphisms compose by relational composition. -/
noncomputable def pk2MorComp {P Q R : Pk1Pca} (γ : Pk1Mor P Q)
    (δ : Pk1Mor Q R) : Pk1Mor P R where
  rel := pk1Comp γ.rel δ.rel
  total := by
    intro a
    obtain ⟨b, hb⟩ := γ.total a
    obtain ⟨c, hc⟩ := δ.total b
    exact ⟨c, b, hb, hc⟩
  realized := by
    obtain ⟨r, hr⟩ := γ.realized
    obtain ⟨s, hs⟩ := δ.realized
    obtain ⟨u, hu⟩ := δ.total r
    let body : Pk1Tm R.A (Option (Option Empty)) :=
      .app (.app (.const s) (.app (.app (.const s) (.const u)) (.var (some none)))) (.var none)
    obtain ⟨t, -, ht⟩ := pk1Lam_spec R (fun e : Empty => e.elim) (pk1Lam R.k R.s body)
    refine ⟨t, fun a a' c x x' hac hx hx' => ?_⟩
    obtain ⟨b, hb, hbx⟩ := hx
    obtain ⟨b', hb', hbx'⟩ := hx'
    obtain ⟨rb, rbb, hrb, hrbb, hγ⟩ := hr a a' c b b' hac hb hb'
    obtain ⟨su, sux, hsu, hsux, hδ⟩ := hs r b rb u x hrb hu hbx
    obtain ⟨ss, ssx, hss, hssx, hδ'⟩ := hs rb b' rbb sux x' hrbb hδ hbx'
    obtain ⟨tx, htx, htx'⟩ := pk1Lam_spec R (pk1Ext (fun e : Empty => e.elim) x) body
    have hbody : Pk1Ev R (pk1Ext (pk1Ext (fun e : Empty => e.elim) x) x') body ssx :=
      .app (.app (.const _) (.app (.app (.const _) (.const _) hsu) (.var (some none)) hsux) hss)
        (.var none) hssx
    exact ⟨tx, ssx, ht x tx htx, htx' x' ssx hbody, rbb, hγ, hδ'⟩

/-- Postcomposition preserves comparison. -/
theorem pk2Le_post {X : Type} {P Q : Pk1Pca} {α β : X → P.A → Prop}
    (h : Pk1Le P α β) (δ : Pk1Mor P Q) :
    Pk1Le Q (pk1Comp α δ.rel) (pk1Comp β δ.rel) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := δ.realized
  obtain ⟨u, hu⟩ := δ.total t
  let body : Pk1Tm Q.A (Option Empty) := .app (.app (.const s) (.const u)) (.var none)
  obtain ⟨v, -, hv⟩ := pk1Lam_spec Q (fun e : Empty => e.elim) body
  refine ⟨v, fun x z hz => ?_⟩
  obtain ⟨a, ha, haz⟩ := hz
  obtain ⟨b, hab, hb⟩ := ht x a ha
  obtain ⟨su, out, hsu, hout, hrel⟩ := hs t a b u z hab hu haz
  exact ⟨out, hv z out (.app (.app (.const _) (.const _) hsu) (.var none) hout), b, hb, hrel⟩

/-- Precomposition preserves comparison. -/
theorem pk2Le_pre {X Y : Type} {P : Pk1Pca} (ρ : X → Y → Prop)
    {α β : Y → P.A → Prop} (h : Pk1Le P α β) :
    Pk1Le P (pk1Comp ρ α) (pk1Comp ρ β) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun x z ⟨y, hxy, hyz⟩ => by
    obtain ⟨w, hzw, hw⟩ := ht y z hyz
    exact ⟨w, hzw, y, hxy, hw⟩⟩

/-- Pointwise inclusion gives a comparison. -/
theorem pk2Le_of_subset {X : Type} {P : Pk1Pca} {α β : X → P.A → Prop}
    (h : ∀ x a, α x a → β x a) : Pk1Le P α β :=
  ⟨P.iE, fun x a ha => ⟨a, P.iE_app a, h x a ha⟩⟩

/-- Relational composition is associative up to the PCA preorder. -/
theorem pk2Le_assoc {W X Y : Type} {P : Pk1Pca}
    (α : W → X → Prop) (β : X → Y → Prop) (γ : Y → P.A → Prop) :
    Pk1Le P (pk1Comp (pk1Comp α β) γ) (pk1Comp α (pk1Comp β γ)) :=
  pk2Le_of_subset (by rintro _ _ ⟨_, ⟨_, h1, h2⟩, h3⟩; exact ⟨_, h1, _, h2, h3⟩)

theorem pk2Le_assoc_rev {W X Y : Type} {P : Pk1Pca}
    (α : W → X → Prop) (β : X → Y → Prop) (γ : Y → P.A → Prop) :
    Pk1Le P (pk1Comp α (pk1Comp β γ)) (pk1Comp (pk1Comp α β) γ) :=
  pk2Le_of_subset (by rintro _ _ ⟨_, h1, _, h2, h3⟩; exact ⟨_, ⟨_, h1, h2⟩, h3⟩)

/-- Associativity as equality of relations, used to rearrange composites. -/
theorem pk2Comp_assoc {W X Y Z : Type} (α : W → X → Prop)
    (β : X → Y → Prop) (γ : Y → Z → Prop) :
    pk1Comp (pk1Comp α β) γ = pk1Comp α (pk1Comp β γ) := by
  funext x z
  apply propext
  constructor
  · rintro ⟨y, ⟨w, h1, h2⟩, h3⟩
    exact ⟨w, h1, y, h2, h3⟩
  · rintro ⟨w, h1, y, h2, h3⟩
    exact ⟨y, ⟨w, h1, h2⟩, h3⟩

theorem pk2Comp_id_left {X Y : Type} (α : X → Y → Prop) :
    pk1Comp (fun x x' : X => x = x') α = α := by
  funext x y
  apply propext
  simp [pk1Comp]

theorem pk2Comp_id_right {X Y : Type} (α : X → Y → Prop) :
    pk1Comp α (fun y y' : Y => y = y') = α := by
  funext x y
  apply propext
  simp [pk1Comp]

/-- Applicative equivalence is transitive (Longley's relational notion). -/
theorem pk2Equiv_trans {P Q R : Pk1Pca}
    (h : Pk1Equiv P Q) (h' : Pk1Equiv Q R) : Pk1Equiv P R := by
  obtain ⟨f, g, h1, h2, h3, h4⟩ := h
  obtain ⟨u, v, k1, k2, k3, k4⟩ := h'
  refine ⟨pk2MorComp f u, pk2MorComp v g, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only [pk2MorComp]
  all_goals simp only [pk2Comp_assoc]
  · have step := pk2Le_post (pk2Le_pre f.rel k1) g
    simp only [pk2Comp_id_right, pk2Comp_assoc] at step
    exact pk2Le_trans h1 step
  · have step := pk2Le_post (pk2Le_pre f.rel k2) g
    simp only [pk2Comp_id_right, pk2Comp_assoc] at step
    exact pk2Le_trans step h2
  · have step := pk2Le_post (pk2Le_pre v.rel h3) u
    simp only [pk2Comp_id_right, pk2Comp_assoc] at step
    exact pk2Le_trans k3 step
  · have step := pk2Le_post (pk2Le_pre v.rel h4) u
    simp only [pk2Comp_id_right, pk2Comp_assoc] at step
    exact pk2Le_trans step k4

/-- A single-valued exact morphism induces a Longley applicative morphism. -/
noncomputable def pk2MorOfExact {P Q : Pk1Pca} (f : P.A → Q.A)
    (h : Tree.ExactMor P.app Q.app f) : Pk1Mor P Q where
  rel := fun a b => b = f a
  total := fun a => ⟨f a, rfl⟩
  realized := by
    obtain ⟨r, hr⟩ := h
    refine ⟨r, fun a a' c b b' hac hb hb' => ?_⟩
    subst b
    subst b'
    obtain ⟨x, hx, hx'⟩ := hr a
    exact ⟨x, f c, hx, (hx' a' (f c)).mpr ⟨c, hac, rfl⟩, rfl⟩

/-- Mutually inverse exact morphisms induce applicative equivalence. -/
theorem pk2Equiv_of_exact {P Q : Pk1Pca} (f : P.A → Q.A) (g : Q.A → P.A)
    (hf : Tree.ExactMor P.app Q.app f) (hg : Tree.ExactMor Q.app P.app g)
    (hgf : ∀ a, g (f a) = a) (hfg : ∀ b, f (g b) = b) : Pk1Equiv P Q := by
  let F := pk2MorOfExact f hf
  let G := pk2MorOfExact g hg
  have p : ∀ a b, pk1Comp F.rel G.rel a b ↔ a = b := by
    intro a b
    change (∃ x, x = f a ∧ b = g x) ↔ a = b
    constructor
    · rintro ⟨_, rfl, h⟩
      rw [hgf] at h
      exact h.symm
    · intro h
      exact ⟨f a, rfl, h.symm.trans (hgf a).symm⟩
  have q : ∀ a b, pk1Comp G.rel F.rel a b ↔ a = b := by
    intro a b
    change (∃ x, x = g a ∧ b = f x) ↔ a = b
    constructor
    · rintro ⟨_, rfl, h⟩
      rw [hfg] at h
      exact h.symm
    · intro h
      exact ⟨g a, rfl, h.symm.trans (hfg a).symm⟩
  exact ⟨F, G, pk2Le_of_subset (fun a b h => (p a b).mpr h),
    pk2Le_of_subset (fun a b h => (p a b).mp h),
    pk2Le_of_subset (fun a b h => (q a b).mpr h),
    pk2Le_of_subset (fun a b h => (q a b).mp h)⟩

end TreeCalculus
