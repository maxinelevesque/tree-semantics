/-
# Boolean-decoding applicative morphisms

**pcn14Decidable** means that one target element decodes every image of
both source Booleans to the actual target Booleans. This is distinct from
decidable equality of a PCA. **pcn14Decidable_id**,
**pcn14Decidable_comp**, **pcn14Decidable_le**, and
**pcn14Decidable_congr** establish identity, composition, downward closure,
and invariance under mutual preorder comparison.

Prior work. This is Longley's Boolean-decoding notion (thesis, Definition
2.4.14); the relational closure laws are formalized here for the chosen weak
PCA interface. Attribution follows the retained round-12 literature survey,
section P; no new mathematical notion or fresh literature reading is claimed.

Not proved here. These closure properties alone do not establish K1
initiality or numeral preservation. The reverse initiality comparison is
constructed with a decoder on every representative in a separate module.
-/
import TreeCalculus.PcaCanonicalBase

namespace TreeCalculus

def pcn14Decidable {P Q : Pk1Pca} (γ : Pk1Mor P Q) : Prop :=
  ∃ d : Q.A, (∀ b, γ.rel P.k b → Q.app d b Q.k) ∧
    (∀ b, γ.rel P.ffE b → Q.app d b Q.ffE)

theorem pcn14Decidable_id (P : Pk1Pca) : pcn14Decidable (pk1MorId P) :=
  ⟨P.iE, (by rintro b rfl; exact P.iE_app _),
    (by rintro b rfl; exact P.iE_app _)⟩

theorem pcn14Decidable_le {P Q : Pk1Pca} {γ δ : Pk1Mor P Q}
    (h : Pk1Le Q γ.rel δ.rel) (hd : pcn14Decidable δ) : pcn14Decidable γ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨d, hdT, hdF⟩ := hd
  obtain ⟨out, hout⟩ := pk2ComposeRealizers Q d t
  refine ⟨out, ?_, ?_⟩
  · intro b hb
    obtain ⟨b', hab, hb'⟩ := ht P.k b hb
    exact hout b b' Q.k hab (hdT b' hb')
  · intro b hb
    obtain ⟨b', hab, hb'⟩ := ht P.ffE b hb
    exact hout b b' Q.ffE hab (hdF b' hb')

theorem pcn14Decidable_congr {P Q : Pk1Pca} {γ δ : Pk1Mor P Q}
    (h : Pk1Le Q γ.rel δ.rel) (h' : Pk1Le Q δ.rel γ.rel) :
    pcn14Decidable γ ↔ pcn14Decidable δ :=
  ⟨pcn14Decidable_le h', pcn14Decidable_le h⟩

theorem pcn14Decidable_comp {P Q R : Pk1Pca}
    (γ : Pk1Mor P Q) (δ : Pk1Mor Q R)
    (hγ : pcn14Decidable γ) (hδ : pcn14Decidable δ) :
    pcn14Decidable (pk2MorComp γ δ) := by
  obtain ⟨dγ, hγT, hγF⟩ := hγ
  obtain ⟨dδ, hδT, hδF⟩ := hδ
  obtain ⟨dΓ, hdΓ⟩ := δ.total dγ
  obtain ⟨r, hr⟩ := δ.realized
  let d := pcn14Lam R (pcn14Empty R)
    (.app (.const dδ) (.app (.app (.const r) (.const dΓ)) (.var none)))
  refine ⟨d, ?_, ?_⟩
  · rintro b ⟨a, ha, hb⟩
    obtain ⟨rd, out, h1, h2, h3⟩ := hr dγ a Q.k dΓ b (hγT a ha) hdΓ hb
    exact pcn14Lam_spec R (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (hδT out h3))
  · rintro b ⟨a, ha, hb⟩
    obtain ⟨rd, out, h1, h2, h3⟩ := hr dγ a Q.ffE dΓ b (hγF a ha) hdΓ hb
    exact pcn14Lam_spec R (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (hδF out h3))

end TreeCalculus
