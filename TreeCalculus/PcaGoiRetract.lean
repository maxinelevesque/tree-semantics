/-
# What a K1 retract of GoI would have to decode

**`ApplicativeRetract`** asks for a round trip isomorphic to the identity
only on the smaller PCA. **`k1Retract_iff_decidableBack`** proves that K1
is an applicative retract of any PCA P exactly when there is a decidable
applicative morphism P to K1. When it exists, the forward leg can always
be the canonical Curry-numeral morphism, not an unspecified embedding.
**`k1Retract_iff_numeralDecoder`** equivalently requires a backward
morphism whose every representative of the nth Curry numeral can be
decoded uniformly to the raw natural number n.

Prior work. The proof combines Longley's K1 initiality (thesis, 1995,
Proposition 2.4.18) and decidability of a retract leg (Theorem 2.5.3), as
already formalized in `PcaCanonicalNuDec` and `PcaCanonicalEquiv`.
This criterion does not identify equality of arbitrary GoI elements with
decidability of a morphism.

Not proved here. Existence or nonexistence of the required backward
decoder on all `Map Nat Nat` is not decided. Uncountability of the carrier
does not by itself rule out a total relation to K1: the full relation is
always an applicative morphism. The later closed-term presentation
isolates the more concrete decoding obligation on denotations. No
unconditional retract of the full GoI algebra is claimed.
-/
import TreeCalculus.PcaGoiCompare

namespace TreeCalculus.Goi

noncomputable section

/-- A retract has both comparisons on P; no round-trip condition is imposed on Q. -/
def ApplicativeRetract (P Q : Pk1Pca) : Prop :=
  ∃ (γ : Pk1Mor P Q) (δ : Pk1Mor Q P),
    Pk1Le P (fun a a' => a = a') (pk1Comp γ.rel δ.rel) ∧
    Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a')

/-- Every K1 endomorphism receives the identity comparison; a decoder
is required only for the opposite comparison. -/
theorem k1Endomorphism_outward (θ : Pk1Mor pk1K1 pk1K1) :
    Pk1Le pk1K1 (fun a a' => a = a') θ.rel :=
  pk2Le_trans (pcn14Initiality pk1K1 (pk1MorId pk1K1)
    (pcn14Decidable_id pk1K1)).2 (pcn14Nu_le pk1K1 θ)

/-- The unconditional full relation has no Boolean decoder into a
nontrivial target; its existence does not answer the retract question. -/
theorem fullMor_not_decidable (P Q : Pk1Pca) (hnt : ∃ a b : Q.A, a ≠ b) :
    ¬ pcn14Decidable (fullMor P Q) := by
  rintro ⟨d, hdT, hdF⟩
  obtain ⟨a, b, hab⟩ := hnt
  exact hab (Q.trivial_of_k_eq_ff (Q.det (hdT Q.k trivial) (hdF Q.k trivial)) a b)

/-- Every decidable K1 endomorphism is isomorphic to its identity. -/
theorem k1Endomorphism_comparisons (θ : Pk1Mor pk1K1 pk1K1) (hθ : pcn14Decidable θ) :
    Pk1Le pk1K1 (fun a a' => a = a') θ.rel ∧
    Pk1Le pk1K1 θ.rel (fun a a' => a = a') := by
  obtain ⟨nuId, idNu⟩ := pcn14Initiality pk1K1 (pk1MorId pk1K1) (pcn14Decidable_id pk1K1)
  obtain ⟨nuθ, θnu⟩ := pcn14Initiality pk1K1 θ hθ
  exact ⟨pk2Le_trans idNu nuθ, pk2Le_trans θnu nuId⟩

/-- A decidable backward morphism gives a K1 retract with canonical forward leg. -/
theorem canonicalRetractComparisons {P : Pk1Pca} (δ : Pk1Mor P pk1K1)
    (hδ : pcn14Decidable δ) :
    Pk1Le pk1K1 (fun a a' => a = a') (pk1Comp (pcn14Nu P).rel δ.rel) ∧
    Pk1Le pk1K1 (pk1Comp (pcn14Nu P).rel δ.rel) (fun a a' => a = a') :=
  k1Endomorphism_comparisons (pk2MorComp (pcn14Nu P) δ)
    (pcn14Decidable_comp (pcn14Nu P) δ (pcn14Nu_decidable P) hδ)

/-- K1 is a retract precisely when a Boolean-decoding backward morphism exists. -/
theorem k1Retract_iff_decidableBack (P : Pk1Pca) :
    ApplicativeRetract pk1K1 P ↔ ∃ δ : Pk1Mor P pk1K1, pcn14Decidable δ := by
  constructor
  · rintro ⟨γ, δ, _, h⟩
    exact ⟨δ, pcn14Decidable_retraction γ δ h⟩
  · rintro ⟨δ, hd⟩
    obtain ⟨h, h'⟩ := canonicalRetractComparisons δ hd
    exact ⟨pcn14Nu P, δ, h, h'⟩

/-- One K1 program decodes every backward representative of every Curry numeral. -/
def NumeralDecoder {P : Pk1Pca} (δ : Pk1Mor P pk1K1) : Prop :=
  ∃ d : Nat, ∀ n b, δ.rel (pcn14Num P n) b → pk1K1.app d b n

/-- Decoding all numeral representatives is exactly the inward round-trip comparison. -/
theorem numeralDecoder_iff_comparison {P : Pk1Pca} (δ : Pk1Mor P pk1K1) :
    NumeralDecoder δ ↔
      Pk1Le pk1K1 (pk1Comp (pcn14Nu P).rel δ.rel) (fun a a' => a = a') := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun n b h => ?_⟩
    obtain ⟨a, ha, hab⟩ := h
    change a = pcn14Num P n at ha
    subst a
    exact ⟨n, hd n b hab, rfl⟩
  · rintro ⟨d, hd⟩
    refine ⟨d, fun n b hb => ?_⟩
    obtain ⟨out, hout, hn⟩ := hd n b ⟨pcn14Num P n, rfl, hb⟩
    exact hn.symm ▸ hout

/-- A precise numeral-decoding formulation of the remaining retract question. -/
theorem k1Retract_iff_numeralDecoder (P : Pk1Pca) :
    ApplicativeRetract pk1K1 P ↔ ∃ δ : Pk1Mor P pk1K1, NumeralDecoder δ := by
  rw [k1Retract_iff_decidableBack]
  constructor
  · rintro ⟨δ, hd⟩
    exact ⟨δ, (numeralDecoder_iff_comparison δ).mpr (canonicalRetractComparisons δ hd).2⟩
  · rintro ⟨δ, hd⟩
    exact ⟨δ, pcn14Decidable_retraction (pcn14Nu P) δ
      ((numeralDecoder_iff_comparison δ).mp hd)⟩

/-- The full-carrier GoI question reduces to this explicit decoder obligation. -/
theorem goiRetract_iff_numeralDecoder :
    ApplicativeRetract pk1K1 pk1Goi ↔
      ∃ δ : Pk1Mor pk1Goi pk1K1, NumeralDecoder δ :=
  k1Retract_iff_numeralDecoder pk1Goi

end

end TreeCalculus.Goi
