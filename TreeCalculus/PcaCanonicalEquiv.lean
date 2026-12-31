/-
# Decidability of the legs of an applicative equivalence

**pcn14Decidable_retraction** constructs an all-representative Boolean
decoder from a comparison of a composite with the identity.
**pcn14Equiv_decidable** gives decidability of both legs of any specified
applicative equivalence.

Prior work. Decidability of equivalence legs is part of Longley's thesis,
Theorem 2.5.3. This module formalizes the needed comparison direction in the
repository's weak PCA interface. Attribution follows the retained round-12
literature survey, section P, rather than a new reading of Longley--Normann.

Not proved here. These results do not assume or establish decidable equality
of the source or target PCA. Canonical numeral criterion transport is separate.
-/
import TreeCalculus.PcaCanonicalDecidable

namespace TreeCalculus

theorem pcn14Decidable_retraction {P Q : Pk1Pca}
    (γ : Pk1Mor P Q) (δ : Pk1Mor Q P)
    (h : Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a')) :
    pcn14Decidable δ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨qT, hqT⟩ := γ.total P.k
  obtain ⟨qF, hqF⟩ := γ.total P.ffE
  obtain ⟨bT, hbT⟩ := δ.total qT
  obtain ⟨bF, hbF⟩ := δ.total qF
  obtain ⟨r, hr⟩ := δ.realized
  let d := pcn14Lam P (pcn14Empty P)
    (.app (.const t) (.app (.app (.const r)
      (.app (.app (.const r) (.var none)) (.const bT))) (.const bF)))
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    obtain ⟨r1, v1, h1, h2, hv1⟩ := hr Q.k qT (Q.kv qT) b bT
      (Q.kv_app qT) hb hbT
    obtain ⟨r2, v2, h3, h4, hv2⟩ := hr (Q.kv qT) qF qT v1 bF
      (Q.kv_app2 qT qF) hv1 hbF
    obtain ⟨out, ho, he⟩ := ht P.k v2 ⟨qT, hqT, hv2⟩
    subst out
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.app (.app (.const _) (.var none) h1) (.const _) h2) h3)
        (.const _) h4) ho)
  · intro b hb
    obtain ⟨r1, v1, h1, h2, hv1⟩ := hr Q.ffE qT Q.iE b bT
      (Q.kv_app2 _ _) hb hbT
    obtain ⟨r2, v2, h3, h4, hv2⟩ := hr Q.iE qF qF v1 bF
      (Q.iE_app qF) hv1 hbF
    obtain ⟨out, ho, he⟩ := ht P.ffE v2 ⟨qF, hqF, hv2⟩
    subst out
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.app (.app (.const _) (.var none) h1) (.const _) h2) h3)
        (.const _) h4) ho)

theorem pcn14Equiv_decidable {P Q : Pk1Pca}
    (γ : Pk1Mor P Q) (δ : Pk1Mor Q P)
    (hP : Pk1Le P (pk1Comp γ.rel δ.rel) (fun a a' => a = a'))
    (hQ : Pk1Le Q (pk1Comp δ.rel γ.rel) (fun a a' => a = a')) :
    pcn14Decidable γ ∧ pcn14Decidable δ :=
  ⟨pcn14Decidable_retraction δ γ hQ, pcn14Decidable_retraction γ δ hP⟩

end TreeCalculus
