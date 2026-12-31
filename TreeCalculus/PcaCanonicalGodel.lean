/-
# Canonical-numeral Gödel packages and the K1 criterion

**pcn14GodelNu_decidable** decodes every Boolean representative of an
existing Gödel package's numeral morphism. **pcn14Godel_canonical**
transports quote and unquote through the two uniform comparison realizers.
**pcn14_equiv_iff** restates the existing criterion with the explicitly
constructed singleton Curry numeral system, via **pcn14CanonicalGodel**.

Prior work. This canonical criterion is presented as a corollary of
Longley's applicative-morphism theory, using his initiality and equivalence
results (thesis, Proposition 2.4.18 and Theorem 2.5.3). The retained round-12
literature survey, section P, did not locate this exact criterion as a stated
theorem and did not read the body of Longley--Normann. No stronger attribution
or novelty claim is intended.

Not proved here. Nontriviality remains necessary for the sufficiency
direction. Oracle-relative application and separation are independent
components, and no oracle result is asserted in this module.
-/
import TreeCalculus.PcaCanonicalNuDec
import TreeCalculus.PcaCanonicalEquiv
import TreeCalculus.PcaK1Crit

namespace TreeCalculus

theorem pcn14GodelNu_decidable {P : Pk1Pca} (G : Pk1Godel P) :
    pcn14Decidable G.nu := by
  let W := PRec.c3 PRec.ifzP pcn14TrueDistP
    (Tree.constP (G.code P.k)) (Tree.constP (G.code P.ffE))
  have hW : ∀ n : Nat, W.Ev [n]
      (if (n - pcn14K1True) + (pcn14K1True - n) = 0 then G.code P.k else G.code P.ffE) :=
    fun n => PRec.c3_ev (pcn14TrueDistP_spec n)
      (Tree.constP_ev _ _) (Tree.constP_ev _ _) (PRec.ifzP_ev _ _ _)
  obtain ⟨w, hw⟩ := Tree.knat_universal W
  have hwT : Tree.KNat w pcn14K1True (G.code P.k) :=
    hw _ _ (by simpa using hW pcn14K1True)
  have hwF : Tree.KNat w pcn14K1False (G.code P.ffE) := by
    have hv : (pcn14K1False - pcn14K1True) + (pcn14K1True - pcn14K1False) ≠ 0 := by
      have hne : pcn14K1True ≠ pcn14K1False := pcn14K1_bool_ne
      omega
    exact hw _ _ (by simpa only [ite_eq_right hv] using hW pcn14K1False)
  obtain ⟨wΓ, hwΓ⟩ := G.nu.total w
  obtain ⟨r, hr⟩ := G.nu.realized
  refine ⟨pcn14Lam P (pcn14Empty P)
    (.app (.const G.unquote) (.app (.app (.const r) (.const wΓ)) (.var none))), ?_, ?_⟩
  · intro b hb
    obtain ⟨rw, out, h1, h2, ho⟩ := hr w pk1K1.k (G.code P.k) wΓ b hwT hwΓ hb
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (G.unquote_spec P.k out ho))
  · intro b hb
    obtain ⟨rw, out, h1, h2, ho⟩ := hr w pk1K1.ffE (G.code P.ffE) wΓ b hwF hwΓ hb
    exact pcn14Lam_spec P (.app (.const _)
      (.app (.app (.const _) (.const _) h1) (.var none) h2) (G.unquote_spec P.ffE out ho))

structure pcn14CanonicalGodel (P : Pk1Pca) where
  code : P.A → Nat
  appP : PRec
  appP_spec : ∀ a a' b, P.app a a' b → appP.Ev [code a, code a'] (code b)
  quote : P.A
  quote_spec : ∀ a, P.app quote a (pcn14Num P (code a))
  unquote : P.A
  unquote_spec : ∀ a, P.app unquote (pcn14Num P (code a)) a

noncomputable def pcn14CanonicalGodel.toGodel {P : Pk1Pca}
    (G : pcn14CanonicalGodel P) : Pk1Godel P where
  nu := pcn14Nu P
  code := G.code
  appP := G.appP
  appP_spec := G.appP_spec
  quote := G.quote
  quote_spec := fun a => ⟨_, G.quote_spec a, rfl⟩
  unquote := G.unquote
  unquote_spec := by
    intro a x hx
    change x = pcn14Num P (G.code a) at hx
    subst x
    exact G.unquote_spec a

theorem pcn14Godel_canonical {P : Pk1Pca} (G : Pk1Godel P) :
    Nonempty (pcn14CanonicalGodel P) := by
  obtain ⟨t, ht⟩ := pcn14Forward P G.nu
  obtain ⟨u, hu⟩ := pcn14Reverse P G.nu (pcn14GodelNu_decidable G)
  obtain ⟨q, hq⟩ := pk2ComposeRealizers P u G.quote
  obtain ⟨v, hv⟩ := pk2ComposeRealizers P G.unquote t
  refine ⟨{
    code := G.code
    appP := G.appP
    appP_spec := G.appP_spec
    quote := q
    quote_spec := ?_
    unquote := v
    unquote_spec := ?_ }⟩
  · intro a
    obtain ⟨x, hx, hν⟩ := G.quote_spec a
    exact hq a x _ hx (hu (G.code a) x hν)
  · intro a
    obtain ⟨x, hx, hν⟩ := ht (G.code a)
    exact hv _ x a hx (G.unquote_spec a x hν)

theorem pcn14_equiv_iff (P : Pk1Pca) (hnt : ∃ a b : P.A, a ≠ b) :
    Pk1Equiv P pk1K1 ↔ Nonempty (pcn14CanonicalGodel P) := by
  constructor
  · intro h
    obtain ⟨G⟩ := pk1_godel_of_equiv h
    exact pcn14Godel_canonical G
  · rintro ⟨G⟩
    exact pk1_equiv_of_godel G.toGodel hnt

end TreeCalculus
