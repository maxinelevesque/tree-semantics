/-
# Extracting applicative morphisms and reconstructing their assembly functors

**`extractMorOfApplications`** reads the image of the self-realizing generic assembly
as a total relation, and transports application through a product and
the restricted domain where application is defined. Its realizer is
constructed by bracket abstraction. **`reconstructionOut`** and
**`reconstructionIn`** give identity-function maps between the original
functor and the functor induced by that relation on every assembly.
**`reconstructionNatIso`** includes their naturality and inverse equations.

Prior work. This is the assembly-level regular-functor comparison of
Longley, Realizability Toposes and Language Semantics (1995), chapter 2;
see Faber--van Oosten (2014), Theorem 1.6. The canonical presentation used
here has points `(x,a)` with `a` realizing `x`, realized by a pair with
second component `a`. It is a cover of the original assembly.

Not proved here. Product preservation alone is not used as a substitute
for transporting the domain of partial application. The reconstruction
also needs the explicit codiscrete and cover preservation recorded in
`PreservesPresentations`. Johnstone's geometric-morphism theorem (2013)
and full realizability toposes remain outside this assembly proof.
-/
import TreeCalculus.PcaGoiFunctor

namespace TreeCalculus.Goi

noncomputable section

/-- Curry a tracker acting on pairs into an applicative-morphism tracker. -/
def morOfPairedTracker {P Q : Pk1Pca} (R : P.A → Q.A → Prop)
    (htot : ∀ a, ∃ b, R a b)
    (hpair : ∃ t, ∀ a a' c b b', P.app a a' c → R a b → R a' b' →
      ∃ out, Q.app t (pcn14Pair Q b b') out ∧ R c out) : Pk1Mor P Q where
  rel := R
  total := htot
  realized := by
    obtain ⟨t, ht⟩ := hpair
    let body : Pk1Tm Q.A (Option (Option Empty)) :=
      .app (.const t) (pcn14PairTm Q (.var (some none)) (.var none))
    refine ⟨pcn14Lam Q (pcn14Empty Q) (pk1Lam Q.k Q.s body), ?_⟩
    intro a a' c b b' hac hb hb'
    obtain ⟨out, hout, hr⟩ := ht a a' c b b' hac hb hb'
    exact ⟨pcn14Lam Q (pk1Ext (pcn14Empty Q) b) body, out,
      pcn14Lam_spec Q (pcn14Lam_ev Q _ _),
      pcn14Lam_spec Q (.app (.const _) (pcn14PairTm_ev Q
        (.var (some none)) (.var none)) hout), hr⟩

/-- The subset of pairs of PCA elements on which application has a value. -/
def appDomain (P : Pk1Pca) : AsmGen.Asm P :=
  restrict (asmProd (generic P) (generic P)) (fun xy => ∃ c, P.app xy.1 xy.2 c)

/-- The unique result on a point of the application domain. -/
def appResult (P : Pk1Pca) (x : (appDomain P).carrier) : P.A :=
  Classical.choose x.property

/-- The result chosen for the domain satisfies the application relation. -/
theorem appResult_spec (P : Pk1Pca) (x : (appDomain P).carrier) :
    P.app x.val.1 x.val.2 (appResult P x) := Classical.choose_spec x.property

/-- Partial application becomes an assembly map on its restricted domain. -/
def appMap (P : Pk1Pca) : AsmGen.Hom (appDomain P) (generic P) :=
  ⟨appResult P, by
    refine ⟨pcn14Lam P (pcn14Empty P)
      (.app (.app (.const (pcn14Fst P)) (.var none))
        (.app (.const (pcn14Snd P)) (.var none))), ?_⟩
    rintro x p ⟨a, b, ha, hb, rfl⟩
    have happ : P.app a b (appResult P x) := by
      rw [← ha, ← hb]
      exact appResult_spec P x
    exact ⟨appResult P x, pcn14Lam_spec P (.app
      (.app (.const _) (.var none) (pcn14Fst_spec P a b))
      (.app (.const _) (.var none) (pcn14Snd_spec P a b)) happ), rfl⟩⟩

/-- Extract a morphism using only the generic product and the domain of
application. No cover or codiscrete preservation is required for this step. -/
def extractMorOfApplications {P Q : Pk1Pca} (F : SetFunctor P Q)
    (product : ∃ p, AsmGen.Tracks (asmProd (F.obj (generic P)) (F.obj (generic P)))
      (F.obj (asmProd (generic P) (generic P))) p (fun x => x))
    (domain : ∃ r, AsmGen.Tracks
      (restrict (F.obj (asmProd (generic P) (generic P)))
        (fun xy => ∃ c, P.app xy.1 xy.2 c)) (F.obj (appDomain P)) r (fun x => x)) :
    Pk1Mor P Q :=
  morOfPairedTracker (F.real (generic P)) (F.inhab (generic P)) (by
    obtain ⟨p, hp⟩ := product
    obtain ⟨r, hr⟩ := domain
    obtain ⟨v, hv⟩ := (F.map (appMap P)).tracked
    refine ⟨pcn14Lam Q (pcn14Empty Q)
      (.app (.const v) (.app (.const r) (.app (.const p) (.var none)))), ?_⟩
    intro a a' c b b' hac hb hb'
    obtain ⟨d, hpd, hd⟩ := hp (a, a') (pcn14Pair Q b b')
      ⟨b, b', hb, hb', rfl⟩
    let x : (appDomain P).carrier := ⟨(a, a'), c, hac⟩
    obtain ⟨e, hre, he⟩ := hr x d hd
    obtain ⟨out, hvo, ho⟩ := hv x e he
    have eq : appResult P x = c := P.det (appResult_spec P x) hac
    change F.real (generic P) (appResult P x) out at ho
    rw [eq] at ho
    exact ⟨out, pcn14Lam_spec Q (.app (.const _)
      (.app (.const _) (.app (.const _) (.var none) hpd) hre) hvo), ho⟩)

/-- The presentation-preserving case supplies both application comparisons. -/
def extractMor {P Q : Pk1Pca} (F : SetFunctor P Q) (h : PreservesPresentations F) :
    Pk1Mor P Q :=
  extractMorOfApplications F (h.products (generic P) (generic P))
    (h.restrictions (asmProd (generic P) (generic P)) (fun xy => ∃ c, P.app xy.1 xy.2 c))

/-- The relation of the extracted morphism is exactly the image generic's realizer relation. -/
theorem extractMor_rel {P Q : Pk1Pca} (F : SetFunctor P Q) (h : PreservesPresentations F)
    (a : P.A) (b : Q.A) : (extractMor F h).rel a b ↔ F.real (generic P) a b := Iff.rfl

/-- Points and their realizers, as a restricted codiscrete/generic product. -/
def realizationDomain {P : Pk1Pca} (X : AsmGen.Asm P) : AsmGen.Asm P :=
  restrict (asmProd (codiscrete P X.carrier) (generic P)) (fun xa => X.real xa.1 xa.2)

/-- The presentation forgets the named realizer, computing it from the second projection. -/
def presentationMap {P : Pk1Pca} (X : AsmGen.Asm P) :
    AsmGen.Hom (realizationDomain X) X :=
  ⟨fun x => x.val.1, pcn14Snd P, by
    rintro x p ⟨a, b, _, hb, rfl⟩
    refine ⟨b, pcn14Snd_spec P a b, ?_⟩
    change x.val.2 = b at hb
    exact hb ▸ x.property⟩

/-- The realizer projection is itself a tracked map to the generic assembly. -/
def presentationCode {P : Pk1Pca} (X : AsmGen.Asm P) :
    AsmGen.Hom (realizationDomain X) (generic P) :=
  ⟨fun x => x.val.2, pcn14Snd P, by
    rintro _ p ⟨a, b, _, hb, rfl⟩
    exact ⟨b, pcn14Snd_spec P a b, hb⟩⟩

/-- The canonical presentation is a cover, using its input realizer as its code. -/
theorem presentation_cover {P : Pk1Pca} (X : AsmGen.Asm P) : Cover (presentationMap X) := by
  refine ⟨pcn14Pair1 P P.k, fun x a ha => ?_⟩
  exact ⟨⟨(x, a), ha⟩, pcn14Pair P P.k a, rfl,
    pcn14Pair_app P P.k a, P.k, a, trivial, rfl, rfl⟩

/-- The usual induced functor in the strict carrier-preserving interface. -/
def inducedSet {P Q : Pk1Pca} (γ : Pk1Mor P Q) : SetFunctor P Q where
  real X := (AsmGen.along γ X).real
  inhab X := (AsmGen.along γ X).inhab
  mapTracked f := (AsmGen.mapAlong γ f).tracked

/-- Realizers transported by the extracted relation realize the original functor image. -/
def reconstructionOut {P Q : Pk1Pca} (F : SetFunctor P Q) (h : PreservesPresentations F)
    (X : AsmGen.Asm P) : AsmGen.Hom (AsmGen.along (extractMor F h) X) (F.obj X) :=
  ⟨fun x => x, by
    obtain ⟨s, hs⟩ := h.codiscretes X.carrier
    obtain ⟨p, hp⟩ := h.products (codiscrete P X.carrier) (generic P)
    obtain ⟨r, hr⟩ := h.restrictions (asmProd (codiscrete P X.carrier) (generic P))
      (fun xa => X.real xa.1 xa.2)
    obtain ⟨v, hv⟩ := (F.map (presentationMap X)).tracked
    refine ⟨pcn14Lam Q (pcn14Empty Q)
      (.app (.const v) (.app (.const r) (.app (.const p)
        (pcn14PairTm Q (.app (.const s) (.const Q.k)) (.var none))))), ?_⟩
    rintro x b ⟨a, ha, hb⟩
    obtain ⟨u, hsu, hu⟩ := hs x Q.k trivial
    obtain ⟨d, hpd, hd⟩ := hp (x, a) (pcn14Pair Q u b) ⟨u, b, hu, hb, rfl⟩
    let z : (realizationDomain X).carrier := ⟨(x, a), ha⟩
    obtain ⟨e, hre, he⟩ := hr z d hd
    obtain ⟨out, hvo, ho⟩ := hv z e he
    exact ⟨out, pcn14Lam_spec Q (.app (.const _) (.app (.const _)
      (.app (.const _) (pcn14PairTm_ev Q
        (.app (.const _) (.const _) hsu) (.var none)) hpd) hre) hvo), ho⟩⟩

/-- Conversely, a preserved cover exposes a realizer in the extracted relation. -/
def reconstructionIn {P Q : Pk1Pca} (F : SetFunctor P Q) (h : PreservesPresentations F)
    (X : AsmGen.Asm P) : AsmGen.Hom (F.obj X) (AsmGen.along (extractMor F h) X) :=
  ⟨fun x => x, by
    obtain ⟨t, ht⟩ := h.covers (presentationMap X) (presentation_cover X)
    obtain ⟨s, hs⟩ := (F.map (presentationCode X)).tracked
    obtain ⟨w, hw⟩ := pk2ComposeRealizers Q s t
    refine ⟨w, fun x a ha => ?_⟩
    obtain ⟨z, b, hz, hab, hb⟩ := ht x a ha
    obtain ⟨c, hbc, hc⟩ := hs z b hb
    change z.val.1 = x at hz
    exact ⟨c, hw a b c hab hbc, z.val.2, hz ▸ z.property, hc⟩⟩

/-- The reconstruction comparison is natural and invertible over sets. -/
theorem reconstructionIso {P Q : Pk1Pca} (F : SetFunctor P Q)
    (h : PreservesPresentations F) : SetIso (inducedSet (extractMor F h)) F :=
  ⟨fun X => (reconstructionOut F h X).tracked,
    fun X => (reconstructionIn F h X).tracked⟩

/-- The reconstructed induced functor is naturally isomorphic to the
original functor, with explicit naturality and inverse component equations. -/
def reconstructionNatIso {P Q : Pk1Pca} (F : SetFunctor P Q)
    (h : PreservesPresentations F) :
    AsmGen.NatIso (AsmGen.induced (extractMor F h)) F.toFunctor :=
  (reconstructionIso F h).toNatIso

end

end TreeCalculus.Goi
