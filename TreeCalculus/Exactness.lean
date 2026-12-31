/-
# Quotients, kernel pairs and covers: the exactness of the topos

That the realizability topos is the exact completion of its partitioned
assemblies follows, by the characterization of Carboni and Vitale, from three
facts: the topos is exact (regular, and every equivalence relation is the
kernel pair of its quotient), it has enough projectives, and its projectives
are closed under finite limits. The second fact is `covRel_cover` with
`partitioned_projective`. This module proves the concrete content of the first
and third in the core's own terms. In this presentation quotients are easy: the
quotient of `X` by a realized equivalence relation has the same points, with
the relation as its equality.

* `FRel.equiv_of_entails`            one realized entailment between two morphisms
                                     is already their equality
* `FRel.Injective`, `FRel.conv`, `FRel.conv_left`, `FRel.conv_right`
                                     **an injective cover is an isomorphism**: its
                                     converse is an inverse
* `ERel`, `ERel.quot`, `ERel.proj`, `ERel.proj_cover`
                                     realized equivalence relations, **the quotient**,
                                     and the projection onto it, a cover
* `ERel.pred`, `ERel.obj`, `ERel.proj_coeq`, `ERel.lands_of_proj`
                                     **the relation is the kernel pair of the projection**
* `ERel.Respects`, `ERel.respects_of_coeq`, `ERel.desc`, `ERel.desc_spec`
                                     **the projection is the coequalizer of the relation**
* `kerRel`, `kerTo`, `kerTo_proj`, `kerTo_injective`, `kerTo_cover`
                                     **every cover is, up to isomorphism, the quotient
                                     by its kernel**
* `ERel.composable`, `ERel.ofPair`, `ERel.ofPair_pred`
                                     a pair `S ⇉ X` whose reflexivity, symmetry and
                                     transitivity are witnessed by morphisms gives a
                                     realized equivalence relation, whose predicate is the
                                     image of the pairing
* `collapseNat`, `collapseNat_proj`  a projection that is a cover and not a monomorphism
* `toOne_asmOne_injective`, `prodCompare_injective`, `eqzCompare_injective`, and the
  matching `_cover` lemmas           **the terminal assembly, products and equalizers of
                                     assemblies are those of the topos**, so with
                                     `Asm.prod_partitioned` and `Asm.eqz_partitioned` the
                                     partitioned assemblies are closed under finite limits

Uniqueness in the universal properties (of the coequalizer, of the kernel pair)
is not proved here; the Mathlib bridge `TreeCalculusMathlib/Exactness.lean`
derives it from the fact that covers are epimorphisms, and there states
regularity, effectiveness of equivalence relations, and the characterization of
the projectives. Not proved anywhere in the development: the universal property
of the exact completion (for functors into arbitrary exact categories), and the
Carboni–Vitale theorem that turns the three facts into it; both are standard.
-/
import TreeCalculus.Machine

namespace TreeCalculus
namespace Tree
namespace RObj
open Expr

/-! ## Two general facts about functional relations -/

/-- **One entailment suffices.** Functional relations are single-valued and
total, so a realized entailment of one by another is already an equality of
morphisms. -/
theorem FRel.equiv_of_entails {X Y : RObj} {F G : FRel X Y}
    (h : ∃ e, ∀ x y a, F.F x y a → ∃ b, Eval e a b ∧ G.F x y b) : F.Equiv G := by
  refine ⟨h, ?_⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨vG, hvG⟩ := G.sv
  obtain ⟨tF, htF⟩ := F.tot
  obtain ⟨rF, hrF⟩ := F.rel
  refine ⟨compT rF (pairT (compT fstT eG)
    (pairT (compT vG (pairT (compT e (compT tF (compT fstT eG))) idT))
      (compT tF (compT fstT eG)))), ?_⟩
  intro x y a ha
  obtain ⟨p, q, hpq, hxx, _⟩ := hG x y a ha
  obtain ⟨c, y', hc, hFc⟩ := htF x p hxx
  obtain ⟨d, hd, hGd⟩ := he x y' c hFc
  obtain ⟨u, hu, hy'y⟩ := hvG x y' y d a hGd ha
  obtain ⟨out, hout, hF⟩ := hrF x x y' y p u c hxx hy'y hFc
  exact ⟨out, by ev', hF⟩

/-- A functional relation is injective when two points with a common image
are equal, with a realizer. -/
def FRel.Injective {X Y : RObj} (F : FRel X Y) : Prop :=
  ∃ e, ∀ x x' y a b, F.F x y a → F.F x' y b → ∃ c, Eval e (fork a b) c ∧ X.E x x' c

/-- The converse of an injective cover is a functional relation. -/
def FRel.conv {X Y : RObj} (F : FRel X Y) (hi : F.Injective) (hc : IsCoverR F) :
    FRel Y X where
  F y x a := F.F x y a
  strict := by
    obtain ⟨eF, hF⟩ := F.strict
    refine ⟨compT (pairT sndT fstT) eF, fun y x a ha => ?_⟩
    obtain ⟨p, q, hpq, hxx, hyy⟩ := hF x y a ha
    exact ⟨q, p, by ev', hyy, hxx⟩
  rel := by
    obtain ⟨rF, hrF⟩ := F.rel
    refine ⟨compT rF (pairT (compT fstT sndT) (pairT fstT (compT sndT sndT))), ?_⟩
    intro y y' x x' a b c ha hb hc
    obtain ⟨d, hd, hF⟩ := hrF x x' y y' b a c hb ha hc
    exact ⟨d, by ev', hF⟩
  sv := by
    obtain ⟨e, he⟩ := hi
    exact ⟨e, fun y x x' a b ha hb => he x x' y a b ha hb⟩
  tot := by
    obtain ⟨e, he⟩ := hc
    refine ⟨e, fun y a ha => ?_⟩
    obtain ⟨x, b, hb, hF⟩ := he y a ha
    exact ⟨b, x, hb, hF⟩

/-- **An injective cover is an isomorphism**, first half: the converse is a
left inverse. -/
theorem FRel.conv_left {X Y : RObj} (F : FRel X Y) (hi : F.Injective) (hc : IsCoverR F) :
    (comp (F.conv hi hc) F).Equiv (idRel X) := by
  apply FRel.equiv_of_entails
  obtain ⟨e, he⟩ := hi
  refine ⟨e, ?_⟩
  rintro x x' c ⟨y, a, b, rfl, ha, hb⟩
  exact he x x' y a b ha hb

/-- Second half: the converse is a right inverse. -/
theorem FRel.conv_right {X Y : RObj} (F : FRel X Y) (hi : F.Injective) (hc : IsCoverR F) :
    (comp F (F.conv hi hc)).Equiv (idRel Y) := by
  apply FRel.equiv_of_entails
  obtain ⟨vF, hvF⟩ := F.sv
  refine ⟨vF, ?_⟩
  rintro y y' c ⟨x, a, b, rfl, ha, hb⟩
  exact hvF x y y' a b ha hb

/-! ## Realized equivalence relations and their quotients -/

/-- A realized equivalence relation on an object: a relation on its points
that contains the equality of `X`, implies existence of both points, and is
symmetric and transitive, each uniformly in a tree. Containing `E` is the same
as being reflexive and compatible with `E`, given transitivity; so this is an
internal equivalence relation of the topos, presented by its predicate. -/
structure ERel (X : RObj) where
  R : X.carrier → X.carrier → Tree → Prop
  strict : ∃ e, ∀ x y a, R x y a → ∃ p q, Eval e a (fork p q) ∧ X.E x x p ∧ X.E y y q
  refl : ∃ e, ∀ x y a, X.E x y a → ∃ b, Eval e a b ∧ R x y b
  sym : ∃ e, ∀ x y a, R x y a → ∃ b, Eval e a b ∧ R y x b
  trans : ∃ e, ∀ x y z a b, R x y a → R y z b → ∃ c, Eval e (fork a b) c ∧ R x z c

namespace ERel

variable {X : RObj}

/-- **The quotient.** The same points, with the relation as the new equality. -/
def quot (R : ERel X) : RObj := ⟨X.carrier, R.R, R.sym, R.trans⟩

/-- The projection onto the quotient: a point goes to every point related to it. -/
def proj (R : ERel X) : FRel X R.quot where
  F := R.R
  strict := by
    obtain ⟨e, he⟩ := R.strict
    obtain ⟨r, hr⟩ := R.refl
    refine ⟨pairT (compT fstT e) (compT r (compT sndT e)), fun x y a h => ?_⟩
    obtain ⟨p, q, hpq, hx, hy⟩ := he x y a h
    obtain ⟨b, hb, hyy⟩ := hr y y q hy
    exact ⟨p, b, by ev', hx, hyy⟩
  rel := by
    obtain ⟨r, hr⟩ := R.refl
    obtain ⟨s, hs⟩ := R.sym
    obtain ⟨t, ht⟩ := R.trans
    refine ⟨compT t (pairT (compT t (pairT (compT s (compT r fstT)) (compT sndT sndT)))
      (compT fstT sndT)), ?_⟩
    intro x x' y y' a b c ha hb hc
    obtain ⟨a1, ha1, hxx'⟩ := hr x x' a ha
    obtain ⟨a2, ha2, hx'x⟩ := hs x x' a1 hxx'
    obtain ⟨a3, ha3, hx'y⟩ := ht x' x y a2 c hx'x hc
    obtain ⟨a4, ha4, hx'y'⟩ := ht x' y y' a3 b hx'y hb
    exact ⟨a4, by ev', hx'y'⟩
  sv := by
    obtain ⟨s, hs⟩ := R.sym
    obtain ⟨t, ht⟩ := R.trans
    refine ⟨compT t (pairT (compT s fstT) sndT), fun x y y' a b ha hb => ?_⟩
    obtain ⟨a1, ha1, hyx⟩ := hs x y a ha
    obtain ⟨c, hc, hyy'⟩ := ht y x y' a1 b hyx hb
    exact ⟨c, by ev', hyy'⟩
  tot := by
    obtain ⟨r, hr⟩ := R.refl
    refine ⟨r, fun x a ha => ?_⟩
    obtain ⟨b, hb, hxx⟩ := hr x x a ha
    exact ⟨b, x, hb, hxx⟩

/-- The projection is a cover. -/
theorem proj_cover (R : ERel X) : IsCoverR R.proj :=
  ⟨idT, fun x a ha => ⟨x, a, idT_eval a, ha⟩⟩

/-- The relation as a strict predicate on `X × X`. -/
def pred (R : ERel X) : SPred (prod X X) where
  P p c := R.R p.1 p.2 c
  strict := by
    obtain ⟨e, he⟩ := R.strict
    refine ⟨e, fun p c h => ?_⟩
    obtain ⟨u, v, huv, hu, hv⟩ := he p.1 p.2 c h
    exact ⟨fork u v, huv, u, v, rfl, hu, hv⟩
  rel := by
    obtain ⟨r, hr⟩ := R.refl
    obtain ⟨s, hs⟩ := R.sym
    obtain ⟨t, ht⟩ := R.trans
    refine ⟨compT t (pairT (compT t (pairT (compT s (compT r (compT fstT sndT))) fstT))
      (compT r (compT sndT sndT))), ?_⟩
    rintro p p' c b h ⟨b1, b2, rfl, hb1, hb2⟩
    obtain ⟨c1, hc1, h1⟩ := hr _ _ b1 hb1
    obtain ⟨c2, hc2, h2⟩ := hs _ _ c1 h1
    obtain ⟨c3, hc3, h3⟩ := ht _ _ _ c2 c h2 h
    obtain ⟨c4, hc4, h4⟩ := hr _ _ b2 hb2
    obtain ⟨c5, hc5, h5⟩ := ht _ _ _ c3 c4 h3 h4
    exact ⟨c5, by ev', h5⟩

/-- The object of related pairs. With the two projections to `X` it is the
relation as a subobject of `X × X`. -/
def obj (R : ERel X) : RObj := sub R.pred

/-- **The projection coequalizes the relation.** -/
theorem proj_coeq (R : ERel X) :
    (comp R.proj (comp (fstR X X) (incl R.pred))).Equiv
      (comp R.proj (comp (sndR X X) (incl R.pred))) := by
  apply FRel.equiv_of_entails
  obtain ⟨eS, heS⟩ := R.strict
  obtain ⟨r, hr⟩ := R.refl
  obtain ⟨s, hs⟩ := R.sym
  obtain ⟨t, ht⟩ := R.trans
  let getB := compT sndT (compT fstT fstT)
  let getA1 := compT fstT (compT fstT (compT fstT fstT))
  let getU := compT fstT (compT sndT fstT)
  let S := compT eS getB
  refine ⟨pairT (pairT (pairT S getB) S)
    (compT t (pairT (compT s getB)
      (compT t (pairT (compT t (pairT (compT r getA1) (compT r getU))) sndT)))), ?_⟩
  rintro p y c ⟨x, i, j, rfl, ⟨q, i1, i2, rfl, ⟨a, b, rfl, ⟨a1, a2, rfl, ha1, _⟩, hb⟩,
    ⟨u, v, rfl, hu, _⟩⟩, hj⟩
  obtain ⟨pp, qq, hS, hpp, hqq⟩ := heS _ _ b hb
  obtain ⟨r1, hr1, h1⟩ := hr _ _ a1 ha1
  obtain ⟨r2, hr2, h2⟩ := hr _ _ u hu
  obtain ⟨r3, hr3, h3⟩ := ht _ _ _ r1 r2 h1 h2
  obtain ⟨r4, hr4, h4⟩ := ht _ _ _ r3 j h3 hj
  obtain ⟨r5, hr5, h5⟩ := hs _ _ b hb
  obtain ⟨r6, hr6, h6⟩ := ht _ _ _ r5 r4 h5 h4
  refine ⟨fork (fork (fork (fork pp qq) b) (fork pp qq)) r6, by dsimp only [S, getB, getA1, getU]; ev',
    p.2, _, r6, rfl, ⟨p, _, fork pp qq, rfl, ⟨fork pp qq, b, rfl, ⟨pp, qq, rfl, hpp, hqq⟩, hb⟩,
      ⟨pp, qq, rfl, hpp, hqq⟩⟩, h6⟩

/-- **Kernel pair, existence half.** Two morphisms identified by the
projection land, jointly, in the relation. -/
theorem lands_of_proj (R : ERel X) {Z : RObj} (H1 H2 : FRel Z X)
    (h : (comp R.proj H1).Equiv (comp R.proj H2)) : Lands (pairR H1 H2) R.pred := by
  obtain ⟨⟨e1, he1⟩, _⟩ := h
  obtain ⟨eH1, hH1⟩ := H1.strict
  obtain ⟨vH2, hvH2⟩ := H2.sv
  obtain ⟨r, hr⟩ := R.refl
  obtain ⟨s, hs⟩ := R.sym
  obtain ⟨t, ht⟩ := R.trans
  let D := compT e1 (pairT fstT (compT r (compT sndT (compT eH1 fstT))))
  refine ⟨compT t (pairT (compT s (compT sndT D)) (compT r (compT vH2 (pairT (compT fstT D) sndT)))),
    ?_⟩
  rintro z p c ⟨a1, a2, rfl, h1, h2⟩
  obtain ⟨u, w, huw, _, hw⟩ := hH1 _ _ a1 h1
  obtain ⟨rw, hrw, hR⟩ := hr _ _ w hw
  obtain ⟨d, hd, x', i, j, rfl, hi, hj⟩ := he1 z p.1 (fork a1 rw) ⟨p.1, a1, rw, rfl, h1, hR⟩
  obtain ⟨k, hk, hx'⟩ := hvH2 _ _ _ i a2 hi h2
  obtain ⟨k1, hk1, h3⟩ := hr _ _ k hx'
  obtain ⟨k2, hk2, h4⟩ := hs _ _ j hj
  obtain ⟨k3, hk3, h5⟩ := ht _ _ _ k2 k1 h4 h3
  exact ⟨k3, by dsimp only [D]; ev', h5⟩

/-- A morphism out of `X` respects the relation: related points have the same
image, uniformly. -/
def Respects (R : ERel X) {Z : RObj} (G : FRel X Z) : Prop :=
  ∃ e, ∀ x x' z a b, R.R x x' a → G.F x z b → ∃ c, Eval e (fork a b) c ∧ G.F x' z c

/-- A morphism that coequalizes the two projections of the relation respects
it. -/
theorem respects_of_coeq (R : ERel X) {Z : RObj} (G : FRel X Z)
    (h : (comp G (comp (fstR X X) (incl R.pred))).Equiv
      (comp G (comp (sndR X X) (incl R.pred)))) : R.Respects G := by
  obtain ⟨⟨e1, he1⟩, _⟩ := h
  obtain ⟨eS, heS⟩ := R.strict
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨tX, htX⟩ := X.trans
  obtain ⟨eG, hG⟩ := G.strict
  obtain ⟨rG, hrG⟩ := G.rel
  let S := compT eS fstT
  let D := compT e1 (pairT (pairT (pairT S fstT) S) sndT)
  let getI := compT fstT D
  let getJ := compT sndT D
  let getA2 := compT sndT (compT fstT (compT fstT getI))
  let getV := compT sndT (compT sndT getI)
  refine ⟨compT rG (pairT (compT sX (compT tX (pairT getA2 getV)))
    (pairT (compT sndT (compT eG getJ)) getJ)), ?_⟩
  intro x x' z a b ha hb
  obtain ⟨pp, qq, hS, hpp, hqq⟩ := heS _ _ a ha
  obtain ⟨d, hd, y, i, j, rfl, ⟨q, i1, i2, rfl, ⟨a', b', rfl, ⟨a1', a2', rfl, _, ha2'⟩, _⟩,
    ⟨u, v, rfl, _, hv⟩⟩, hj⟩ :=
    he1 (x, x') z (fork (fork (fork (fork pp qq) a) (fork pp qq)) b)
      ⟨x, _, b, rfl, ⟨(x, x'), _, fork pp qq, rfl, ⟨fork pp qq, a, rfl, ⟨pp, qq, rfl, hpp, hqq⟩, ha⟩,
        ⟨pp, qq, rfl, hpp, hqq⟩⟩, hb⟩
  obtain ⟨k, hk, hx'y⟩ := htX _ _ _ a2' v ha2' hv
  obtain ⟨k', hk', hyx'⟩ := hsX _ _ k hx'y
  obtain ⟨g1, g2, hg, _, hzz⟩ := hG _ _ j hj
  obtain ⟨out, hout, hGx'⟩ := hrG _ _ _ _ k' g2 j hyx' hzz hj
  exact ⟨out, by dsimp only [D, S, getI, getJ, getA2, getV]; ev', hGx'⟩

/-- **The factorization through the quotient.** A morphism respecting the
relation is a morphism out of the quotient, given by the same relation. -/
def desc (R : ERel X) {Z : RObj} (G : FRel X Z) (h : R.Respects G) : FRel R.quot Z where
  F := G.F
  strict := by
    obtain ⟨eG, hG⟩ := G.strict
    obtain ⟨r, hr⟩ := R.refl
    refine ⟨pairT (compT r (compT fstT eG)) (compT sndT eG), fun x z c hc => ?_⟩
    obtain ⟨p, q, hpq, hxx, hzz⟩ := hG _ _ c hc
    obtain ⟨b, hb, hR⟩ := hr _ _ p hxx
    exact ⟨b, q, by ev', hR, hzz⟩
  rel := by
    obtain ⟨e, he⟩ := h
    obtain ⟨eS, heS⟩ := R.strict
    obtain ⟨rG, hrG⟩ := G.rel
    refine ⟨compT rG (pairT (compT sndT (compT eS fstT))
      (pairT (compT fstT sndT) (compT e (pairT fstT (compT sndT sndT))))), ?_⟩
    intro x x' z z' a b c ha hb hc
    obtain ⟨p, q, hpq, _, hx'⟩ := heS _ _ a ha
    obtain ⟨c1, hc1, hG1⟩ := he _ _ _ a c ha hc
    obtain ⟨d, hd, hG2⟩ := hrG _ _ _ _ q b c1 hx' hb hG1
    exact ⟨d, by ev', hG2⟩
  sv := G.sv
  tot := by
    obtain ⟨eS, heS⟩ := R.strict
    obtain ⟨tG, htG⟩ := G.tot
    refine ⟨compT tG (compT fstT eS), fun x a ha => ?_⟩
    obtain ⟨p, q, hpq, hxx, _⟩ := heS _ _ a ha
    obtain ⟨b, z, hb, hGb⟩ := htG x p hxx
    exact ⟨b, z, by ev', hGb⟩

/-- The factorization composed with the projection is the original morphism. -/
theorem desc_spec (R : ERel X) {Z : RObj} (G : FRel X Z) (h : R.Respects G) :
    (comp (R.desc G h) R.proj).Equiv G := by
  apply FRel.equiv_of_entails
  obtain ⟨e, he⟩ := h
  obtain ⟨s, hs⟩ := R.sym
  refine ⟨compT e (pairT (compT s fstT) sndT), ?_⟩
  rintro x z c ⟨y, i, j, rfl, hi, hj⟩
  obtain ⟨i', hi', hyx⟩ := hs _ _ i hi
  obtain ⟨d, hd, hG⟩ := he _ _ _ i' j hyx hj
  exact ⟨d, by ev', hG⟩

end ERel

/-! ## Every cover is the quotient by its kernel -/

/-- The kernel of a morphism: two points are related when they have a common
image. -/
def kerRel {Y X : RObj} (C : FRel Y X) : ERel Y where
  R y y' c := ∃ x a b, c = fork a b ∧ C.F y x a ∧ C.F y' x b
  strict := by
    obtain ⟨eC, hC⟩ := C.strict
    refine ⟨pairT (compT fstT (compT eC fstT)) (compT fstT (compT eC sndT)), ?_⟩
    rintro y y' c ⟨x, a, b, rfl, ha, hb⟩
    obtain ⟨p, q, hpq, hyy, _⟩ := hC _ _ a ha
    obtain ⟨p', q', hpq', hy'y', _⟩ := hC _ _ b hb
    exact ⟨p, p', by ev', hyy, hy'y'⟩
  refl := by
    obtain ⟨sY, hsY⟩ := Y.sym
    obtain ⟨tY, htY⟩ := Y.trans
    obtain ⟨tC, htC⟩ := C.tot
    obtain ⟨eC, hC⟩ := C.strict
    obtain ⟨rC, hrC⟩ := C.rel
    let T := compT tC (compT tY (pairT idT sY))
    refine ⟨pairT T (compT rC (pairT idT (pairT (compT sndT (compT eC T)) T))), ?_⟩
    intro y y' a ha
    obtain ⟨sa, hsa, hy'y⟩ := hsY _ _ a ha
    obtain ⟨k, hk, hyy⟩ := htY _ _ _ a sa ha hy'y
    obtain ⟨c, x, hc, hCc⟩ := htC y k hyy
    obtain ⟨p, q, hpq, _, hxx⟩ := hC _ _ c hCc
    obtain ⟨d, hd, hCd⟩ := hrC _ _ _ _ a q c ha hxx hCc
    exact ⟨fork c d, by dsimp only [T]; ev', x, c, d, rfl, hCc, hCd⟩
  sym := ⟨pairT sndT fstT, by
    rintro y y' c ⟨x, a, b, rfl, ha, hb⟩
    exact ⟨fork b a, by ev', x, b, a, rfl, hb, ha⟩⟩
  trans := by
    obtain ⟨eC, hC⟩ := C.strict
    obtain ⟨rC, hrC⟩ := C.rel
    obtain ⟨vC, hvC⟩ := C.sv
    refine ⟨pairT (compT rC (pairT (compT fstT (compT eC (compT fstT fstT)))
      (pairT (compT vC (pairT (compT sndT fstT) (compT fstT sndT))) (compT fstT fstT))))
      (compT sndT sndT), ?_⟩
    rintro y y' y'' c d ⟨x, a, b, rfl, ha, hb⟩ ⟨x', a', b', rfl, ha', hb'⟩
    obtain ⟨p, q, hpq, hyy, _⟩ := hC _ _ a ha
    obtain ⟨k, hk, hxx'⟩ := hvC _ _ _ b a' hb ha'
    obtain ⟨a'', ha'', hCa''⟩ := hrC _ _ _ _ p k a hyy hxx' ha
    exact ⟨fork a'' b', by ev', x', a'', b', rfl, hCa'', hb'⟩

/-- The morphism from the quotient by the kernel to the codomain: the same
relation. -/
def kerTo {Y X : RObj} (C : FRel Y X) : FRel (kerRel C).quot X where
  F := C.F
  strict := by
    obtain ⟨eC, hC⟩ := C.strict
    refine ⟨pairT (pairT idT idT) (compT sndT eC), fun y x a ha => ?_⟩
    obtain ⟨p, q, hpq, _, hxx⟩ := hC _ _ a ha
    exact ⟨fork a a, q, by ev', ⟨x, a, a, rfl, ha, ha⟩, hxx⟩
  rel := by
    obtain ⟨eC, hC⟩ := C.strict
    obtain ⟨rC, hrC⟩ := C.rel
    obtain ⟨vC, hvC⟩ := C.sv
    obtain ⟨tX, htX⟩ := X.trans
    let K := compT vC (pairT (compT fstT fstT) (compT sndT sndT))
    refine ⟨compT rC (pairT (compT fstT (compT eC (compT sndT fstT)))
      (pairT (compT tX (pairT K (compT fstT sndT))) (compT sndT fstT))), ?_⟩
    rintro y y' x x' c b d ⟨x0, a1, a2, rfl, h1, h2⟩ hb hd
    obtain ⟨p, q, hpq, hy'y', _⟩ := hC _ _ a2 h2
    obtain ⟨k, hk, hx0x⟩ := hvC _ _ _ a1 d h1 hd
    obtain ⟨k', hk', hx0x'⟩ := htX _ _ _ k b hx0x hb
    obtain ⟨out, hout, hC'⟩ := hrC _ _ _ _ p k' a2 hy'y' hx0x' h2
    exact ⟨out, by dsimp only [K]; ev', hC'⟩
  sv := C.sv
  tot := ⟨fstT, by
    rintro y c ⟨x, a, b, rfl, ha, _⟩
    exact ⟨a, x, by ev', ha⟩⟩

/-- A morphism factors as the projection onto the quotient by its kernel,
followed by `kerTo`. -/
theorem kerTo_proj {Y X : RObj} (C : FRel Y X) :
    (comp (kerTo C) (kerRel C).proj).Equiv C := by
  apply FRel.equiv_of_entails
  obtain ⟨eC, hC⟩ := C.strict
  obtain ⟨rC, hrC⟩ := C.rel
  obtain ⟨vC, hvC⟩ := C.sv
  refine ⟨compT rC (pairT (compT fstT (compT eC (compT fstT fstT)))
    (pairT (compT vC (pairT (compT sndT fstT) sndT)) (compT fstT fstT))), ?_⟩
  rintro y x c ⟨y', i, j, rfl, ⟨x0, i1, i2, rfl, h1, h2⟩, hj⟩
  obtain ⟨p, q, hpq, hyy, _⟩ := hC _ _ i1 h1
  obtain ⟨k, hk, hx0x⟩ := hvC _ _ _ i2 j h2 hj
  obtain ⟨out, hout, hC'⟩ := hrC _ _ _ _ p k i1 hyy hx0x h1
  exact ⟨out, by ev', hC'⟩

/-- `kerTo` is injective. -/
theorem kerTo_injective {Y X : RObj} (C : FRel Y X) : (kerTo C).Injective :=
  ⟨idT, fun _ _ x a b ha hb => ⟨fork a b, idT_eval _, x, a, b, rfl, ha, hb⟩⟩

/-- `kerTo` of a cover is a cover. -/
theorem kerTo_cover {Y X : RObj} (C : FRel Y X) (hC : IsCoverR C) : IsCoverR (kerTo C) := hC

namespace ERel
variable {X : RObj}

/-! ## Relations given by a pair of morphisms -/

/-- For a pair `P1, P2 : S → X`, the pairs `(s, s')` in `S × S` with
`P2 s = P1 s'`: the domain of the composite relation. -/
abbrev composable {S : RObj} (P1 P2 : FRel S X) : SPred (prod S S) :=
  eqPred (comp P2 (fstR S S)) (comp P1 (sndR S S))

/-- **The relation of a pair of morphisms.** If `P1, P2 : S → X` admit
morphisms witnessing reflexivity, symmetry and transitivity (in the
categorical form, as equations between composites), then `x ~ x'` when some
`s` has `P1 s = x` and `P2 s = x'` is a realized equivalence relation. -/
def ofPair {S : RObj} (P1 P2 : FRel S X)
    (hR : ∃ Rr : FRel X S, (comp P1 Rr).Equiv (idRel X) ∧ (comp P2 Rr).Equiv (idRel X))
    (hS : ∃ Sm : FRel S S, (comp P1 Sm).Equiv P2 ∧ (comp P2 Sm).Equiv P1)
    (hT : ∃ T : FRel (sub (composable P1 P2)) S,
      (comp P1 T).Equiv (comp P1 (comp (fstR S S) (incl (composable P1 P2))))
      ∧ (comp P2 T).Equiv (comp P2 (comp (sndR S S) (incl (composable P1 P2))))) :
    ERel X where
  R x x' c := ∃ s, (pairR P1 P2).F s (x, x') c
  strict := by
    obtain ⟨e1, he1⟩ := P1.strict
    obtain ⟨e2, he2⟩ := P2.strict
    refine ⟨pairT (compT sndT (compT e1 fstT)) (compT sndT (compT e2 sndT)), ?_⟩
    rintro x x' c ⟨s, a, b, rfl, ha, hb⟩
    obtain ⟨p, q, hpq, _, hxx⟩ := he1 _ _ a ha
    obtain ⟨p', q', hpq', _, hx'x'⟩ := he2 _ _ b hb
    exact ⟨q, q', by ev', hxx, hx'x'⟩
  refl := by
    obtain ⟨Rr, ⟨_, ⟨e1b, he1b⟩⟩, ⟨_, ⟨e2b, he2b⟩⟩⟩ := hR
    obtain ⟨sX, hsX⟩ := X.sym
    obtain ⟨tX, htX⟩ := X.trans
    obtain ⟨sS, hsS⟩ := S.sym
    obtain ⟨vR, hvR⟩ := Rr.sv
    obtain ⟨e2, he2⟩ := P2.strict
    obtain ⟨r2, hr2⟩ := P2.rel
    let D1 := compT e1b (compT tX (pairT idT sX))
    let D2 := e2b
    refine ⟨pairT (compT sndT D1) (compT r2 (pairT
      (compT sS (compT vR (pairT (compT fstT D1) (compT fstT D2))))
      (pairT (compT sndT (compT e2 (compT sndT D2))) (compT sndT D2)))), ?_⟩
    intro x y a ha
    obtain ⟨sa, hsa, hyx⟩ := hsX _ _ a ha
    obtain ⟨k, hk, hxx⟩ := htX _ _ _ a sa ha hyx
    obtain ⟨d1, hd1, s1, i, j, rfl, hi, hj⟩ := he1b x x k hxx
    obtain ⟨d2, hd2, s2, i', j', rfl, hi', hj'⟩ := he2b x y a ha
    obtain ⟨w, hw, hs1s2⟩ := hvR _ _ _ i i' hi hi'
    obtain ⟨w', hw', hs2s1⟩ := hsS _ _ w hs1s2
    obtain ⟨u, v, huv, _, hyy⟩ := he2 _ _ j' hj'
    obtain ⟨out, hout, hP⟩ := hr2 _ _ _ _ w' v j' hs2s1 hyy hj'
    exact ⟨fork j out, by dsimp only [D1, D2]; ev', s1, j, out, rfl, hj, hP⟩
  sym := by
    obtain ⟨Sm, ⟨_, ⟨f1b, hf1b⟩⟩, ⟨_, ⟨f2b, hf2b⟩⟩⟩ := hS
    obtain ⟨vS, hvS⟩ := Sm.sv
    obtain ⟨e2, he2⟩ := P2.strict
    obtain ⟨r2, hr2⟩ := P2.rel
    let D1 := compT f1b sndT
    let D2 := compT f2b fstT
    refine ⟨pairT (compT sndT D1) (compT r2 (pairT
      (compT vS (pairT (compT fstT D2) (compT fstT D1)))
      (pairT (compT sndT (compT e2 (compT sndT D2))) (compT sndT D2)))), ?_⟩
    rintro x x' c ⟨s, a, b, rfl, ha, hb⟩
    obtain ⟨d1, hd1, s1, i, j, rfl, hi, hj⟩ := hf1b s x' b hb
    obtain ⟨d2, hd2, s2, i', j', rfl, hi', hj'⟩ := hf2b s x a ha
    obtain ⟨w, hw, hs2s1⟩ := hvS _ _ _ i' i hi' hi
    obtain ⟨u, v, huv, _, hxx⟩ := he2 _ _ j' hj'
    obtain ⟨out, hout, hP⟩ := hr2 _ _ _ _ w v j' hs2s1 hxx hj'
    exact ⟨fork j out, by dsimp only [D1, D2]; ev', s1, j, out, rfl, hj, hP⟩
  trans := by
    obtain ⟨T, ⟨_, ⟨g1b, hg1b⟩⟩, ⟨_, ⟨g2b, hg2b⟩⟩⟩ := hT
    obtain ⟨sS, hsS⟩ := S.sym
    obtain ⟨vT, hvT⟩ := T.sv
    obtain ⟨e1, he1⟩ := P1.strict
    obtain ⟨e2, he2⟩ := P2.strict
    obtain ⟨r2, hr2⟩ := P2.rel
    let A1 := compT fstT fstT
    let A2 := compT sndT fstT
    let B1 := compT fstT sndT
    let B2 := compT sndT sndT
    let U := pairT (compT fstT (compT e1 A1)) (compT fstT (compT e1 B1))
    let V := pairT (pairT U A2) (pairT U B1)
    let D0 := compT g1b (pairT (pairT (pairT U V) U) A1)
    let D1 := compT g2b (pairT (pairT (pairT U V) U) B2)
    refine ⟨pairT (compT sndT D0) (compT r2 (pairT
      (compT sS (compT vT (pairT (compT fstT D0) (compT fstT D1))))
      (pairT (compT sndT (compT e2 (compT sndT D1))) (compT sndT D1)))), ?_⟩
    rintro x y z c d ⟨r, a1, a2, rfl, h1, h2⟩ ⟨r', b1, b2, rfl, h1', h2'⟩
    obtain ⟨err, ex, herr, hrr, _⟩ := he1 _ _ a1 h1
    obtain ⟨er'r', ey, her'r', hr'r', _⟩ := he1 _ _ b1 h1'
    have hU : (prod S S).E (r, r') (r, r') (fork err er'r') := ⟨err, er'r', rfl, hrr, hr'r'⟩
    have hQ : (composable P1 P2).P (r, r') (fork (fork (fork err er'r') a2) (fork (fork err er'r') b1)) :=
      ⟨y, _, _, rfl, ⟨r, _, a2, rfl, ⟨err, er'r', rfl, hrr, hr'r'⟩, h2⟩,
        ⟨r', _, b1, rfl, ⟨err, er'r', rfl, hrr, hr'r'⟩, h1'⟩⟩
    obtain ⟨d0, hd0, t1, i, j, rfl, hi, hj⟩ := hg1b (r, r') x _
      ⟨r, _, a1, rfl, ⟨(r, r'), _, _, rfl, ⟨_, _, rfl, hU, hQ⟩, ⟨err, er'r', rfl, hrr, hr'r'⟩⟩, h1⟩
    obtain ⟨d1, hd1, t2, i', j', rfl, hi', hj'⟩ := hg2b (r, r') z _
      ⟨r', _, b2, rfl, ⟨(r, r'), _, _, rfl, ⟨_, _, rfl, hU, hQ⟩, ⟨err, er'r', rfl, hrr, hr'r'⟩⟩, h2'⟩
    obtain ⟨w, hw, ht1t2⟩ := hvT _ _ _ i i' hi hi'
    obtain ⟨w', hw', ht2t1⟩ := hsS _ _ w ht1t2
    obtain ⟨u, v, huv, _, hzz⟩ := he2 _ _ j' hj'
    obtain ⟨out, hout, hP⟩ := hr2 _ _ _ _ w' v j' ht2t1 hzz hj'
    exact ⟨fork j out, by dsimp only [D0, D1, U, V, A1, A2, B1, B2]; ev', t1, j, out, rfl, hj, hP⟩

/-- The predicate of the relation of a pair is the image of the pairing. -/
theorem ofPair_pred {S : RObj} (P1 P2 : FRel S X) (hR hS hT) :
    (ofPair P1 P2 hR hS hT).pred = imPred (pairR P1 P2) := rfl

end ERel

/-! ## A quotient that identifies points

The projection onto a quotient is always a cover; it is a monomorphism only
when the relation is the equality. Collapsing the natural numbers to a point
gives a projection that is a cover and not a monomorphism. -/

/-- The relation on the natural numbers that relates every two numbers: the
kernel of the morphism to the terminal object. -/
def collapseNat : ERel (ofAsm Asm.nno) := kerRel (toOne (ofAsm Asm.nno))

/-- **A genuine quotient.** The projection that collapses the natural numbers
is a cover and is not a monomorphism. -/
theorem collapseNat_proj : IsCoverR collapseNat.proj ∧ ¬ IsMono collapseNat.proj := by
  refine ⟨collapseNat.proj_cover, fun hM => ?_⟩
  obtain ⟨e, he⟩ := mono_injective _ hM
  have h00 : collapseNat.proj.F (0 : Nat) (0 : Nat) (fork (num 0) (num 0)) :=
    ⟨(), num 0, num 0, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have h10 : collapseNat.proj.F (1 : Nat) (0 : Nat) (fork (num 1) (num 0)) :=
    ⟨(), num 1, num 0, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  obtain ⟨c, _, h01, _⟩ := he _ _ _ _ _ h00 h10
  exact Nat.zero_ne_one h01

/-! ## Partitioned assemblies are closed under finite limits in the topos

The inclusion of assemblies sends the terminal assembly, binary products and
equalizers to objects isomorphic to the terminal object, the products and the
equalizers of the topos. In each case the comparison morphism is an injective
cover, hence an isomorphism (`FRel.conv_left`, `FRel.conv_right`). With
`Asm.prod_partitioned` and `Asm.eqz_partitioned` this says that the partitioned
assemblies are closed under finite limits in the topos. -/

/-- The terminal assembly is terminal in the topos: the morphism to `one` is an
injective cover. -/
theorem toOne_asmOne_injective : (toOne (ofAsm Asm.one)).Injective :=
  ⟨fstT, fun x x' _ a _ ha _ => ⟨a, fstT_eval _ _, Subsingleton.elim (α := Unit) x x', ha.2⟩⟩

theorem toOne_asmOne_cover : IsCoverR (toOne (ofAsm Asm.one)) :=
  ⟨fork leaf leaf, fun _ _ _ => ⟨(), leaf, Eval.k _ _, rfl, rfl⟩⟩

/-- The comparison from the product assembly to the product in the topos. -/
def prodCompare (X Y : Asm) : FRel (ofAsm (Asm.prod X Y)) (prod (ofAsm X) (ofAsm Y)) :=
  pairR (graph (Asm.fst X Y)) (graph (Asm.snd X Y))

theorem prodCompare_injective (X Y : Asm) : (prodCompare X Y).Injective := by
  refine ⟨compT fstT fstT, ?_⟩
  rintro p p' q c d ⟨a, b, rfl, ⟨h1, ha⟩, ⟨h2, _⟩⟩ ⟨a', b', rfl, ⟨h1', _⟩, ⟨h2', _⟩⟩
  refine ⟨a, by ev', ?_, ha⟩
  exact Prod.ext (h1.symm.trans h1') (h2.symm.trans h2')

theorem prodCompare_cover (X Y : Asm) : IsCoverR (prodCompare X Y) := by
  refine ⟨pairT idT idT, ?_⟩
  rintro q c ⟨a, b, rfl, ⟨_, ha⟩, ⟨_, hb⟩⟩
  exact ⟨q, _, by ev', _, _, rfl, ⟨rfl, a, b, rfl, ha, hb⟩, ⟨rfl, a, b, rfl, ha, hb⟩⟩

/-- The equalizer assembly lands in the equalizing predicate. -/
theorem eqzMap_lands {X Y : Asm} (f g : Asm.Hom X Y) :
    Lands (graph (Asm.eqzMap f g)) (eqPred (graph f) (graph g)) := by
  refine ⟨pairT idT idT, ?_⟩
  rintro z x a ⟨rfl, ha⟩
  exact ⟨fork a a, by ev', f.fn z.1, a, a, rfl, ⟨rfl, ha⟩, ⟨z.2, ha⟩⟩

/-- The comparison from the equalizer assembly to the equalizer in the topos. -/
def eqzCompare {X Y : Asm} (f g : Asm.Hom X Y) :
    FRel (ofAsm (Asm.eqz f g)) (sub (eqPred (graph f) (graph g))) :=
  factor _ _ (eqzMap_lands f g)

theorem eqzCompare_injective {X Y : Asm} (f g : Asm.Hom X Y) : (eqzCompare f g).Injective := by
  refine ⟨compT fstT fstT, ?_⟩
  rintro z z' x c d ⟨a, b, rfl, ⟨h1, ha⟩, _⟩ ⟨a', b', rfl, ⟨h1', _⟩, _⟩
  exact ⟨a, by ev', Subtype.ext (h1.symm.trans h1'), ha⟩

theorem eqzCompare_cover {X Y : Asm} (f g : Asm.Hom X Y) : IsCoverR (eqzCompare f g) := by
  refine ⟨idT, ?_⟩
  rintro x c ⟨a, b, rfl, ⟨_, ha⟩, hb⟩
  obtain ⟨y, a1, b1, rfl, ⟨hf, _⟩, ⟨hg, _⟩⟩ := hb
  exact ⟨⟨x, hf.symm.trans hg⟩, _, idT_eval _, a, _, rfl, ⟨rfl, ha⟩, y, a1, b1, rfl,
    ⟨hf, by assumption⟩, ⟨hg, by assumption⟩⟩

end RObj
end Tree
end TreeCalculus
