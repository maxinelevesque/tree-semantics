import TreeCalculusMathlib.Classifier

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace TreeCalculus.Tree.RObj
open Expr

/-- Representation of a predicate is independent of the relation representative. -/
theorem represents_congr {X Y : RObj} {T T' : FRel Y (power X)}
    (h : T.Equiv T') (Q : SPred (prod X Y)) : Represents T Q ↔ Represents T' Q := by
  suffices half : ∀ {T T' : FRel Y (power X)}, T.Equiv T' → Represents T Q → Represents T' Q from
    ⟨half h, half h.symm⟩
  intro T T' h hT
  obtain ⟨⟨e, he⟩, ⟨e', he'⟩⟩ := h
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hT
  constructor
  · refine ⟨pairT (compT e (compT fstT f)) (compT sndT f), ?_⟩
    intro x y a ha
    obtain ⟨b, hb, R, c, m, rfl, hc, hm⟩ := hf x y a ha
    obtain ⟨c', hc', hTc'⟩ := he y R c hc
    exact ⟨fork c' m, by ev', R, c', m, rfl, hTc', hm⟩
  · refine ⟨compT g (pairT (compT e' fstT) sndT), ?_⟩
    intro x y R c m hc hm
    obtain ⟨c', hc', hTc'⟩ := he' y R c hc
    obtain ⟨b, hb, hQb⟩ := hg x y R c' m hTc' hm
    exact ⟨b, by ev', hQb⟩

/-- The core representation relation, now on categorical morphisms. -/
noncomputable def RepresentsMor {X Y : RObj} (t : Y ⟶ power X)
    (Q : SPred (prod X Y)) : Prop := Represents (Mor.rep t) Q

/-- Every strict predicate has a unique categorical classifying arrow. -/
theorem power_family_unique {X Y : RObj} (Q : SPred (prod X Y)) :
    ∃! t : Y ⟶ power X, RepresentsMor t Q := by
  obtain ⟨T, hT, huniq⟩ := power_object Q
  refine ⟨Mor.of T, ?_, fun t ht => ?_⟩
  · exact (represents_congr (Mor.exact (Mor.of_rep (Mor.of T))).symm Q).mp hT
  · exact (Mor.of_rep t).symm.trans (Mor.sound (huniq (Mor.rep t) ht))

/-- Pull a strict predicate back along a functional relation. -/
def inverseImage {X Y : RObj} (F : FRel X Y) (P : SPred Y) : SPred X where
  P x c := ∃ y a b, c = fork a b ∧ F.F x y a ∧ P.P y b
  strict := by
    obtain ⟨eF, heF⟩ := F.strict
    refine ⟨compT fstT (compT eF fstT), ?_⟩
    rintro x c ⟨y, a, b, rfl, ha, _⟩
    obtain ⟨u, v, huv, hxx, _⟩ := heF x y a ha
    exact ⟨u, by ev', hxx⟩
  rel := by
    obtain ⟨eF, heF⟩ := F.strict
    obtain ⟨rF, hrF⟩ := F.rel
    refine ⟨pairT (compT rF (pairT sndT
      (pairT (compT sndT (compT eF (compT fstT fstT))) (compT fstT fstT))))
      (compT sndT fstT), ?_⟩
    rintro x x' c d ⟨y, a, b, rfl, ha, hb⟩ hd
    obtain ⟨u, v, huv, _, hyy⟩ := heF x y a ha
    obtain ⟨a', ha', hFa'⟩ := hrF x x' y y d v a hd hyy ha
    exact ⟨fork a' b, by ev', y, a', b, rfl, hFa', hb⟩

/-- Landing in an inverse image is equivalent to landing after composition. -/
theorem lands_inverseImage_iff {X Y Z : RObj} (F : FRel X Y) (P : SPred Y)
    (H : FRel Z X) : Lands H (inverseImage F P) ↔ Lands (comp F H) P := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨vF, hvF⟩ := F.sv
    obtain ⟨rP, hrP⟩ := P.rel
    refine ⟨compT rP (pairT (compT sndT (compT e fstT))
      (compT vF (pairT (compT fstT (compT e fstT)) sndT))), ?_⟩
    rintro z y c ⟨x, a, b, rfl, ha, hb⟩
    obtain ⟨d, hd, y', a', b', rfl, ha', hb'⟩ := he z x a ha
    obtain ⟨v, hv, hyy⟩ := hvF x y' y a' b ha' hb
    obtain ⟨out, hout, hPout⟩ := hrP y' y b' v hb' hyy
    exact ⟨out, by ev', hPout⟩
  · rintro ⟨e, he⟩
    obtain ⟨eH, heH⟩ := H.strict
    obtain ⟨tF, htF⟩ := F.tot
    let aT := compT tF (compT sndT eH)
    refine ⟨pairT aT (compT e (pairT idT aT)), ?_⟩
    intro z x c hc
    obtain ⟨u, v, huv, _, hxx⟩ := heH z x c hc
    obtain ⟨a, y, ha, hFa⟩ := htF x v hxx
    obtain ⟨b, hb, hPb⟩ := he z y (fork c a) ⟨x, c, a, rfl, hc, hFa⟩
    exact ⟨fork a b, by dsimp [aT]; ev', y, a, b, rfl, hFa, hPb⟩

/-- Characteristic maps commute with inverse image. -/
theorem chi_inverseImage {X Y : RObj} (F : FRel X Y) (P : SPred Y) :
    (comp (chi P) F).Equiv (chi (inverseImage F P)) := by
  apply chi_unique
  · exact (comp_assoc _ _ _).trans
      ((lands_iff_square _ P).mp ((lands_inverseImage_iff F P _).mp (incl_lands _)))
  · intro Z H h
    exact (lands_inverseImage_iff F P H).mpr
      ((lands_iff_square _ P).mpr ((comp_assoc _ _ _).symm.trans h))

/-- Equivalence of strict predicates composes uniformly. -/
theorem spred_equiv_trans {X : RObj} {P Q R : SPred X}
    (h : P.Equiv Q) (k : Q.Equiv R) : P.Equiv R := by
  have half {P Q R : SPred X}
      (h : ∃ e, ∀ x a, P.P x a → ∃ b, Eval e a b ∧ Q.P x b)
      (k : ∃ e, ∀ x a, Q.P x a → ∃ b, Eval e a b ∧ R.P x b) :
      ∃ e, ∀ x a, P.P x a → ∃ b, Eval e a b ∧ R.P x b := by
    obtain ⟨e, he⟩ := h
    obtain ⟨f, hf⟩ := k
    refine ⟨compT f e, fun x a ha => ?_⟩
    obtain ⟨b, hb, hQb⟩ := he x a ha
    obtain ⟨c, hc, hRc⟩ := hf x b hQb
    exact ⟨c, compT_eval hb hc, hRc⟩
  exact ⟨half h.1 k.1, half k.2 h.2⟩

theorem chi_reflects_equiv {X : RObj} {P Q : SPred X}
    (h : (chi P).Equiv (chi Q)) : P.Equiv Q :=
  spred_equiv_trans (pred_chi P).symm (spred_equiv_trans (pred_congr h) (pred_chi Q))

/-- A fixed family represents only one predicate up to uniform equivalence. -/
theorem represents_pred_unique {X Y : RObj} (T : FRel Y (power X))
    {P Q : SPred (prod X Y)} (hP : Represents T P) (hQ : Represents T Q) : P.Equiv Q := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hP
  obtain ⟨⟨f', hf'⟩, ⟨g', hg'⟩⟩ := hQ
  constructor
  · refine ⟨compT g' f, ?_⟩
    rintro ⟨x, y⟩ a ha
    obtain ⟨b, hb, R, c, m, rfl, hc, hm⟩ := hf x y a ha
    obtain ⟨d, hd, hQd⟩ := hg' x y R c m hc hm
    exact ⟨d, compT_eval hb hd, hQd⟩
  · refine ⟨compT g f', ?_⟩
    rintro ⟨x, y⟩ a ha
    obtain ⟨b, hb, R, c, m, rfl, hc, hm⟩ := hf' x y a ha
    obtain ⟨d, hd, hPd⟩ := hg x y R c m hc hm
    exact ⟨d, compT_eval hb hd, hPd⟩

theorem represents_pred_congr {X Y : RObj} (T : FRel Y (power X))
    {P Q : SPred (prod X Y)} (h : P.Equiv Q) (hP : Represents T P) : Represents T Q := by
  obtain ⟨⟨e, he⟩, ⟨e', he'⟩⟩ := h
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩⟩ := hP
  constructor
  · refine ⟨compT f e', fun x y a ha => ?_⟩
    obtain ⟨b, hb, hPb⟩ := he' (x, y) a ha
    obtain ⟨c, hc, hTc⟩ := hf x y b hPb
    exact ⟨c, compT_eval hb hc, hTc⟩
  · refine ⟨compT e g, fun x y R c m hc hm => ?_⟩
    obtain ⟨b, hb, hPb⟩ := hg x y R c m hc hm
    obtain ⟨d, hd, hQd⟩ := he (x, y) b hPb
    exact ⟨d, compT_eval hb hd, hQd⟩

/-- The product map `id × T`, using the checked binary product. -/
def familyMap {X Y : RObj} (T : FRel Y (power X)) :
    FRel (prod X Y) (prod X (power X)) := pairR (fstR X Y) (comp T (sndR X Y))

/-- Pulling membership back along `id × T` recovers the predicate represented by `T`. -/
theorem represents_inverseImage {X Y : RObj} (T : FRel Y (power X)) :
    Represents T (inverseImage (familyMap T) (mem X)) := by
  obtain ⟨eT, heT⟩ := T.strict
  obtain ⟨rT, hrT⟩ := T.rel
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨sY, hsY⟩ := Y.sym
  obtain ⟨eM, heM⟩ := (mem X).strict
  obtain ⟨rM, hrM⟩ := (mem X).rel
  constructor
  · let tC := compT sndT (compT sndT fstT)
    let xE := compT fstT (compT fstT fstT)
    let yE := compT sndT (compT fstT (compT sndT fstT))
    let rE := compT sndT (compT eT tC)
    refine ⟨pairT
      (compT rT (pairT (compT sY yE) (pairT rE tC)))
      (compT rM (pairT sndT (pairT (compT sX xE) rE))), ?_⟩
    rintro x y a ⟨⟨x', R⟩, u, m, rfl,
      ⟨i, j, rfl, ⟨ax, ay, rfl, hxx', _⟩,
        y', v, c, rfl, ⟨_, byy', rfl, _, hyy'⟩, hTc⟩, hMm⟩
    obtain ⟨uT, vT, huvT, _, hRR⟩ := heT y' R c hTc
    obtain ⟨sy, hsy, hy'y⟩ := hsY y y' byy' hyy'
    obtain ⟨c', hc', hTc'⟩ := hrT y' y R R sy vT c hy'y hRR hTc
    obtain ⟨sx, hsx, hx'x⟩ := hsX x x' ax hxx'
    obtain ⟨m', hm', hMm'⟩ := hrM (x', R) (x, R) m (fork sx vT) hMm
      ⟨sx, vT, rfl, hx'x, hRR⟩
    exact ⟨fork c' m', by dsimp [tC, xE, yE, rE]; ev', R, c', m', rfl, hTc', hMm'⟩
  · let ax := compT fstT (compT eM sndT)
    let ay := compT fstT (compT eT fstT)
    refine ⟨pairT (pairT (pairT ax ay) (pairT (pairT ax ay) fstT)) sndT, ?_⟩
    intro x y R c m hc hm
    obtain ⟨u, v, huv, hyy, _⟩ := heT y R c hc
    obtain ⟨w, hw, a, b, rfl, hxx, _⟩ := heM (x, R) m hm
    exact ⟨fork (fork (fork a u) (fork (fork a u) c)) m,
      by dsimp [ax, ay]; ev', (x, R), _, m, rfl,
      ⟨fork a u, fork (fork a u) c, rfl, ⟨a, u, rfl, hxx, hyy⟩,
        ⟨y, fork a u, c, rfl, ⟨a, u, rfl, hxx, hyy⟩, hc⟩⟩, hm⟩

/-- The core representation condition is exactly the categorical evaluation equation. -/
theorem represents_iff_eval {X Y : RObj} (T : FRel Y (power X)) (Q : SPred (prod X Y)) :
    Represents T Q ↔ (comp (chi (mem X)) (familyMap T)).Equiv (chi Q) := by
  have hT := represents_inverseImage T
  have hχ := chi_inverseImage (familyMap T) (mem X)
  constructor
  · intro h
    exact hχ.trans (chi_congr (represents_pred_unique T hT h))
  · intro h
    exact represents_pred_congr T (chi_reflects_equiv (hχ.symm.trans h)) hT

/-- The categorical map `id_X × t`, for the chosen core products. -/
def prodMap (X : RObj) {Y Z : RObj} (t : Y ⟶ Z) : prod X Y ⟶ prod X Z :=
  Mor.pair (Mor.of (fstR X Y)) (Mor.comp (Mor.of (sndR X Y)) t)

theorem prodMap_of {X Y : RObj} (T : FRel Y (power X)) :
    prodMap X (Mor.of T) = Mor.of (familyMap T) := rfl

theorem representsMor_iff_eval {X Y : RObj} (t : Y ⟶ power X) (Q : SPred (prod X Y)) :
    RepresentsMor t Q ↔ prodMap X t ≫ Mor.of (chi (mem X)) = Mor.of (chi Q) := by
  have hmap := prodMap_of (Mor.rep t)
  rw [Mor.of_rep] at hmap
  rw [hmap]
  exact (represents_iff_eval (Mor.rep t) Q).trans ⟨Mor.sound, Mor.exact⟩

/-- The power object represents all maps from a product into the classifier. -/
theorem power_transpose_unique {X Y : RObj} (χ : prod X Y ⟶ omega) :
    ∃! t : Y ⟶ power X, prodMap X t ≫ Mor.of (chi (mem X)) = χ := by
  let Q := pred (Mor.rep χ)
  have hχ : Mor.of (chi Q) = χ := (Mor.sound (chi_pred (Mor.rep χ))).trans (Mor.of_rep χ)
  obtain ⟨t, ht, huniq⟩ := power_family_unique Q
  exact ⟨t, ((representsMor_iff_eval t Q).mp ht).trans hχ,
    fun s hs => huniq s ((representsMor_iff_eval s Q).mpr (hs.trans hχ.symm))⟩

/-- A power object, expressed by the universal property of `Ω^X`.

Mathlib v4.34.1 has no power-object/elementary-topos class. This explicit
interface uses Mathlib morphisms, equations, and the checked chosen products.
Together with a subobject classifier this is the power-object characterization
of an elementary topos. -/
structure PowerObject (X : RObj) where
  obj : RObj
  eval : prod X obj ⟶ omega
  universal : ∀ (Y : RObj) (χ : prod X Y ⟶ omega),
    ∃! t : Y ⟶ obj, prodMap X t ≫ eval = χ

def powerObject (X : RObj) : PowerObject X where
  obj := power X
  eval := Mor.of (chi (mem X))
  universal _ χ := power_transpose_unique χ

/-- The realizability category is an elementary topos, via finite limits,
a subobject classifier, and the categorical power-object universal property. -/
theorem elementary_topos : HasFiniteLimits RObj ∧ HasSubobjectClassifier RObj ∧
    ∀ X : RObj, Nonempty (PowerObject X) :=
  ⟨inferInstance, inferInstance, fun X => ⟨powerObject X⟩⟩

end TreeCalculus.Tree.RObj
