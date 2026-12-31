/-
# Exponentials in the realizability topos

`Y^X` is the object of functional relations from `X` to `Y`: the subobject of
the power object `P(X × Y)` cut out by the strict predicate "single-valued and
total". With evaluation `ev : Y^X × X → Y` and currying this makes the topos
cartesian closed, which with finite limits and the subobject classifier is the
other standard definition of an elementary topos.

* `RObj.funcPred`      the predicate "is a functional relation" on `P(X × Y)`
* `RObj.exp`           `Y^X`, as a subobject of `P(X × Y)`
* `RObj.evR`           evaluation
* `RObj.curryR`        the transpose of `H : Z × X → Y`
* `RObj.exp_beta`      `ev ∘ (Λ H × id) ≡ H`
* `RObj.exp_unique`    uniqueness of the transpose
* `RObj.exponential`   the universal property, packaged
-/
import TreeCalculus.Eager

namespace TreeCalculus
namespace Tree
namespace RObj
open Expr

/-! ## Functional relations as a predicate on the power object -/

/-- `v` witnesses that the family `R` on `X × Y` is single-valued in its
second component. -/
def SVw (X Y : RObj) (R : X.carrier × Y.carrier → Tree → Prop) (v : Tree) : Prop :=
  ∀ x y y' a b, R (x, y) a → R (x, y') b → ∃ c, Eval v (fork a b) c ∧ Y.E y y' c

/-- `t` witnesses that the family `R` on `X × Y` is total in its first
component. -/
def Totw (X Y : RObj) (R : X.carrier × Y.carrier → Tree → Prop) (t : Tree) : Prop :=
  ∀ x a, X.E x x a → ∃ b y, Eval t a b ∧ R (x, y) b

/-- Selectors into the realizer `fork b k` of `funcPred.rel`, with
`b = fork (fork s r) (fork v t)` and `k = fork (fork s2 r2) (fork f g)`. -/
private def selS : Tree := compT fstT (compT fstT fstT)
private def selR : Tree := compT sndT (compT fstT fstT)
private def selV : Tree := compT fstT (compT sndT fstT)
private def selT : Tree := compT sndT (compT sndT fstT)
private def selF : Tree := compT fstT (compT sndT sndT)
private def selG : Tree := compT sndT (compT sndT sndT)

/-- The strict predicate on `P(X × Y)` saying that a family is a functional
relation: strict, relational, single-valued and total, with realizers. -/
def funcPred (X Y : RObj) : SPred (power (prod X Y)) where
  P := fun R b => ∃ s r v t, b = fork (fork s r) (fork v t)
    ∧ Str (prod X Y) R s ∧ Rel (prod X Y) R r ∧ SVw X Y R v ∧ Totw X Y R t
  strict := by
    refine ⟨pairT fstT (fork leaf (fork idT idT)), ?_⟩
    rintro R b ⟨s, r, v, t, rfl, hs, hr, _, _⟩
    exact ⟨_, by ev', s, r, idT, idT, rfl, hs, hr, fun p => Imp.id _, fun p => Imp.id _⟩
  rel := by
    -- on `fork i a`: s (g a)
    let S' := curryT (apT (compT selS fstT) (apT (compT selG fstT) sndT))
    -- on `fork i (fork a b)`: f (r (fork (g a) b))
    let R' := curryT (apT (compT selF fstT)
      (apT (compT selR fstT) (pairT (apT (compT selG fstT) (compT fstT sndT)) (compT sndT sndT))))
    -- on `fork i (fork a b)`: v (fork (g a) (g b))
    let V' := curryT (apT (compT selV fstT)
      (pairT (apT (compT selG fstT) (compT fstT sndT)) (apT (compT selG fstT) (compT sndT sndT))))
    -- on `fork i a`: f (t a)
    let T' := curryT (apT (compT selF fstT) (apT (compT selT fstT) sndT))
    refine ⟨pairT (pairT S' R') (pairT V' T'), ?_⟩
    rintro R R' b k ⟨s, r, v, t, rfl, hs, hr, hv, ht⟩ ⟨s2, r2, f, g, rfl, _, _, hf, hg⟩
    refine ⟨_, by ev', _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩
    · intro p a ha
      obtain ⟨a1, ha1, hR⟩ := hg p a ha
      obtain ⟨b1, hb1, hpp⟩ := hs p a1 hR
      exact ⟨b1, (curry_beta _ _ _ _).mpr (by dsimp [selS, selG]; ev'), hpp⟩
    · intro p p' a b ha hb
      obtain ⟨a1, ha1, hR⟩ := hg p a ha
      obtain ⟨c1, hc1, hRp'⟩ := hr p p' a1 b hR hb
      obtain ⟨c2, hc2, hR'p'⟩ := hf p' c1 hRp'
      exact ⟨c2, (curry_beta _ _ _ _).mpr (by dsimp [selF, selR, selG]; ev'), hR'p'⟩
    · intro x y y' a b ha hb
      obtain ⟨a1, ha1, hRa⟩ := hg (x, y) a ha
      obtain ⟨b1, hb1, hRb⟩ := hg (x, y') b hb
      obtain ⟨c, hc, hyy'⟩ := hv x y y' a1 b1 hRa hRb
      exact ⟨c, (curry_beta _ _ _ _).mpr (by dsimp [selV, selG]; ev'), hyy'⟩
    · intro x a ha
      obtain ⟨b, y, hb, hRb⟩ := ht x a ha
      obtain ⟨b', hb', hR'b⟩ := hf (x, y) b hRb
      exact ⟨b', y, (curry_beta _ _ _ _).mpr (by dsimp [selF, selT]; ev'), hR'b⟩

/-- **The exponential `Y^X`**: functional relations from `X` to `Y`, as a
subobject of the power object `P(X × Y)`. -/
def exp (X Y : RObj) : RObj := sub (funcPred X Y)

/-- The inclusion `Y^X ↪ P(X × Y)`. -/
def expIncl (X Y : RObj) : FRel (exp X Y) (power (prod X Y)) := incl (funcPred X Y)

/-! ## Evaluation -/

/-- Selectors into a realizer `k` of `(exp X Y).E R R'`, with
`k = fork (fork (fork s2 r2) (fork f g)) (fork (fork s r) (fork v t))`. -/
private def kS : Tree := compT fstT (compT fstT sndT)
private def kR : Tree := compT sndT (compT fstT sndT)
private def kV : Tree := compT fstT (compT sndT sndT)
private def kT : Tree := compT sndT (compT sndT sndT)
private def kF : Tree := compT fstT (compT sndT fstT)
private def kG : Tree := compT sndT (compT sndT fstT)

theorem exp_E_iff (X Y : RObj) (R R' : (exp X Y).carrier) (k : Tree) :
    (exp X Y).E R R' k ↔ ∃ kp kf, k = fork kp kf ∧ (power (prod X Y)).E R R' kp
      ∧ (funcPred X Y).P R kf := Iff.rfl

/-- **Evaluation** `Y^X × X → Y`: a functional relation together with its
witnesses, and a point, are sent to the value. -/
def evR (X Y : RObj) : FRel (prod (exp X Y) X) Y where
  F := fun p y c => ∃ k a, c = fork k a ∧ (exp X Y).E p.1 p.1 k ∧ p.1 (p.2, y) a
  strict := by
    refine ⟨pairT (pairT fstT (compT fstT (apT (compT kS fstT) sndT)))
      (compT sndT (apT (compT kS fstT) sndT)), ?_⟩
    rintro ⟨R, x⟩ y c ⟨k, a, rfl, hk, ha⟩
    obtain ⟨kp, kf, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩ := hk
    obtain ⟨b, hb, px, py, rfl, hxx, hyy⟩ := hs (x, y) a ha
    refine ⟨fork (fork kp (fork (fork s r) (fork v t))) px, py, by dsimp [kS]; ev', ?_, hyy⟩
    exact ⟨_, px, rfl, ⟨kp, _, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩, hxx⟩
  rel := by
    obtain ⟨sE, hsE⟩ := (exp X Y).sym
    obtain ⟨tE, htE⟩ := (exp X Y).trans
    -- input `fork a0 (fork b0 c)` with `a0 = fork kRR' ax`, `c = fork k a`
    refine ⟨pairT
      (compT tE (pairT (compT sE (compT fstT fstT)) (compT fstT fstT)))
      (apT (compT kF (compT fstT fstT))
        (apT (compT kR (compT fstT (compT sndT sndT)))
          (pairT (compT sndT (compT sndT sndT))
            (pairT (compT sndT fstT) (compT fstT sndT))))), ?_⟩
    rintro ⟨R, x⟩ ⟨R', x'⟩ y y' a0' b0' c' ⟨kRR', ax, rfl, hRR', hxx'⟩ hyy' ⟨k, a, rfl, hk, ha⟩
    obtain ⟨sk, hsk, hR'R⟩ := hsE _ _ kRR' hRR'
    obtain ⟨k', hk', hR'R'⟩ := htE _ _ _ sk kRR' hR'R hRR'
    obtain ⟨kp, kf, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩ := hk
    obtain ⟨a1, ha1, hRx'⟩ := hr (x, y) (x', y') a (fork ax b0') ha ⟨ax, b0', rfl, hxx', hyy'⟩
    obtain ⟨kp2, kf2, rfl, ⟨s3, r3, f, g, rfl, _, _, hf, _⟩, _⟩ := hRR'
    obtain ⟨a', ha', hR'a'⟩ := hf (x', y') a1 hRx'
    exact ⟨fork k' a', by dsimp [kF, kR]; ev', k', a', rfl, hR'R', hR'a'⟩
  sv := by
    refine ⟨apT (compT kV (compT fstT fstT)) (pairT (compT sndT fstT) (compT sndT sndT)), ?_⟩
    rintro ⟨R, x⟩ y y' c1 c2 ⟨k, a, rfl, hk, ha⟩ ⟨k2, a2, rfl, _, ha2⟩
    obtain ⟨kp, kf, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩ := hk
    obtain ⟨d, hd, hyy'⟩ := hv x y y' a a2 ha ha2
    exact ⟨d, by dsimp [kV]; ev', hyy'⟩
  tot := by
    refine ⟨pairT fstT (apT (compT kT fstT) sndT), ?_⟩
    rintro ⟨R, x⟩ a0 ⟨k, ax, rfl, hk, hxx⟩
    obtain ⟨kp, kf, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩ := hk
    obtain ⟨b, y, hb, hRb⟩ := ht x ax hxx
    exact ⟨fork (fork kp (fork (fork s r) (fork v t))) b, y, by dsimp [kT]; ev', _, b, rfl,
      ⟨kp, _, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩, hRb⟩

/-! ## Currying -/

/-- The family `H(z, -, -)` on `X × Y`. -/
def sliceH {Z X Y : RObj} (H : FRel (prod Z X) Y) (z : Z.carrier) :
    X.carrier × Y.carrier → Tree → Prop :=
  fun p a => H.F (z, p.1) p.2 a

/-- Strictness of every slice, by one tree. -/
theorem sliceH_str {Z X Y : RObj} (H : FRel (prod Z X) Y) :
    ∃ s, ∀ z, Str (prod X Y) (sliceH H z) s := by
  obtain ⟨eH, hH⟩ := H.strict
  refine ⟨compT (pairT (compT sndT fstT) sndT) eH, fun z p a ha => ?_⟩
  obtain ⟨b, q, hb, ⟨pz, px, rfl, _, hxx⟩, hyy⟩ := hH (z, p.1) p.2 a ha
  exact ⟨fork px q, by ev', px, q, rfl, hxx, hyy⟩

/-- Relationality of the slice at `z`, from a realizer of `z`'s existence. On
`fork ez (fork a (fork bx by))` it runs `H.rel` on `fork (fork ez bx) (fork by a)`. -/
noncomputable def sliceRelT {Z X Y : RObj} (H : FRel (prod Z X) Y) : Tree :=
  compT (Classical.choose H.rel)
    (pairT (pairT fstT (compT fstT (compT sndT sndT)))
      (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT)))

theorem sliceH_rel {Z X Y : RObj} (H : FRel (prod Z X) Y) {z : Z.carrier} {ez : Tree}
    (hz : Z.E z z ez) : Rel (prod X Y) (sliceH H z) (curryAt (sliceRelT H) ez) := by
  have hrH := Classical.choose_spec H.rel
  rintro ⟨x, y⟩ ⟨x', y'⟩ a b ha ⟨bx, by', rfl, hxx', hyy'⟩
  obtain ⟨d, hd, hH⟩ := hrH (z, x) (z, x') y y' (fork ez bx) by' a ⟨ez, bx, rfl, hz, hxx'⟩ hyy' ha
  exact ⟨d, (curry_beta _ _ _ _).mpr (by dsimp [sliceRelT]; ev'), hH⟩

theorem sliceH_sv {Z X Y : RObj} (H : FRel (prod Z X) Y) :
    ∃ v, ∀ z, SVw X Y (sliceH H z) v := by
  obtain ⟨vH, hv⟩ := H.sv
  exact ⟨vH, fun z x y y' a b ha hb => hv (z, x) y y' a b ha hb⟩

/-- Totality of the slice at `z`: `curryAt tH ez` runs `H.tot` on `fork ez a`. -/
theorem sliceH_tot {Z X Y : RObj} (H : FRel (prod Z X) Y) {z : Z.carrier} {ez : Tree}
    (hz : Z.E z z ez) : Totw X Y (sliceH H z) (curryAt (Classical.choose H.tot) ez) := by
  have htH := Classical.choose_spec H.tot
  intro x a ha
  obtain ⟨b, y, hb, hH⟩ := htH (z, x) (fork ez a) ⟨ez, a, rfl, hz, ha⟩
  exact ⟨b, y, (curry_beta _ _ _ _).mpr hb, hH⟩

/-- The realizer of `(exp X Y).E (sliceH H z) (sliceH H z)`, computed from a
realizer of `z`'s existence. -/
noncomputable def sliceReflT {Z X Y : RObj} (H : FRel (prod Z X) Y) : Tree :=
  let sS := Classical.choose (sliceH_str H)
  let vH := Classical.choose (sliceH_sv H)
  pairT (pairT (pairT (fork leaf sS) (curryT (sliceRelT H))) (fork leaf (fork idT idT)))
    (pairT (pairT (fork leaf sS) (curryT (sliceRelT H)))
      (pairT (fork leaf vH) (curryT (Classical.choose H.tot))))

theorem sliceH_refl {Z X Y : RObj} (H : FRel (prod Z X) Y) {z : Z.carrier} {ez : Tree}
    (hz : Z.E z z ez) : ∃ k, Eval (sliceReflT H) ez k ∧ (exp X Y).E (sliceH H z) (sliceH H z) k := by
  have hs := Classical.choose_spec (sliceH_str H)
  have hv := Classical.choose_spec (sliceH_sv H)
  refine ⟨_, by dsimp [sliceReflT]; ev', _, _, rfl, ⟨_, _, idT, idT, rfl, hs z, sliceH_rel H hz,
    fun p => Imp.id _, fun p => Imp.id _⟩, ⟨_, _, _, _, rfl, hs z, sliceH_rel H hz, hv z, sliceH_tot H hz⟩⟩

/-- Moving a slice along `Z.E z z'`: on `fork c a` it runs `H.rel` on
`fork (fork c px) (fork py a)`, where `fork (fork _ px) py` is `H.strict` on `a`. -/
noncomputable def sliceMoveT {Z X Y : RObj} (H : FRel (prod Z X) Y) : Tree :=
  let eH := Classical.choose H.strict
  compT (Classical.choose H.rel)
    (pairT (pairT fstT (compT sndT (compT fstT (compT eH sndT))))
      (pairT (compT sndT (compT eH sndT)) sndT))

theorem sliceH_move_imp {Z X Y : RObj} (H : FRel (prod Z X) Y) {z z' : Z.carrier} {c : Tree}
    (hc : Z.E z z' c) : ∀ p, Imp (curryAt (sliceMoveT H) c) (sliceH H z p) (sliceH H z' p) := by
  have heH := Classical.choose_spec H.strict
  have hrH := Classical.choose_spec H.rel
  rintro ⟨x, y⟩ a ha
  obtain ⟨b, q, hb, ⟨pz, px, rfl, _, hxx⟩, hyy⟩ := heH (z, x) y a ha
  obtain ⟨d, hd, hH⟩ := hrH (z, x) (z', x) y y (fork c px) q a ⟨c, px, rfl, hc, hxx⟩ hyy ha
  exact ⟨d, (curry_beta _ _ _ _).mpr (by dsimp [sliceMoveT]; ev'), hH⟩

/-- From `Z.E z z' c` to `(exp X Y).E (sliceH H z) (sliceH H z')`. -/
noncomputable def sliceMoveE {Z X Y : RObj} (H : FRel (prod Z X) Y) : Tree :=
  let sS := Classical.choose (sliceH_str H)
  let vH := Classical.choose (sliceH_sv H)
  let sZ := Classical.choose Z.sym
  let tZ := Classical.choose Z.trans
  let EZ := compT tZ (pairT idT sZ)
  pairT (pairT (pairT (fork leaf sS) (compT (curryT (sliceRelT H)) EZ))
      (pairT (curryT (sliceMoveT H)) (compT (curryT (sliceMoveT H)) sZ)))
    (pairT (pairT (fork leaf sS) (compT (curryT (sliceRelT H)) EZ))
      (pairT (fork leaf vH) (compT (curryT (Classical.choose H.tot)) EZ)))

theorem sliceH_move {Z X Y : RObj} (H : FRel (prod Z X) Y) {z z' : Z.carrier} {c : Tree}
    (hc : Z.E z z' c) : ∃ w, Eval (sliceMoveE H) c w ∧ (exp X Y).E (sliceH H z) (sliceH H z') w := by
  have hs := Classical.choose_spec (sliceH_str H)
  have hv := Classical.choose_spec (sliceH_sv H)
  have hsZ := Classical.choose_spec Z.sym
  have htZ := Classical.choose_spec Z.trans
  obtain ⟨c', hc', hz'z⟩ := hsZ _ _ c hc
  obtain ⟨ez, hez, hzz⟩ := htZ _ _ _ c c' hc hz'z
  refine ⟨_, by dsimp [sliceMoveE]; ev', _, _, rfl,
    ⟨_, _, _, _, rfl, hs z, sliceH_rel H hzz, sliceH_move_imp H hc, sliceH_move_imp H hz'z⟩,
    ⟨_, _, _, _, rfl, hs z, sliceH_rel H hzz, hv z, sliceH_tot H hzz⟩⟩

/-- **The transpose** `Λ H : Z → Y^X` of `H : Z × X → Y`. -/
def curryR {Z X Y : RObj} (H : FRel (prod Z X) Y) : FRel Z (exp X Y) where
  F := fun z R c => ∃ ez k, c = fork ez k ∧ Z.E z z ez ∧ (exp X Y).E R (sliceH H z) k
  strict := by
    obtain ⟨sE, hsE⟩ := (exp X Y).sym
    obtain ⟨tE, htE⟩ := (exp X Y).trans
    refine ⟨pairT fstT (compT tE (pairT sndT (compT sE sndT))), ?_⟩
    rintro z R c ⟨ez, k, rfl, hz, hk⟩
    obtain ⟨k', hk', hSR⟩ := hsE _ _ k hk
    obtain ⟨kk, hkk, hRR⟩ := htE _ _ _ k k' hk hSR
    exact ⟨ez, kk, by ev', hz, hRR⟩
  rel := by
    obtain ⟨sE, hsE⟩ := (exp X Y).sym
    obtain ⟨tE, htE⟩ := (exp X Y).trans
    obtain ⟨sZ, hsZ⟩ := Z.sym
    obtain ⟨tZ, htZ⟩ := Z.trans
    -- input `fork a0 (fork b0 (fork ez k))`
    refine ⟨pairT (compT tZ (pairT (compT sZ fstT) fstT))
      (compT tE (pairT (compT sE (compT fstT sndT))
        (compT tE (pairT (compT sndT (compT sndT sndT)) (compT (sliceMoveE H) fstT))))), ?_⟩
    rintro z z' R R' a0 b0 c ha0 hb0 ⟨ez, k, rfl, _, hk⟩
    obtain ⟨sa, hsa, hz'z⟩ := hsZ _ _ a0 ha0
    obtain ⟨ez', hez', hz'z'⟩ := htZ _ _ _ sa a0 hz'z ha0
    obtain ⟨w, hw, hmove⟩ := sliceH_move H ha0
    obtain ⟨k1, hk1, hRz'⟩ := htE _ _ _ k w hk hmove
    obtain ⟨b', hb', hR'R⟩ := hsE _ _ b0 hb0
    obtain ⟨k', hk', hR'z'⟩ := htE _ _ _ b' k1 hR'R hRz'
    exact ⟨fork ez' k', by ev', ez', k', rfl, hz'z', hR'z'⟩
  sv := by
    obtain ⟨sE, hsE⟩ := (exp X Y).sym
    obtain ⟨tE, htE⟩ := (exp X Y).trans
    refine ⟨compT tE (pairT (compT sndT fstT) (compT sE (compT sndT sndT))), ?_⟩
    rintro z R R' c c' ⟨ez, k, rfl, _, hk⟩ ⟨ez', k', rfl, _, hk'⟩
    obtain ⟨k'', hk'', hSR'⟩ := hsE _ _ k' hk'
    obtain ⟨d, hd, hRR'⟩ := htE _ _ _ k k'' hk hSR'
    exact ⟨d, by ev', hRR'⟩
  tot := by
    refine ⟨pairT idT (sliceReflT H), fun z ez hz => ?_⟩
    obtain ⟨k0, hk0, hE⟩ := sliceH_refl H hz
    exact ⟨fork ez k0, sliceH H z, by ev', ez, k0, rfl, hz, hE⟩

/-! ## The universal property -/

/-- `G × id : Z × X → Y^X × X`, with the chosen products. -/
def prodMapR {Z X Y : RObj} (G : FRel Z (exp X Y)) : FRel (prod Z X) (prod (exp X Y) X) :=
  pairR (comp G (fstR Z X)) (sndR Z X)

/-- `ev ∘ (G × id) : Z × X → Y`. -/
def uncurryR {Z X Y : RObj} (G : FRel Z (exp X Y)) : FRel (prod Z X) Y :=
  comp (evR X Y) (prodMapR G)

/-- Selectors into a realizer `c` of `(uncurryR G).F (z, x) y`, with
`c = fork (fork (fork (fork u1 u2) w) (fork b1 b2)) (fork k2 a3)`. -/
private def pU1 : Tree := compT fstT (compT fstT (compT fstT fstT))
private def pW : Tree := compT sndT (compT fstT fstT)
private def pB2 : Tree := compT sndT (compT sndT fstT)
private def pK2 : Tree := compT fstT sndT
private def pA3 : Tree := compT sndT sndT

/-- **β.** Evaluating the transpose of `H` is `H`. -/
theorem exp_beta {Z X Y : RObj} (H : FRel (prod Z X) Y) : (uncurryR (curryR H)).Equiv H := by
  obtain ⟨eH, heH⟩ := H.strict
  obtain ⟨rH, hrH⟩ := H.rel
  obtain ⟨sZ, hsZ⟩ := Z.sym
  obtain ⟨sX, hsX⟩ := X.sym
  constructor
  · -- `f (a3)` from the exponential realizer, then move `(z1, x1)` to `(z, x)`
    let D1 := apT (compT kF (compT sndT pW)) pA3
    refine ⟨compT rH (pairT (pairT (compT sZ pU1) (compT sX pB2))
      (pairT (compT sndT (compT eH D1)) D1)), ?_⟩
    rintro ⟨z, x⟩ y c ⟨⟨R, x1⟩, a, b, rfl, ⟨a1, a2, rfl, ⟨z1, u, w, rfl, ⟨u1, u2, rfl, hzz1, hxx⟩,
      ⟨ez1, k, rfl, _, hk⟩⟩, ⟨b1, b2, rfl, _, hxx1⟩⟩, ⟨k2, a3, rfl, _, ha3⟩⟩
    obtain ⟨kp, kf, rfl, ⟨s, r, f, g, rfl, _, _, hf, _⟩, _⟩ := hk
    obtain ⟨d1, hd1, hH1⟩ := hf (x1, y) a3 ha3
    obtain ⟨q, py, hq, _, hyy⟩ := heH (z1, x1) y d1 hH1
    obtain ⟨su, hsu, hz1z⟩ := hsZ _ _ u1 hzz1
    obtain ⟨sb, hsb, hx1x⟩ := hsX _ _ b2 hxx1
    obtain ⟨d, hd, hH⟩ := hrH (z1, x1) (z, x) y y (fork su sb) py d1 ⟨su, sb, rfl, hz1z, hx1x⟩ hyy hH1
    exact ⟨d, by dsimp [D1, kF, pW, pA3, pU1, pB2]; ev', hH⟩
  · let EZ := compT fstT (compT fstT eH)
    let EX := compT sndT (compT fstT eH)
    let K0 := compT (sliceReflT H) EZ
    refine ⟨pairT (pairT (pairT (pairT EZ EX) (pairT EZ K0)) (pairT EZ EX)) (pairT K0 idT), ?_⟩
    rintro ⟨z, x⟩ y c hc
    obtain ⟨q, ey, hq, ⟨ez, ex, rfl, hzz, hxx⟩, _⟩ := heH (z, x) y c hc
    obtain ⟨k0, hk0, hE⟩ := sliceH_refl H hzz
    refine ⟨_, by dsimp [EZ, EX, K0]; ev', (sliceH H z, x), _, _, rfl,
      ⟨_, _, rfl, ⟨z, _, _, rfl, ⟨ez, ex, rfl, hzz, hxx⟩, ⟨ez, k0, rfl, hzz, hE⟩⟩,
        ⟨ez, ex, rfl, hzz, hxx⟩⟩, ⟨k0, c, rfl, hE, hc⟩⟩

/-- **Uniqueness of the transpose.** Any `G : Z → Y^X` with `ev ∘ (G × id) ≡ H`
is `Λ H`. -/
theorem exp_unique {Z X Y : RObj} (H : FRel (prod Z X) Y) (G : FRel Z (exp X Y))
    (hG : (uncurryR G).Equiv H) : G.Equiv (curryR H) := by
  obtain ⟨⟨eβ, hβ⟩, ⟨eβ', hβ'⟩⟩ := hG
  obtain ⟨eG, heG⟩ := G.strict
  obtain ⟨rG, hrG⟩ := G.rel
  obtain ⟨vG, hvG⟩ := G.sv
  obtain ⟨tG, htG⟩ := G.tot
  obtain ⟨sZ, hsZ⟩ := Z.sym
  obtain ⟨sX, hsX⟩ := X.sym
  obtain ⟨sE, hsE⟩ := (exp X Y).sym
  obtain ⟨tE, htE⟩ := (exp X Y).trans
  have half1 : ∃ e, ∀ z R a, G.F z R a → ∃ d, Eval e a d ∧ (curryR H).F z R d := by
    -- closures over `a`, run on `fork a a1`
    let EA := compT eG fstT
    let EZ := compT fstT EA
    let KRR := compT sndT EA
    let PX := compT fstT (apT (compT kS KRR) sndT)
    let F1 := compT eβ (pairT (pairT (pairT (pairT EZ PX) fstT) (pairT EZ PX)) (pairT KRR sndT))
    let EB := compT eβ' sndT
    let U1 := compT pU1 EB
    let W := compT pW EB
    let B2 := compT pB2 EB
    let K2 := compT pK2 EB
    let A3 := compT pA3 EB
    let D := compT rG (pairT (compT sZ U1) (pairT K2 W))
    let KRR' := compT vG (pairT fstT D)
    let A4 := apT (compT kG KRR') A3
    let PY := compT sndT (apT (compT kS KRR) A4)
    let G1 := apT (compT kR KRR) (pairT A4 (pairT (compT sX B2) PY))
    refine ⟨pairT (compT fstT eG)
      (pairT (pairT (pairT (compT kS (compT sndT eG)) (compT kR (compT sndT eG)))
        (pairT (curryT F1) (curryT G1))) (compT sndT (compT sndT eG))), ?_⟩
    intro z R a ha
    obtain ⟨ez, kRR, hE, hz, hkRR⟩ := heG z R a ha
    obtain ⟨kp, kf, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩ := hkRR
    refine ⟨_, by dsimp [kS, kR]; ev', ez, _, rfl, hz, _, _, rfl,
      ⟨s, r, _, _, rfl, hs, hr, ?_, ?_⟩, ⟨s, r, v, t, rfl, hs, hr, hv, ht⟩⟩
    · rintro ⟨x, y⟩ a1 ha1
      obtain ⟨b, hb, px, py, rfl, hxx, hyy⟩ := hs (x, y) a1 ha1
      obtain ⟨d, hd, hH⟩ := hβ (z, x) y
        (fork (fork (fork (fork ez px) a) (fork ez px)) (fork (fork kp (fork (fork s r) (fork v t))) a1))
        ⟨(R, x), _, _, rfl, ⟨_, _, rfl, ⟨z, _, _, rfl, ⟨ez, px, rfl, hz, hxx⟩, ha⟩,
          ⟨ez, px, rfl, hz, hxx⟩⟩, ⟨_, a1, rfl, ⟨kp, _, rfl, hkp, s, r, v, t, rfl, hs, hr, hv, ht⟩, ha1⟩⟩
      exact ⟨d, (curry_beta _ _ _ _).mpr (by dsimp [F1, EA, EZ, KRR, PX, kS]; ev'), hH⟩
    · rintro ⟨x, y⟩ a1 ha1
      obtain ⟨c0, hc0, hL⟩ := hβ' (z, x) y a1 ha1
      obtain ⟨⟨R', x1⟩, a', b', rfl, ⟨a1', a2', rfl, ⟨z1, u, w, rfl, ⟨u1, u2, rfl, hzz1, _⟩, hGw⟩,
        ⟨b1, b2, rfl, _, hxx1⟩⟩, ⟨k2, a3, rfl, hk2, ha3⟩⟩ := hL
      obtain ⟨su, hsu, hz1z⟩ := hsZ _ _ u1 hzz1
      obtain ⟨d, hd, hGd⟩ := hrG z1 z R' R' su k2 w hz1z hk2 hGw
      obtain ⟨k', hk', hRR'⟩ := hvG z R R' a d ha hGd
      obtain ⟨kp', kf', rfl, ⟨s', r', f', g', rfl, _, _, _, hg'⟩, _⟩ := hRR'
      obtain ⟨a4, ha4, hRa4⟩ := hg' (x1, y) a3 ha3
      obtain ⟨sb, hsb, hx1x⟩ := hsX _ _ b2 hxx1
      obtain ⟨b4, hb4, px', py', rfl, _, hyy⟩ := hs (x1, y) a4 hRa4
      obtain ⟨a5, ha5, hRa5⟩ := hr (x1, y) (x, y) a4 (fork sb py') hRa4 ⟨sb, py', rfl, hx1x, hyy⟩
      exact ⟨a5, (curry_beta _ _ _ _).mpr
        (by dsimp [G1, EA, KRR, EB, U1, W, B2, K2, A3, D, KRR', A4, PY, kS, kR, kG, pU1, pW, pB2, pK2, pA3]; ev'), hRa5⟩
  obtain ⟨e1, he1⟩ := half1
  refine ⟨⟨e1, he1⟩, ?_⟩
  refine ⟨compT rG (pairT fstT (pairT
    (compT tE (pairT (compT sndT (compT e1 (compT tG fstT))) (compT sE sndT)))
    (compT tG fstT))), ?_⟩
  rintro z R c ⟨ez, k, rfl, hz, hk⟩
  obtain ⟨a', R', ha', hG'⟩ := htG z ez hz
  obtain ⟨d, hd, ez', k1, rfl, _, hk1⟩ := he1 z R' a' hG'
  obtain ⟨k', hk', hSR⟩ := hsE _ _ k hk
  obtain ⟨w, hw, hR'R⟩ := htE _ _ _ k1 k' hk1 hSR
  obtain ⟨d', hd', hGd'⟩ := hrG z z R' R ez w a' hz hR'R hG'
  exact ⟨d', by ev', hGd'⟩

theorem uncurryR_congr {Z X Y : RObj} {G G' : FRel Z (exp X Y)} (h : G.Equiv G') :
    (uncurryR G).Equiv (uncurryR G') :=
  comp_congr (pair_congr (comp_congr (FRel.Equiv.refl _) h) (FRel.Equiv.refl _)) (FRel.Equiv.refl _)

/-- **Exponentials.** Every `H : Z × X → Y` has a transpose `Z → Y^X`, unique
up to equality, with `ev ∘ (Λ H × id) ≡ H`. -/
theorem exponential {Z X Y : RObj} (H : FRel (prod Z X) Y) :
    ∃ Λ : FRel Z (exp X Y), (uncurryR Λ).Equiv H
      ∧ ∀ Λ' : FRel Z (exp X Y), (uncurryR Λ').Equiv H → Λ'.Equiv Λ :=
  ⟨curryR H, exp_beta H, fun Λ' h => exp_unique H Λ' h⟩

end RObj
end Tree
end TreeCalculus
