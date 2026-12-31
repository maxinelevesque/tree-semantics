import TreeCalculusMathlib.Projectives
import Mathlib.CategoryTheory.Equivalence

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

namespace TreeCalculus.Tree
open Expr RObj

/-- A partitioned assembly with a uniformly realized equivalence relation.
Reflexivity is realized from an assembly realizer; strictness supplies
assembly realizers for both endpoints of an equality witness. -/
structure PartitionedRelation where
  assembly : Asm
  partitioned : Asm.Partitioned assembly
  E : assembly.carrier → assembly.carrier → Tree → Prop
  refl : ∃ e, ∀ x a, assembly.real x a → ∃ b, Eval e a b ∧ E x x b
  sym : ∃ e, ∀ x y a, E x y a → ∃ b, Eval e a b ∧ E y x b
  trans : ∃ e, ∀ x y z a b, E x y a → E y z b →
    ∃ c, Eval e (fork a b) c ∧ E x z c
  strict : ∃ e, ∀ x y c, E x y c → ∃ a b,
    Eval e c (fork a b) ∧ assembly.real x a ∧ assembly.real y b

namespace PartitionedRelation

def toRObj (X : PartitionedRelation) : RObj :=
  ⟨X.assembly.carrier, X.E, X.sym, X.trans⟩

/-- A tracked function with a uniform witness that it respects the relations. -/
structure Map (X Y : PartitionedRelation) where
  hom : Asm.Hom X.assembly Y.assembly
  respects : ∃ e, ∀ x x' a a' c, X.assembly.real x a → X.assembly.real x' a' →
    X.E x x' c → ∃ d, Eval e (fork a (fork a' c)) d ∧ Y.E (hom.fn x) (hom.fn x') d

/-- Uniform pointwise equality, rather than literal equality of functions. -/
def Map.Equiv {X Y : PartitionedRelation} (f g : Map X Y) : Prop :=
  ∃ e, ∀ x a, X.assembly.real x a →
    ∃ b, Eval e a b ∧ Y.E (f.hom.fn x) (g.hom.fn x) b

/-- The functional relation represented by an equality-respecting tracked function. -/
def Map.relation {X Y : PartitionedRelation} (f : Map X Y) : FRel X.toRObj Y.toRObj where
  F x y c := ∃ a k, c = fork a k ∧ X.assembly.real x a ∧ Y.E (f.hom.fn x) y k
  strict := by
    obtain ⟨r, hr⟩ := X.refl
    obtain ⟨s, hs⟩ := (idRel Y.toRObj).strict
    refine ⟨pairT (compT r fstT) (compT sndT (compT s sndT)), ?_⟩
    rintro x y c ⟨a, k, rfl, ha, hk⟩
    obtain ⟨b, hb, hxx⟩ := hr x a ha
    obtain ⟨u, v, huv, _, hyy⟩ := hs _ _ k hk
    exact ⟨b, v, by ev', hxx, hyy⟩
  rel := by
    obtain ⟨s, hs⟩ := X.strict
    obtain ⟨e, he⟩ := f.respects
    obtain ⟨sy, hsy⟩ := Y.sym
    obtain ⟨ty, hty⟩ := Y.trans
    let oldA := compT fstT (compT sndT sndT)
    let newA := compT sndT (compT s fstT)
    let eqF := compT e (pairT oldA (pairT newA fstT))
    refine ⟨pairT newA (compT ty (pairT (compT sy eqF)
      (compT ty (pairT (compT sndT (compT sndT sndT)) (compT fstT sndT))))), ?_⟩
    rintro x x' y y' a b c ha hb ⟨u, k, rfl, hu, hk⟩
    obtain ⟨u', v', huv', _, hv'⟩ := hs x x' a ha
    obtain ⟨d, hd, hfd⟩ := he x x' u v' a hu hv' ha
    obtain ⟨sd, hsd, hfsd⟩ := hsy _ _ d hfd
    obtain ⟨kb, hkb, hkb'⟩ := hty _ _ _ k b hk hb
    obtain ⟨out, hout, hout'⟩ := hty _ _ _ sd kb hfsd hkb'
    exact ⟨fork v' out, by dsimp [oldA, newA, eqF]; ev', v', out, rfl, hv', hout'⟩
  sv := by
    obtain ⟨s, hs⟩ := Y.sym
    obtain ⟨t, ht⟩ := Y.trans
    refine ⟨compT t (pairT (compT s (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro x y y' c c' ⟨a, k, rfl, _, hk⟩ ⟨a', k', rfl, _, hk'⟩
    obtain ⟨sk, hsk, hsk'⟩ := hs _ _ k hk
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ sk k' hsk' hk'
    exact ⟨out, by ev', hout'⟩
  tot := by
    obtain ⟨s, hs⟩ := X.strict
    obtain ⟨e, he⟩ := f.hom.tracked
    obtain ⟨r, hr⟩ := Y.refl
    refine ⟨pairT (compT fstT s) (compT r (compT e (compT fstT s))), ?_⟩
    intro x c hc
    obtain ⟨a, b, hab, ha, _⟩ := hs x x c hc
    obtain ⟨v, hv, hfv⟩ := he x a ha
    obtain ⟨k, hk, hfk⟩ := hr _ v hfv
    exact ⟨fork a k, f.hom.fn x, by ev', a, k, rfl, ha, hfk⟩

theorem Map.equiv_iff_relation {X Y : PartitionedRelation} (f g : Map X Y) :
    f.Equiv g ↔ f.relation.Equiv g.relation := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨s, hs⟩ := Y.sym
    obtain ⟨t, ht⟩ := Y.trans
    constructor
    · refine ⟨pairT fstT (compT t (pairT (compT s (compT e fstT)) sndT)), ?_⟩
      rintro x y c ⟨a, k, rfl, ha, hk⟩
      obtain ⟨b, hb, hfg⟩ := he x a ha
      obtain ⟨sb, hsb, hgf⟩ := hs _ _ b hfg
      obtain ⟨out, hout, hout'⟩ := ht _ _ _ sb k hgf hk
      exact ⟨fork a out, by ev', a, out, rfl, ha, hout'⟩
    · refine ⟨pairT fstT (compT t (pairT (compT e fstT) sndT)), ?_⟩
      rintro x y c ⟨a, k, rfl, ha, hk⟩
      obtain ⟨b, hb, hfg⟩ := he x a ha
      obtain ⟨out, hout, hout'⟩ := ht _ _ _ b k hfg hk
      exact ⟨fork a out, by ev', a, out, rfl, ha, hout'⟩
  · rintro ⟨⟨e, he⟩, _⟩
    obtain ⟨ef, hef⟩ := f.hom.tracked
    obtain ⟨r, hr⟩ := Y.refl
    obtain ⟨s, hs⟩ := Y.sym
    refine ⟨compT s (compT sndT (compT e (pairT idT (compT r ef)))), ?_⟩
    intro x a ha
    obtain ⟨b, hb, hfb⟩ := hef x a ha
    obtain ⟨k, hk, hfk⟩ := hr _ b hfb
    obtain ⟨c, hc, a', k', rfl, _, hgk⟩ := he x (f.hom.fn x) (fork a k)
      ⟨a, k, rfl, ha, hfk⟩
    obtain ⟨out, hout, hout'⟩ := hs _ _ k' hgk
    exact ⟨out, by ev', hout'⟩

def Map.identity (X : PartitionedRelation) : Map X X :=
  ⟨Asm.id X.assembly, compT sndT sndT,
    fun _ _ a a' c _ _ hc => ⟨c, by ev', hc⟩⟩

def Map.compose {X Y Z : PartitionedRelation} (g : Map Y Z) (f : Map X Y) : Map X Z where
  hom := Asm.comp g.hom f.hom
  respects := by
    obtain ⟨ef, hef⟩ := f.hom.tracked
    obtain ⟨rf, hrf⟩ := f.respects
    obtain ⟨rg, hrg⟩ := g.respects
    refine ⟨compT rg (pairT (compT ef fstT)
      (pairT (compT ef (compT fstT sndT)) rf)), ?_⟩
    intro x x' a a' c ha ha' hc
    obtain ⟨b, hb, hfb⟩ := hef x a ha
    obtain ⟨b', hb', hfb'⟩ := hef x' a' ha'
    obtain ⟨d, hd, hfd⟩ := hrf x x' a a' c ha ha' hc
    obtain ⟨out, hout, hout'⟩ := hrg _ _ b b' d hfb hfb' hfd
    exact ⟨out, by ev', hout'⟩

theorem Map.relation_identity (X : PartitionedRelation) :
    (Map.identity X).relation.Equiv (idRel X.toRObj) := by
  constructor
  · exact ⟨sndT, fun _ _ _ ⟨a, k, h, _, hk⟩ => h ▸ ⟨k, sndT_eval _ _, hk⟩⟩
  · obtain ⟨s, hs⟩ := X.strict
    refine ⟨pairT (compT fstT s) idT, ?_⟩
    intro x y c hc
    obtain ⟨a, b, hab, ha, _⟩ := hs x y c hc
    exact ⟨fork a c, by ev', a, c, rfl, ha, hc⟩

theorem Map.relation_compose {X Y Z : PartitionedRelation} (g : Map Y Z) (f : Map X Y) :
    (Map.compose g f).relation.Equiv (RObj.comp g.relation f.relation) := by
  obtain ⟨ef, hef⟩ := f.hom.tracked
  obtain ⟨ry, hry⟩ := Y.refl
  constructor
  · refine ⟨pairT (pairT fstT (compT ry (compT ef fstT)))
      (pairT (compT ef fstT) sndT), ?_⟩
    rintro x z c ⟨a, k, rfl, ha, hk⟩
    obtain ⟨b, hb, hfb⟩ := hef x a ha
    obtain ⟨r, hr, hfr⟩ := hry _ b hfb
    exact ⟨fork (fork a r) (fork b k), by ev', f.hom.fn x, _, _, rfl,
      ⟨a, r, rfl, ha, hfr⟩, ⟨b, k, rfl, hfb, hk⟩⟩
  · obtain ⟨rg, hrg⟩ := g.respects
    obtain ⟨tz, htz⟩ := Z.trans
    let aT := compT fstT fstT
    let bT := compT fstT sndT
    let kT := compT sndT fstT
    refine ⟨pairT aT (compT tz (pairT
      (compT rg (pairT (compT ef aT) (pairT bT kT))) (compT sndT sndT))), ?_⟩
    rintro x z c ⟨y, u, v, rfl, ⟨a, k, rfl, ha, hk⟩, ⟨b, l, rfl, hb, hl⟩⟩
    obtain ⟨b', hb', hfb'⟩ := hef x a ha
    obtain ⟨d, hd, hgd⟩ := hrg _ _ b' b k hfb' hb hk
    obtain ⟨out, hout, hout'⟩ := htz _ _ _ d l hgd hl
    exact ⟨fork a out, by dsimp [aT, bT, kT]; ev', a, out, rfl, ha, hout'⟩

instance mapSetoid (X Y : PartitionedRelation) : Setoid (Map X Y) where
  r := Map.Equiv
  iseqv := ⟨fun f => (Map.equiv_iff_relation f f).mpr (.refl _),
    fun {f g} h => (Map.equiv_iff_relation g f).mpr
      ((Map.equiv_iff_relation f g).mp h).symm,
    fun {f g h} hfg hgh => (Map.equiv_iff_relation f h).mpr
      (((Map.equiv_iff_relation f g).mp hfg).trans ((Map.equiv_iff_relation g h).mp hgh))⟩

def Hom (X Y : PartitionedRelation) := Quotient (mapSetoid X Y)

def Hom.of {X Y : PartitionedRelation} (f : Map X Y) : Hom X Y := Quotient.mk _ f

def Hom.toMor {X Y : PartitionedRelation} (f : Hom X Y) : X.toRObj ⟶ Y.toRObj :=
  Quotient.liftOn f (fun f => Mor.of f.relation)
    (fun f g h => Mor.sound ((Map.equiv_iff_relation f g).mp h))

theorem Hom.toMor_injective {X Y : PartitionedRelation} :
    Function.Injective (@Hom.toMor X Y) := by
  intro f g
  exact Quotient.inductionOn₂ f g fun f g h =>
    Quotient.sound ((Map.equiv_iff_relation f g).mpr (Mor.exact h))

def Hom.compose {X Y Z : PartitionedRelation} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.liftOn₂ f g (fun f g => Hom.of (Map.compose g f)) (by
    intro f g f' g' hf hg
    apply Quotient.sound
    apply (Map.equiv_iff_relation _ _).mpr
    exact (Map.relation_compose g f).trans
      ((comp_congr ((Map.equiv_iff_relation f f').mp hf)
        ((Map.equiv_iff_relation g g').mp hg)).trans (Map.relation_compose g' f').symm))

theorem Hom.toMor_compose {X Y Z : PartitionedRelation} (f : Hom X Y) (g : Hom Y Z) :
    Hom.toMor (Hom.compose f g) = Hom.toMor f ≫ Hom.toMor g :=
  Quotient.inductionOn₂ f g fun f g => Mor.sound (Map.relation_compose g f)

theorem Hom.toMor_identity (X : PartitionedRelation) :
    Hom.toMor (Hom.of (Map.identity X)) = 𝟙 X.toRObj :=
  Mor.sound (Map.relation_identity X)

instance : Category PartitionedRelation where
  Hom := Hom
  id X := Hom.of (Map.identity X)
  comp := Hom.compose
  id_comp f := Hom.toMor_injective (by
    rw [Hom.toMor_compose, Hom.toMor_identity, Category.id_comp])
  comp_id f := Hom.toMor_injective (by
    rw [Hom.toMor_compose, Hom.toMor_identity, Category.comp_id])
  assoc f g h := Hom.toMor_injective (by simp only [Hom.toMor_compose, Category.assoc])

/-- Interpretation of the explicit quotient category as functional relations. -/
def interpretation : PartitionedRelation ⥤ RObj where
  obj := toRObj
  map := Hom.toMor
  map_id := Hom.toMor_identity
  map_comp := Hom.toMor_compose

instance : interpretation.Faithful where
  map_injective := fun {_X _Y} _f _g h => Hom.toMor_injective h

/-- Every functional relation on these objects is represented by a tracked function.
Partitionedness makes the pointwise choices uniform on realizers. -/
theorem map_representation {X Y : PartitionedRelation} (F : FRel X.toRObj Y.toRObj) :
    ∃ f : Map X Y, f.relation.Equiv F := by
  obtain ⟨rx, hrx⟩ := X.refl
  obtain ⟨tf, htf⟩ := F.tot
  obtain ⟨sf, hsf⟩ := F.strict
  obtain ⟨sy, hsy⟩ := Y.strict
  obtain ⟨rf, hrf⟩ := F.rel
  obtain ⟨vf, hvf⟩ := F.sv
  let totalT := compT tf rx
  let trackT := compT fstT (compT sy (compT sndT (compT sf totalT)))
  have key : ∀ x, ∃ y, ∀ a, X.assembly.real x a → ∃ c b,
      Eval totalT a c ∧ F.F x y c ∧ Eval trackT a b ∧ Y.assembly.real y b := by
    intro x
    obtain ⟨a₀, ha₀⟩ := X.assembly.inhab x
    obtain ⟨k, hk, hxk⟩ := hrx x a₀ ha₀
    obtain ⟨c, y, hc, hfc⟩ := htf x k hxk
    obtain ⟨u, v, huv, _, hyv⟩ := hsf x y c hfc
    obtain ⟨b, b', hbb', hb, _⟩ := hsy y y v hyv
    refine ⟨y, fun a ha => ?_⟩
    cases X.partitioned x a a₀ ha ha₀
    exact ⟨c, b, by dsimp [totalT]; ev', hfc,
      by dsimp [trackT, totalT]; ev', hb⟩
  let fn := fun x => Classical.choose (key x)
  have hfn := fun x => Classical.choose_spec (key x)
  let f : Map X Y :=
    { hom := ⟨fn, trackT, fun x a ha => by
        obtain ⟨c, b, _, _, hb, hreal⟩ := hfn x a ha
        exact ⟨b, hb, hreal⟩⟩
      respects := by
        let cT := compT totalT fstT
        let c'T := compT totalT (compT fstT sndT)
        let eqT := compT sndT sndT
        let selfT := compT sndT (compT sf cT)
        refine ⟨compT vf (pairT (compT rf (pairT eqT (pairT selfT cT))) c'T), ?_⟩
        intro x x' a a' k ha ha' hk
        obtain ⟨c, b, hc, hfc, _, _⟩ := hfn x a ha
        obtain ⟨c', b', hc', hfc', _, _⟩ := hfn x' a' ha'
        obtain ⟨u, v, huv, _, hv⟩ := hsf x (fn x) c hfc
        obtain ⟨d, hd, hfd⟩ := hrf x x' (fn x) (fn x) k v c hk hv hfc
        obtain ⟨out, hout, hout'⟩ := hvf x' (fn x) (fn x') d c' hfd hfc'
        exact ⟨out, by dsimp [cT, c'T, eqT, selfT]; ev', hout'⟩ }
  refine ⟨f, ?_, ?_⟩
  · refine ⟨compT rf (pairT (compT rx fstT) (pairT sndT (compT totalT fstT))), ?_⟩
    rintro x y c ⟨a, k, rfl, ha, hk⟩
    obtain ⟨d, b, hd, hfd, _, _⟩ := hfn x a ha
    obtain ⟨r, hr, hxr⟩ := hrx x a ha
    obtain ⟨out, hout, hout'⟩ := hrf x x (fn x) y r k d hxr hk hfd
    exact ⟨out, by ev', hout'⟩
  · obtain ⟨sx, hsx⟩ := X.strict
    let aT := compT fstT (compT sx (compT fstT sf))
    refine ⟨pairT aT (compT vf (pairT (compT totalT aT) idT)), ?_⟩
    intro x y c hc
    obtain ⟨u, v, huv, hxu, _⟩ := hsf x y c hc
    obtain ⟨a, a', haa', ha, _⟩ := hsx x x u hxu
    obtain ⟨d, b, hd, hfd, _, _⟩ := hfn x a ha
    obtain ⟨out, hout, hout'⟩ := hvf x (fn x) y d c hfd hc
    exact ⟨fork a out, by dsimp [aT]; ev', a, out, rfl, ha, hout'⟩

instance : interpretation.Full where
  map_surjective := fun {_X _Y} m => Quotient.inductionOn m fun F => by
    obtain ⟨f, hf⟩ := map_representation F
    exact ⟨Hom.of f, Mor.sound hf⟩

/-- The canonical partitioned presentation, with endpoint realizers included
in its realized relation. The abstract lex-to-exact universal property is
deliberately left as a TODO; this construction proves the concrete equivalence. -/
def canonical (X : RObj) : PartitionedRelation where
  assembly := covAsm X
  partitioned := covAsm_partitioned X
  E p q c := ∃ k, c = fork p.1.2 (fork q.1.2 k) ∧ X.E p.1.1 q.1.1 k
  refl := ⟨pairT idT (pairT idT idT), by
    rintro p a rfl
    exact ⟨_, by ev', p.1.2, rfl, p.2⟩⟩
  sym := by
    obtain ⟨s, hs⟩ := X.sym
    refine ⟨pairT (compT fstT sndT) (pairT fstT (compT s (compT sndT sndT))), ?_⟩
    rintro p q c ⟨k, rfl, hk⟩
    obtain ⟨sk, hsk, hsk'⟩ := hs _ _ k hk
    exact ⟨_, by ev', sk, rfl, hsk'⟩
  trans := by
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨pairT (compT fstT fstT) (pairT (compT fstT (compT sndT sndT))
      (compT t (pairT (compT sndT (compT sndT fstT))
        (compT sndT (compT sndT sndT))))), ?_⟩
    rintro p q r a b ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ k l hk hl
    exact ⟨_, by ev', out, rfl, hout'⟩
  strict := ⟨pairT fstT (compT fstT sndT), by
    rintro p q c ⟨k, rfl, _⟩
    exact ⟨p.1.2, q.1.2, by ev', rfl, rfl⟩⟩

/-- The canonical cover viewed on the presented relation instead of the
discrete assembly. Its underlying predicate is exactly `covRel X`. -/
def canonicalForward (X : RObj) : FRel (canonical X).toRObj X where
  F := (covRel X).F
  strict := by
    obtain ⟨s, hs⟩ := (covRel X).strict
    refine ⟨pairT (compT (pairT idT (pairT idT idT)) (compT fstT s))
      (compT sndT s), ?_⟩
    intro p y c hc
    obtain ⟨a, b, hab, ⟨_, ha⟩, hb⟩ := hs p y c hc
    change a = p.1.2 at ha
    subst a
    exact ⟨_, b, by ev', ⟨p.1.2, rfl, p.2⟩, hb⟩
  rel := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    let kT := compT sndT (compT sndT fstT)
    let lT := compT sndT (compT sndT sndT)
    refine ⟨pairT (compT fstT (compT sndT fstT))
      (compT t (pairT (compT s kT) (compT t (pairT lT (compT fstT sndT))))), ?_⟩
    rintro p p' y y' a b c ⟨k, rfl, hk⟩ hb ⟨l, rfl, hl⟩
    obtain ⟨sk, hsk, hsk'⟩ := hs _ _ k hk
    obtain ⟨lb, hlb, hlb'⟩ := ht _ _ _ l b hl hb
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ sk lb hsk' hlb'
    exact ⟨_, by dsimp [kT, lT]; ev', out, rfl, hout'⟩
  sv := (covRel X).sv
  tot := ⟨pairT fstT fstT, by
    rintro p a ⟨k, rfl, _⟩
    exact ⟨_, p.1.1, by ev', p.1.2, rfl, p.2⟩⟩

/-- The inverse relation chooses a point with an existence witness. -/
def canonicalBackward (X : RObj) : FRel X (canonical X).toRObj where
  F x p c := (covRel X).F p x c
  strict := by
    obtain ⟨s, hs⟩ := (canonicalForward X).strict
    refine ⟨pairT (compT sndT s) (compT fstT s), ?_⟩
    intro x p c hc
    obtain ⟨a, b, hab, ha, hb⟩ := hs p x c hc
    exact ⟨b, a, by ev', hb, ha⟩
  rel := by
    obtain ⟨r, hr⟩ := (canonicalForward X).rel
    refine ⟨compT r (pairT (compT fstT sndT) (pairT fstT (compT sndT sndT))), ?_⟩
    intro x x' p p' a b c ha hb hc
    obtain ⟨d, hd, hd'⟩ := hr p p' x x' b a c hb ha hc
    exact ⟨d, by ev', hd'⟩
  sv := by
    obtain ⟨s, hs⟩ := X.sym
    obtain ⟨t, ht⟩ := X.trans
    refine ⟨pairT (compT fstT fstT) (pairT (compT fstT sndT)
      (compT t (pairT (compT sndT fstT) (compT s (compT sndT sndT))))), ?_⟩
    rintro x p p' c c' ⟨k, rfl, hk⟩ ⟨l, rfl, hl⟩
    obtain ⟨sl, hsl, hsl'⟩ := hs _ _ l hl
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ k sl hk hsl'
    exact ⟨_, by ev', out, rfl, hout'⟩
  tot := ⟨pairT idT idT, fun x a ha =>
    ⟨fork a a, ⟨(x, a), ha⟩, by ev', a, rfl, ha⟩⟩

theorem canonical_hom_inv (X : RObj) :
    (RObj.comp (canonicalBackward X) (canonicalForward X)).Equiv
      (idRel (canonical X).toRObj) := by
  obtain ⟨s, hs⟩ := X.sym
  obtain ⟨t, ht⟩ := X.trans
  constructor
  · refine ⟨pairT (compT fstT fstT) (pairT (compT fstT sndT)
      (compT t (pairT (compT sndT fstT) (compT s (compT sndT sndT))))), ?_⟩
    rintro p q c ⟨x, a, b, rfl, ⟨k, rfl, hk⟩, ⟨l, rfl, hl⟩⟩
    obtain ⟨sl, hsl, hsl'⟩ := hs _ _ l hl
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ k sl hk hsl'
    exact ⟨_, by ev', out, rfl, hout'⟩
  · refine ⟨pairT (pairT fstT (compT sndT sndT))
      (pairT (compT fstT sndT) (compT fstT sndT)), ?_⟩
    rintro p q c ⟨k, rfl, hk⟩
    exact ⟨_, by ev', q.1.1, _, _, rfl, ⟨k, rfl, hk⟩, ⟨q.1.2, rfl, q.2⟩⟩

theorem canonical_inv_hom (X : RObj) :
    (RObj.comp (canonicalForward X) (canonicalBackward X)).Equiv (idRel X) := by
  obtain ⟨s, hs⟩ := X.sym
  obtain ⟨t, ht⟩ := X.trans
  constructor
  · refine ⟨compT t (pairT (compT s (compT sndT fstT)) (compT sndT sndT)), ?_⟩
    rintro x y c ⟨p, a, b, rfl, ⟨k, rfl, hk⟩, ⟨l, rfl, hl⟩⟩
    obtain ⟨sk, hsk, hsk'⟩ := hs _ _ k hk
    obtain ⟨out, hout, hout'⟩ := ht _ _ _ sk l hsk' hl
    exact ⟨out, by ev', hout'⟩
  · obtain ⟨e, he⟩ := (idRel X).strict
    let aT := compT fstT e
    refine ⟨pairT (pairT aT aT) (pairT aT idT), ?_⟩
    intro x y c hc
    obtain ⟨a, b, hab, ha, _⟩ := he x y c hc
    exact ⟨_, by dsimp [aT]; ev', ⟨(x, a), ha⟩, _, _, rfl,
      ⟨a, rfl, ha⟩, ⟨c, rfl, hc⟩⟩

/-- Every realizability object is isomorphic to its explicit partitioned presentation. -/
def canonicalIso (X : RObj) : (canonical X).toRObj ≅ X where
  hom := Mor.of (canonicalForward X)
  inv := Mor.of (canonicalBackward X)
  hom_inv_id := Mor.sound (canonical_hom_inv X)
  inv_hom_id := Mor.sound (canonical_inv_hom X)

instance : interpretation.EssSurj where
  mem_essImage X := ⟨canonical X, ⟨canonicalIso X⟩⟩

instance : interpretation.IsEquivalence where

/-- The concrete partitioned-assembly presentation of the realizability category. -/
noncomputable def equivalence : PartitionedRelation ≌ RObj := interpretation.asEquivalence

/-- Enough projectives and the explicit presentation equivalence.
TODO: the abstract lex-to-exact universal property for partitioned assemblies. -/
theorem partitioned_presentation : EnoughProjectives RObj ∧
    Nonempty (PartitionedRelation ≌ RObj) :=
  ⟨inferInstance, ⟨equivalence⟩⟩

end PartitionedRelation
end TreeCalculus.Tree
