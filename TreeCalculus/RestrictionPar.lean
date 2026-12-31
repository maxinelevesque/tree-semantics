/-
# Categories of partial maps on a tree-shaped carrier

A generic construction of models of `TreeCalculus.Restriction`. A carrier has a
leaf, a stem and a fork, and a set `D` of elements on which the three
constructors are jointly bijective (`Carrier`); finite trees are one example
and `TreeCalculus.RestrictionNonstd` gives another. Objects are `1`, `D` and
binary products, an element of a product being a fork. A map `X ⇀ Y` is a
single-valued relation between elements of `X` and elements of `Y` admitted by a
tracking predicate (`Tracking`), which may admit all such relations or only
those computed by a tree. Restriction is the domain of definition. Equality of
maps is equality of graphs, that is Kleene equality.

On every such category, the first-order programs of `Tree.FO`, run over the
carrier (`RunC`, the same clauses as `Tree.Run`), have their run graphs as the
least solution of their recursion equations, whenever the tracking predicate
admits those graphs. So the iteration axiom holds, and the interpretation of a
well-formed program is its evaluation relation.

* `Carrier`, `Ob`, `Ob.Mem`, `Tracking`, `Tracking.all`, `PMap`
* **`PMap.ext`**                          maps are equal exactly when they are Kleene equal
* `le_iff`, `total_iff`                   the restriction order is inclusion of graphs
* `instRCat`, `instCart`, **`instTree`**  a cartesian restriction category with a tree object
* `caseRel`, `PMap.tcase`                 case analysis on the shape of the first component
* `RunC`, `RunC.det`, `RunC.D`            first-order programs over the carrier
* `rel_interp_of_run`, `run_of_rel_interp`   runs and the interpretation, both ways
* **`runSol_isLeastSol`**, `hasLeastSolutions`   the run graphs are the least solution
* **`IsLeastSol.rel_iff`**                adequacy: any least solution is the run graphs

Not proved here: anything about finite coproducts beyond those of the form
`D × X`, so these are not shown to be distributive restriction categories in
the full sense; and nothing about the categorical form of the iteration axiom.
-/
import TreeCalculus.Restriction

namespace TreeCalculus
namespace Restriction
namespace Par

open Tree RCat CartRCat TreeCat

/-- A carrier with a leaf, a stem and a fork, and a set `D` of "trees" on which
the three constructors are jointly bijective. `fk` also serves as the pairing
used to encode products, so it is injective everywhere. -/
structure Carrier where
  N : Type
  lf : N
  st : N → N
  fk : N → N → N
  D : N → Prop
  fk_inj : ∀ {a b a' b' : N}, fk a b = fk a' b' → a = a' ∧ b = b'
  lf_ne_fk : ∀ a b : N, lf ≠ fk a b
  D_lf : D lf
  D_st : ∀ {u : N}, D u → D (st u)
  D_fk : ∀ {u v : N}, D u → D v → D (fk u v)
  D_cases : ∀ {d : N}, D d → d = lf ∨ (∃ u, D u ∧ d = st u) ∨ (∃ u v, D u ∧ D v ∧ d = fk u v)
  st_inj : ∀ {u u' : N}, D u → D u' → st u = st u' → u = u'
  st_ne_lf : ∀ {u : N}, D u → st u ≠ lf
  st_ne_fk : ∀ {u : N} (a b : N), D u → st u ≠ fk a b

/-- Objects: `1`, the tree object, and binary products. -/
inductive Ob where
  | one : Ob
  | tree : Ob
  | prod : Ob → Ob → Ob

variable {K : Carrier}

/-- The elements of an object: `1` is the leaf, products are forks. -/
def Ob.Mem (K : Carrier) : Ob → K.N → Prop
  | .one, t => t = K.lf
  | .tree, t => K.D t
  | .prod X Y, t => ∃ a b, t = K.fk a b ∧ X.Mem K a ∧ Y.Mem K b

theorem Ob.mem_prod {X Y : Ob} {a b : K.N} :
    (Ob.prod X Y).Mem K (K.fk a b) ↔ X.Mem K a ∧ Y.Mem K b := by
  constructor
  · rintro ⟨a', b', e, ha, hb⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, rfl, ha, hb⟩

/-- Case analysis on the first component of a pair `(d, x)`, with the
environment conventions of `Tree.Run`. -/
def caseRel (K : Carrier) (b0 b1 b2 : K.N → K.N → Prop) (p r : K.N) : Prop :=
  ∃ d x, p = K.fk d x ∧
    ((d = K.lf ∧ b0 x r)
      ∨ (∃ u, K.D u ∧ d = K.st u ∧ b1 (K.fk u x) r)
      ∨ (∃ u v, K.D u ∧ K.D v ∧ d = K.fk u v ∧ b2 (K.fk v (K.fk u x)) r))

theorem caseRel_lf {b0 b1 b2 : K.N → K.N → Prop} {x r : K.N} :
    caseRel K b0 b1 b2 (K.fk K.lf x) r ↔ b0 x r := by
  constructor
  · rintro ⟨d, y, e, h⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    rcases h with ⟨_, h⟩ | ⟨u, hu, e', _⟩ | ⟨u, v, _, _, e', _⟩
    · exact h
    · exact absurd e'.symm (K.st_ne_lf hu)
    · exact absurd e' (K.lf_ne_fk u v)
  · intro h
    exact ⟨_, _, rfl, .inl ⟨rfl, h⟩⟩

theorem caseRel_st {b0 b1 b2 : K.N → K.N → Prop} {u x r : K.N} (hu : K.D u) :
    caseRel K b0 b1 b2 (K.fk (K.st u) x) r ↔ b1 (K.fk u x) r := by
  constructor
  · rintro ⟨d, y, e, h⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    rcases h with ⟨e', _⟩ | ⟨u', hu', e', h⟩ | ⟨a, b, _, _, e', _⟩
    · exact absurd e' (K.st_ne_lf hu)
    · rw [K.st_inj hu hu' e']
      exact h
    · exact absurd e' (K.st_ne_fk a b hu)
  · intro h
    exact ⟨_, _, rfl, .inr (.inl ⟨u, hu, rfl, h⟩)⟩

theorem caseRel_fk {b0 b1 b2 : K.N → K.N → Prop} {u v x r : K.N} (hu : K.D u) (hv : K.D v) :
    caseRel K b0 b1 b2 (K.fk (K.fk u v) x) r ↔ b2 (K.fk v (K.fk u x)) r := by
  constructor
  · rintro ⟨d, y, e, h⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    rcases h with ⟨e', _⟩ | ⟨u', hu', e', _⟩ | ⟨a, b, _, _, e', h⟩
    · exact absurd e'.symm (K.lf_ne_fk u v)
    · exact absurd e'.symm (K.st_ne_fk u v hu')
    · obtain ⟨rfl, rfl⟩ := K.fk_inj e'
      exact h
  · intro h
    exact ⟨_, _, rfl, .inr (.inr ⟨u, v, hu, hv, rfl, h⟩)⟩

/-- Which partial maps count as maps of the category: a predicate on graphs,
closed under the operations of a cartesian restriction category with a tree
object. All partial maps, or the maps computed by a tree, for instance. -/
structure Tracking (K : Carrier) where
  Trk : Ob → (K.N → K.N → Prop) → Prop
  trk_id : ∀ X : Ob, Trk X fun a b => X.Mem K a ∧ b = a
  trk_comp : ∀ {X Y : Ob} {f g : K.N → K.N → Prop}, Trk X f → Trk Y g →
    (∀ a b, f a b → Y.Mem K b) → Trk X fun a c => ∃ b, f a b ∧ g b c
  trk_rst : ∀ {X : Ob} {f : K.N → K.N → Prop}, Trk X f →
    Trk X fun a b => X.Mem K a ∧ b = a ∧ ∃ c, f a c
  trk_bang : ∀ X : Ob, Trk X fun a b => X.Mem K a ∧ b = K.lf
  trk_fst : ∀ X Y : Ob, Trk (.prod X Y) fun p a => (Ob.prod X Y).Mem K p ∧ ∃ b, p = K.fk a b
  trk_snd : ∀ X Y : Ob, Trk (.prod X Y) fun p b => (Ob.prod X Y).Mem K p ∧ ∃ a, p = K.fk a b
  trk_pair : ∀ {Z : Ob} {f g : K.N → K.N → Prop}, Trk Z f → Trk Z g →
    Trk Z fun z p => ∃ a b, f z a ∧ g z b ∧ p = K.fk a b
  trk_lf : Trk .one fun a b => a = K.lf ∧ b = K.lf
  trk_st : Trk .tree fun a b => K.D a ∧ b = K.st a
  trk_fk : Trk (.prod .tree .tree) fun p c => (Ob.prod .tree .tree).Mem K p ∧ c = p
  trk_case : ∀ {X : Ob} {b0 b1 b2 : K.N → K.N → Prop}, Trk X b0 → Trk (.prod .tree X) b1 →
    Trk (.prod .tree (.prod .tree X)) b2 → Trk (.prod .tree X) (caseRel K b0 b1 b2)

/-- No condition: all partial maps. -/
def Tracking.all (K : Carrier) : Tracking K where
  Trk _ _ := True
  trk_id _ := trivial
  trk_comp _ _ _ := trivial
  trk_rst _ := trivial
  trk_bang _ := trivial
  trk_fst _ _ := trivial
  trk_snd _ _ := trivial
  trk_pair _ _ := trivial
  trk_lf := trivial
  trk_st := trivial
  trk_fk := trivial
  trk_case _ _ _ := trivial

/-- A partial map `X ⇀ Y`: a single-valued relation between elements of `X`
and elements of `Y`, admitted by the tracking predicate. -/
structure PMap (T : Tracking K) (X Y : Ob) where
  rel : K.N → K.N → Prop
  dom : ∀ {a b}, rel a b → X.Mem K a
  cod : ∀ {a b}, rel a b → Y.Mem K b
  fn : ∀ {a b b'}, rel a b → rel a b' → b = b'
  trk : T.Trk X rel

variable {T : Tracking K} {X Y Z : Ob}

/-- **Maps are equal exactly when they are Kleene equal**: defined at the same
arguments, with the same values. -/
theorem PMap.ext {f g : PMap T X Y} (h : ∀ a b, f.rel a b ↔ g.rel a b) : f = g := by
  obtain ⟨r, _, _, _, _⟩ := f
  obtain ⟨r', _, _, _, _⟩ := g
  have e : r = r' := funext fun a => funext fun b => propext (h a b)
  subst e
  rfl

theorem PMap.rel_congr {f g : PMap T X Y} (h : f = g) (a b : K.N) : f.rel a b ↔ g.rel a b := by
  rw [h]

def PMap.ide (X : Ob) : PMap T X X where
  rel a b := X.Mem K a ∧ b = a
  dom h := h.1
  cod h := by rw [h.2]; exact h.1
  fn h h' := h.2.trans h'.2.symm
  trk := T.trk_id X

def PMap.comp (f : PMap T X Y) (g : PMap T Y Z) : PMap T X Z where
  rel a c := ∃ b, f.rel a b ∧ g.rel b c
  dom := fun ⟨_, h, _⟩ => f.dom h
  cod := fun ⟨_, _, h⟩ => g.cod h
  fn := fun ⟨_, h1, h2⟩ ⟨_, h1', h2'⟩ => by
    rw [f.fn h1 h1'] at h2
    exact g.fn h2 h2'
  trk := T.trk_comp f.trk g.trk fun _ _ h => f.cod h

def PMap.rst (f : PMap T X Y) : PMap T X X where
  rel a b := X.Mem K a ∧ b = a ∧ ∃ c, f.rel a c
  dom h := h.1
  cod h := by rw [h.2.1]; exact h.1
  fn h h' := h.2.1.trans h'.2.1.symm
  trk := T.trk_rst f.trk

/-- The objects of the category of `T`-maps. -/
def Obj (_T : Tracking K) : Type := Ob

instance instRCat : RCat (Obj T) where
  Hom := PMap T
  ide := PMap.ide
  comp := PMap.comp
  rst := PMap.rst
  id_comp f := PMap.ext fun a c =>
    ⟨fun ⟨_, ⟨_, hb⟩, h⟩ => hb ▸ h, fun h => ⟨a, ⟨f.dom h, rfl⟩, h⟩⟩
  comp_id f := PMap.ext fun a c =>
    ⟨fun ⟨_, h, ⟨_, hc⟩⟩ => hc ▸ h, fun h => ⟨c, h, ⟨f.cod h, rfl⟩⟩⟩
  assoc f g h := PMap.ext fun a d =>
    ⟨fun ⟨_, ⟨b, h1, h2⟩, h3⟩ => ⟨b, h1, _, h2, h3⟩,
     fun ⟨b, h1, ⟨_, h2, h3⟩⟩ => ⟨_, ⟨b, h1, h2⟩, h3⟩⟩
  r1 f := PMap.ext fun a c =>
    ⟨fun ⟨_, ⟨_, hb, _⟩, h⟩ => hb ▸ h, fun h => ⟨a, ⟨f.dom h, rfl, c, h⟩, h⟩⟩
  r2 f g := PMap.ext fun a c => by
    constructor
    · rintro ⟨b, ⟨hm, rfl, hf⟩, ⟨_, rfl, hg⟩⟩
      exact ⟨_, ⟨hm, rfl, hg⟩, ⟨hm, rfl, hf⟩⟩
    · rintro ⟨b, ⟨hm, rfl, hg⟩, ⟨_, rfl, hf⟩⟩
      exact ⟨_, ⟨hm, rfl, hf⟩, ⟨hm, rfl, hg⟩⟩
  r3 f g := PMap.ext fun a c => by
    constructor
    · rintro ⟨hm, rfl, _, ⟨_, ⟨_, rfl, hf⟩, hg⟩⟩
      exact ⟨_, ⟨hm, rfl, hf⟩, ⟨hm, rfl, _, hg⟩⟩
    · rintro ⟨_, ⟨hm, rfl, hf⟩, ⟨_, rfl, _, hg⟩⟩
      exact ⟨hm, rfl, _, ⟨_, ⟨hm, rfl, hf⟩, hg⟩⟩
  r4 f g := PMap.ext fun a c => by
    constructor
    · rintro ⟨b, hf, ⟨_, rfl, d, hg⟩⟩
      exact ⟨_, ⟨f.dom hf, rfl, d, ⟨_, hf, hg⟩⟩, hf⟩
    · rintro ⟨_, ⟨hm, rfl, d, ⟨b, hf, hg⟩⟩, hf'⟩
      rw [f.fn hf hf'] at hg
      exact ⟨c, hf', ⟨f.cod hf', rfl, d, hg⟩⟩

@[simp] theorem rel_comp (f : PMap T X Y) (g : PMap T Y Z) (a c : K.N) :
    (RCat.comp (C := Obj T) f g).rel a c ↔ ∃ b, f.rel a b ∧ g.rel b c := Iff.rfl

@[simp] theorem rel_ide (a b : K.N) :
    (RCat.ide (C := Obj T) X).rel a b ↔ X.Mem K a ∧ b = a := Iff.rfl

@[simp] theorem rel_rst (f : PMap T X Y) (a b : K.N) :
    (RCat.rst (C := Obj T) f).rel a b ↔ X.Mem K a ∧ b = a ∧ ∃ c, f.rel a c := Iff.rfl

/-- The restriction order is inclusion of graphs. -/
theorem le_iff {f g : PMap T X Y} : Le (C := Obj T) f g ↔ ∀ a b, f.rel a b → g.rel a b := by
  constructor
  · intro h a b hf
    have := (PMap.rel_congr h a b).mpr hf
    obtain ⟨_, ⟨_, rfl, _⟩, hg⟩ := this
    exact hg
  · intro h
    refine PMap.ext fun a b => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, rfl, c, hc⟩, hg⟩
      rw [g.fn hg (h _ _ hc)]
      exact hc
    · intro hf
      exact ⟨a, ⟨f.dom hf, rfl, b, hf⟩, h _ _ hf⟩

/-- A map is total exactly when it is defined on every element of its domain. -/
theorem total_iff {f : PMap T X Y} : Total (C := Obj T) f ↔ ∀ a, X.Mem K a → ∃ b, f.rel a b := by
  constructor
  · intro h a ha
    have := (PMap.rel_congr h a a).mpr ⟨ha, rfl⟩
    exact this.2.2
  · intro h
    exact PMap.ext fun a b =>
      ⟨fun ⟨hm, hb, _⟩ => ⟨hm, hb⟩, fun ⟨hm, hb⟩ => ⟨hm, hb, h a hm⟩⟩

/-! ### Products and the terminal object -/

def PMap.bang (X : Ob) : PMap T X .one where
  rel a b := X.Mem K a ∧ b = K.lf
  dom h := h.1
  cod h := h.2
  fn h h' := h.2.trans h'.2.symm
  trk := T.trk_bang X

def PMap.fst (X Y : Ob) : PMap T (.prod X Y) X where
  rel p a := (Ob.prod X Y).Mem K p ∧ ∃ b, p = K.fk a b
  dom h := h.1
  cod := fun ⟨⟨a', b', e, ha, _⟩, b, e'⟩ => by
    obtain ⟨rfl, _⟩ := K.fk_inj (e.symm.trans e')
    exact ha
  fn := fun ⟨_, _, e⟩ ⟨_, _, e'⟩ => (K.fk_inj (e.symm.trans e')).1
  trk := T.trk_fst X Y

def PMap.snd (X Y : Ob) : PMap T (.prod X Y) Y where
  rel p b := (Ob.prod X Y).Mem K p ∧ ∃ a, p = K.fk a b
  dom h := h.1
  cod := fun ⟨⟨a', b', e, _, hb⟩, a, e'⟩ => by
    obtain ⟨_, rfl⟩ := K.fk_inj (e.symm.trans e')
    exact hb
  fn := fun ⟨_, _, e⟩ ⟨_, _, e'⟩ => (K.fk_inj (e.symm.trans e')).2
  trk := T.trk_snd X Y

def PMap.pair (f : PMap T Z X) (g : PMap T Z Y) : PMap T Z (.prod X Y) where
  rel z p := ∃ a b, f.rel z a ∧ g.rel z b ∧ p = K.fk a b
  dom := fun ⟨_, _, h, _, _⟩ => f.dom h
  cod := fun ⟨_, _, h1, h2, e⟩ => ⟨_, _, e, f.cod h1, g.cod h2⟩
  fn := fun ⟨_, _, h1, h2, e⟩ ⟨_, _, h1', h2', e'⟩ => by
    rw [e, e', f.fn h1 h1', g.fn h2 h2']
  trk := T.trk_pair f.trk g.trk

instance instCart : CartRCat (Obj T) where
  one := Ob.one
  bang := PMap.bang
  bang_total X := total_iff.mpr fun a ha => ⟨K.lf, ha, rfl⟩
  bang_uniq f := PMap.ext fun a b => by
    constructor
    · intro h
      exact ⟨a, ⟨f.dom h, rfl, b, h⟩, f.dom h, f.cod h⟩
    · rintro ⟨_, ⟨_, rfl, c, hc⟩, _, rfl⟩
      have : c = K.lf := f.cod hc
      rw [← this]
      exact hc
  prod := Ob.prod
  fst := PMap.fst _ _
  snd := PMap.snd _ _
  fst_total := total_iff.mpr fun _ ⟨a, b, e, ha, hb⟩ => ⟨a, ⟨_, _, e, ha, hb⟩, b, e⟩
  snd_total := total_iff.mpr fun _ ⟨a, b, e, ha, hb⟩ => ⟨b, ⟨_, _, e, ha, hb⟩, a, e⟩
  pair := PMap.pair
  pair_fst f g := PMap.ext fun z a => by
    constructor
    · rintro ⟨_, ⟨a', b, h1, h2, rfl⟩, _, b', e⟩
      obtain ⟨rfl, rfl⟩ := K.fk_inj e
      exact ⟨z, ⟨g.dom h2, rfl, b, h2⟩, h1⟩
    · rintro ⟨_, ⟨_, rfl, b, h2⟩, h1⟩
      exact ⟨_, ⟨a, b, h1, h2, rfl⟩, ⟨_, _, rfl, f.cod h1, g.cod h2⟩, b, rfl⟩
  pair_snd f g := PMap.ext fun z b => by
    constructor
    · rintro ⟨_, ⟨a, b', h1, h2, rfl⟩, _, a', e⟩
      obtain ⟨rfl, rfl⟩ := K.fk_inj e
      exact ⟨z, ⟨f.dom h1, rfl, a, h1⟩, h2⟩
    · rintro ⟨_, ⟨_, rfl, a, h1⟩, h2⟩
      exact ⟨_, ⟨a, b, h1, h2, rfl⟩, ⟨_, _, rfl, f.cod h1, g.cod h2⟩, a, rfl⟩
  pair_uniq f g h h1 h2 := PMap.ext fun z p => by
    constructor
    · intro hp
      obtain ⟨a, b, rfl, ha, hb⟩ := h.cod hp
      have e1 := (PMap.rel_congr h1 z a).mp ⟨_, hp, ⟨_, _, rfl, ha, hb⟩, b, rfl⟩
      have e2 := (PMap.rel_congr h2 z b).mp ⟨_, hp, ⟨_, _, rfl, ha, hb⟩, a, rfl⟩
      obtain ⟨_, ⟨_, rfl, _⟩, hf⟩ := e1
      obtain ⟨_, ⟨_, rfl, _⟩, hg⟩ := e2
      exact ⟨a, b, hf, hg, rfl⟩
    · rintro ⟨a, b, hf, hg, rfl⟩
      have e1 := (PMap.rel_congr h1 z a).mpr ⟨z, ⟨f.dom hf, rfl, b, hg⟩, hf⟩
      obtain ⟨q, hq, _, b', rfl⟩ := e1
      have e2 := (PMap.rel_congr h2 z b').mp ⟨_, hq, (h.cod hq), a, rfl⟩
      obtain ⟨_, ⟨_, rfl, _⟩, hg'⟩ := e2
      rw [g.fn hg hg']
      exact hq

@[simp] theorem rel_pair (f : PMap T Z X) (g : PMap T Z Y) (z p : K.N) :
    (CartRCat.pair (C := Obj T) f g).rel z p ↔ ∃ a b, f.rel z a ∧ g.rel z b ∧ p = K.fk a b :=
  Iff.rfl

@[simp] theorem rel_bang (a b : K.N) :
    (CartRCat.bang (C := Obj T) X).rel a b ↔ X.Mem K a ∧ b = K.lf := Iff.rfl

theorem rel_fst {a b c : K.N} :
    (CartRCat.fst (C := Obj T) (X := X) (Y := Y)).rel (K.fk a b) c ↔
      X.Mem K a ∧ Y.Mem K b ∧ c = a := by
  constructor
  · rintro ⟨hm, b', e⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    exact ⟨(Ob.mem_prod.mp hm).1, (Ob.mem_prod.mp hm).2, rfl⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨Ob.mem_prod.mpr ⟨ha, hb⟩, b, rfl⟩

theorem rel_snd {a b c : K.N} :
    (CartRCat.snd (C := Obj T) (X := X) (Y := Y)).rel (K.fk a b) c ↔
      X.Mem K a ∧ Y.Mem K b ∧ c = b := by
  constructor
  · rintro ⟨hm, a', e⟩
    obtain ⟨rfl, rfl⟩ := K.fk_inj e
    exact ⟨(Ob.mem_prod.mp hm).1, (Ob.mem_prod.mp hm).2, rfl⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨Ob.mem_prod.mpr ⟨ha, hb⟩, a, rfl⟩

/-! ### The tree object -/

def PMap.lf : PMap T .one .tree where
  rel a b := a = K.lf ∧ b = K.lf
  dom h := h.1
  cod h := by rw [h.2]; exact K.D_lf
  fn h h' := h.2.trans h'.2.symm
  trk := T.trk_lf

def PMap.st : PMap T .tree .tree where
  rel a b := K.D a ∧ b = K.st a
  dom h := h.1
  cod h := by rw [h.2]; exact K.D_st h.1
  fn h h' := h.2.trans h'.2.symm
  trk := T.trk_st

def PMap.fk : PMap T (.prod .tree .tree) .tree where
  rel p c := (Ob.prod .tree .tree).Mem K p ∧ c = p
  dom h := h.1
  cod := fun ⟨⟨_, _, e, hu, hv⟩, hc⟩ => by rw [hc, e]; exact K.D_fk hu hv
  fn h h' := h.2.trans h'.2.symm
  trk := T.trk_fk

theorem caseRel_dom {X Y : Ob} {b0 : PMap T X Y} {b1 : PMap T (.prod .tree X) Y}
    {b2 : PMap T (.prod .tree (.prod .tree X)) Y} {p r : K.N}
    (h : caseRel K b0.rel b1.rel b2.rel p r) : (Ob.prod .tree X).Mem K p := by
  obtain ⟨d, x, rfl, h⟩ := h
  rcases h with ⟨rfl, h⟩ | ⟨u, hu, rfl, h⟩ | ⟨u, v, hu, hv, rfl, h⟩
  · exact Ob.mem_prod.mpr ⟨K.D_lf, b0.dom h⟩
  · exact Ob.mem_prod.mpr ⟨K.D_st hu, (Ob.mem_prod.mp (b1.dom h)).2⟩
  · have := (Ob.mem_prod.mp (Ob.mem_prod.mp (b2.dom h)).2).2
    exact Ob.mem_prod.mpr ⟨K.D_fk hu hv, this⟩

/-- Case analysis on an element of `D × X` by the shape of its first component. -/
theorem caseRel_split {X : Ob} {P : K.N → Prop} {p : K.N} (hp : (Ob.prod .tree X).Mem K p)
    (h0 : ∀ x, X.Mem K x → P (K.fk K.lf x))
    (h1 : ∀ u x, K.D u → X.Mem K x → P (K.fk (K.st u) x))
    (h2 : ∀ u v x, K.D u → K.D v → X.Mem K x → P (K.fk (K.fk u v) x)) : P p := by
  obtain ⟨d, x, rfl, hd, hx⟩ := hp
  rcases K.D_cases hd with rfl | ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
  · exact h0 x hx
  · exact h1 u x hu hx
  · exact h2 u v x hu hv hx

def PMap.tcase {X Y : Ob} (b0 : PMap T X Y) (b1 : PMap T (.prod .tree X) Y)
    (b2 : PMap T (.prod .tree (.prod .tree X)) Y) : PMap T (.prod .tree X) Y where
  rel := caseRel K b0.rel b1.rel b2.rel
  dom h := caseRel_dom h
  cod := fun ⟨_, _, _, h⟩ => by
    rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, h⟩
    · exact b0.cod h
    · exact b1.cod h
    · exact b2.cod h
  fn {p r r'} h h' := by
    have hp := caseRel_dom h
    revert h h'
    refine caseRel_split (P := fun p => caseRel K b0.rel b1.rel b2.rel p r →
      caseRel K b0.rel b1.rel b2.rel p r' → r = r') hp ?_ ?_ ?_
    · intro x _ h h'
      exact b0.fn (caseRel_lf.mp h) (caseRel_lf.mp h')
    · intro u x hu _ h h'
      exact b1.fn ((caseRel_st hu).mp h) ((caseRel_st hu).mp h')
    · intro u v x hu hv _ h h'
      exact b2.fn ((caseRel_fk hu hv).mp h) ((caseRel_fk hu hv).mp h')
  trk := T.trk_case b0.trk b1.trk b2.trk

theorem rel_inj0 {X : Ob} {x p : K.N} :
    (CartRCat.pair (C := Obj T) (RCat.comp (C := Obj T) (CartRCat.bang (C := Obj T) X) PMap.lf) (RCat.ide (C := Obj T) X)).rel x p ↔
      X.Mem K x ∧ p = K.fk K.lf x := by
  constructor
  · rintro ⟨a, b, ⟨_, ⟨hx, rfl⟩, ⟨_, rfl⟩⟩, ⟨_, rfl⟩, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨_, _, ⟨_, ⟨hx, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨hx, rfl⟩, rfl⟩

theorem rel_inj1 {X : Ob} {p q : K.N} :
    (CartRCat.pair (C := Obj T) (RCat.comp (C := Obj T) (CartRCat.fst (C := Obj T) (X := Ob.tree) (Y := X)) PMap.st)
      (CartRCat.snd (C := Obj T))).rel p q ↔
      ∃ u x, K.D u ∧ X.Mem K x ∧ p = K.fk u x ∧ q = K.fk (K.st u) x := by
  constructor
  · rintro ⟨a, b, ⟨c, hc, _, rfl⟩, hb, rfl⟩
    obtain ⟨u, x, rfl, hu, hx⟩ := hc.1
    obtain ⟨_, _, rfl⟩ := rel_fst.mp hc
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hb
    exact ⟨_, _, hu, hx, rfl, rfl⟩
  · rintro ⟨u, x, hu, hx, rfl, rfl⟩
    exact ⟨_, _, ⟨u, rel_fst.mpr ⟨hu, hx, rfl⟩, hu, rfl⟩, rel_snd.mpr ⟨hu, hx, rfl⟩, rfl⟩

theorem rel_inj2 {X : Ob} {p q : K.N} :
    (CartRCat.pair (C := Obj T)
      (RCat.comp (C := Obj T) (CartRCat.pair (C := Obj T)
        (RCat.comp (C := Obj T) (CartRCat.snd (C := Obj T) (X := Ob.tree) (Y := Ob.prod .tree X))
          (CartRCat.fst (C := Obj T))) (CartRCat.fst (C := Obj T))) PMap.fk)
      (RCat.comp (C := Obj T) (CartRCat.snd (C := Obj T)) (CartRCat.snd (C := Obj T)))).rel p q ↔
      ∃ u v x, K.D u ∧ K.D v ∧ X.Mem K x ∧ p = K.fk v (K.fk u x) ∧
        q = K.fk (K.fk u v) x := by
  constructor
  · rintro ⟨a, b, ⟨c, ⟨a1, b1, ⟨w, hw, hw'⟩, h1, rfl⟩, _, rfl⟩, ⟨w', hs, hs'⟩, rfl⟩
    obtain ⟨v, y, rfl, hv, hy⟩ := hw.1
    obtain ⟨u, x, rfl, hu, hx⟩ := hy
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hw
    obtain ⟨_, _, rfl⟩ := rel_fst.mp hw'
    obtain ⟨_, _, rfl⟩ := rel_fst.mp h1
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hs
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hs'
    exact ⟨_, _, _, hu, hv, hx, rfl, rfl⟩
  · rintro ⟨u, v, x, hu, hv, hx, rfl, rfl⟩
    have hux : (Ob.prod .tree X).Mem K (K.fk u x) := Ob.mem_prod.mpr ⟨hu, hx⟩
    refine ⟨K.fk u v, x, ⟨K.fk u v, ⟨u, v, ⟨K.fk u x, rel_snd.mpr ⟨hv, hux, rfl⟩,
      rel_fst.mpr ⟨hu, hx, rfl⟩⟩, rel_fst.mpr ⟨hv, hux, rfl⟩, rfl⟩,
      Ob.mem_prod.mpr ⟨hu, hv⟩, rfl⟩, ⟨K.fk u x, rel_snd.mpr ⟨hv, hux, rfl⟩,
      rel_snd.mpr ⟨hu, hx, rfl⟩⟩, rfl⟩

instance instTree : TreeCat (Obj T) where
  D := Ob.tree
  lf := PMap.lf
  st := PMap.st
  fk := PMap.fk
  lf_total := total_iff.mpr fun a ha => ⟨K.lf, ha, rfl⟩
  st_total := total_iff.mpr fun a ha => ⟨K.st a, ha, rfl⟩
  fk_total := total_iff.mpr fun a ha => ⟨a, ha, rfl⟩
  tcase := PMap.tcase
  tcase_lf b0 b1 b2 := PMap.ext fun x r => by
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨_, rfl⟩ := rel_inj0.mp hp
      exact caseRel_lf.mp h
    · intro h
      exact ⟨_, rel_inj0.mpr ⟨b0.dom h, rfl⟩, caseRel_lf.mpr h⟩
  tcase_st b0 b1 b2 := PMap.ext fun p r => by
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨u, x, hu, _, rfl, rfl⟩ := rel_inj1.mp hq
      exact (caseRel_st hu).mp h
    · intro h
      obtain ⟨u, x, rfl, hu, hx⟩ := b1.dom h
      exact ⟨_, rel_inj1.mpr ⟨u, x, hu, hx, rfl, rfl⟩, (caseRel_st hu).mpr h⟩
  tcase_fk b0 b1 b2 := PMap.ext fun p r => by
    constructor
    · rintro ⟨q, hq, h⟩
      obtain ⟨u, v, x, hu, hv, _, rfl, rfl⟩ := rel_inj2.mp hq
      exact (caseRel_fk hu hv).mp h
    · intro h
      obtain ⟨v, y, rfl, hv, u, x, rfl, hu, hx⟩ := b2.dom h
      exact ⟨_, rel_inj2.mpr ⟨u, v, x, hu, hv, hx, rfl, rfl⟩, (caseRel_fk hu hv).mpr h⟩
  tcase_uniq {X Y} b0 b1 b2 h h0 h1 h2 := PMap.ext fun p r => by
    show h.rel p r ↔ caseRel K b0.rel b1.rel b2.rel p r
    by_cases hp : (Ob.prod .tree X).Mem K p
    · refine caseRel_split (P := fun p => h.rel p r ↔ caseRel K b0.rel b1.rel b2.rel p r) hp
        ?_ ?_ ?_
      · intro x hx
        rw [caseRel_lf, ← PMap.rel_congr h0]
        exact ⟨fun hh => ⟨_, rel_inj0.mpr ⟨hx, rfl⟩, hh⟩,
          fun ⟨q, hq, hh⟩ => by obtain ⟨_, rfl⟩ := rel_inj0.mp hq; exact hh⟩
      · intro u x hu hx
        rw [caseRel_st hu, ← PMap.rel_congr h1]
        exact ⟨fun hh => ⟨_, rel_inj1.mpr ⟨u, x, hu, hx, rfl, rfl⟩, hh⟩,
          fun ⟨q, hq, hh⟩ => by
            obtain ⟨u', x', hu', _, e, rfl⟩ := rel_inj1.mp hq
            obtain ⟨rfl, rfl⟩ := K.fk_inj e
            exact hh⟩
      · intro u v x hu hv hx
        rw [caseRel_fk hu hv, ← PMap.rel_congr h2]
        exact ⟨fun hh => ⟨_, rel_inj2.mpr ⟨u, v, x, hu, hv, hx, rfl, rfl⟩, hh⟩,
          fun ⟨q, hq, hh⟩ => by
            obtain ⟨u', v', x', _, _, _, e, rfl⟩ := rel_inj2.mp hq
            obtain ⟨rfl, e'⟩ := K.fk_inj e
            obtain ⟨rfl, rfl⟩ := K.fk_inj e'
            exact hh⟩
    · exact ⟨fun hh => absurd (h.dom hh) hp, fun hh => absurd (caseRel_dom hh) hp⟩

/-! ## First-order programs in a category of partial maps -/

/-- An environment as an element of `Env`. -/
def encE (K : Carrier) : List K.N → K.N
  | [] => K.lf
  | v :: vs => K.fk v (encE K vs)

/-- `Tree.Run`, over an arbitrary carrier. -/
inductive RunC (K : Carrier) (P : List FO) : List K.N → FO → K.N → Prop where
  | var {env i t} : env[i]? = some t → RunC K P env (.var i) t
  | leaf {env} : RunC K P env .leaf K.lf
  | stem {env e t} : RunC K P env e t → RunC K P env (.stem e) (K.st t)
  | fork {env e1 e2 t1 t2} : RunC K P env e1 t1 → RunC K P env e2 t2 →
      RunC K P env (.fork e1 e2) (K.fk t1 t2)
  | caseLeaf {env e e0 e1 e2 r} : RunC K P env e K.lf → RunC K P env e0 r →
      RunC K P env (.case e e0 e1 e2) r
  | caseStem {env e e0 e1 e2 u r} : RunC K P env e (K.st u) → K.D u →
      RunC K P (u :: env) e1 r → RunC K P env (.case e e0 e1 e2) r
  | caseFork {env e e0 e1 e2 u v r} : RunC K P env e (K.fk u v) → K.D u → K.D v →
      RunC K P (v :: u :: env) e2 r → RunC K P env (.case e e0 e1 e2) r
  | call {env f e a body r} : RunC K P env e a → P[f]? = some body → RunC K P [a] body r →
      RunC K P env (.call f e) r

theorem mem_one {a x : K.N} (ha : K.D a) (hx : x ∈ [a]) : K.D x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · cases hx

theorem mem_cons_D {u x : K.N} {env : List K.N} (hu : K.D u) (henv : ∀ x ∈ env, K.D x)
    (hx : x ∈ u :: env) : K.D x := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hu
  · exact henv x hx

/-- Values of runs are trees. -/
theorem RunC.D {P : List FO} {env : List K.N} {e : FO} {r : K.N} (h : RunC K P env e r)
    (henv : ∀ x ∈ env, K.D x) : K.D r := by
  induction h with
  | var hv => exact henv _ (List.mem_of_getElem? hv)
  | leaf => exact K.D_lf
  | stem _ ih => exact K.D_st (ih henv)
  | fork _ _ ih1 ih2 => exact K.D_fk (ih1 henv) (ih2 henv)
  | caseLeaf _ _ _ ih0 => exact ih0 henv
  | caseStem _ hu _ _ ih1 => exact ih1 fun x hx => mem_cons_D hu henv hx
  | caseFork _ hu hv _ _ ih2 =>
    exact ih2 fun x hx => mem_cons_D hv (fun y hy => mem_cons_D hu henv hy) hx
  | call _ _ _ ih ihb => exact ihb fun x hx => mem_one (ih henv) hx

/-- Runs are deterministic. -/
theorem RunC.det {P : List FO} {env : List K.N} {e : FO} {r r' : K.N}
    (h : RunC K P env e r) (h' : RunC K P env e r') : r = r' := by
  induction h generalizing r' with
  | var hv =>
    cases h' with
    | var hv' => exact Option.some.inj (hv.symm.trans hv')
  | leaf => cases h'; rfl
  | stem _ ih => cases h' with | stem h1 => rw [ih h1]
  | fork _ _ ih1 ih2 => cases h' with | fork h1 h2 => rw [ih1 h1, ih2 h2]
  | caseLeaf _ _ ih ih0 =>
    cases h' with
    | caseLeaf _ h0 => exact ih0 h0
    | caseStem hs hu _ => exact absurd (ih hs).symm (K.st_ne_lf hu)
    | caseFork hs _ _ _ => exact absurd (ih hs) (K.lf_ne_fk _ _)
  | caseStem _ hu _ ih ih1 =>
    cases h' with
    | caseLeaf hs _ => exact absurd (ih hs) (K.st_ne_lf hu)
    | caseStem hs hu' h1 =>
      cases K.st_inj hu hu' (ih hs)
      exact ih1 h1
    | caseFork hs _ _ _ => exact absurd (ih hs) (K.st_ne_fk _ _ hu)
  | caseFork _ hu hv _ ih ih2 =>
    cases h' with
    | caseLeaf hs _ => exact absurd (ih hs).symm (K.lf_ne_fk _ _)
    | caseStem hs hu' _ => exact absurd (ih hs).symm (K.st_ne_fk _ _ hu')
    | caseFork hs _ _ h2 =>
      obtain ⟨rfl, rfl⟩ := K.fk_inj (ih hs)
      exact ih2 h2
  | call _ hP _ ih ihb =>
    cases h' with
    | call ha hP' hb =>
      cases ih ha
      cases hP.symm.trans hP'
      exact ihb hb

theorem env_mem : ∀ env : List K.N, (∀ x ∈ env, K.D x) →
    (TreeCat.Env (C := Obj T) env.length).Mem K (encE K env)
  | [], _ => rfl
  | v :: vs, h => Ob.mem_prod.mpr ⟨h v (List.mem_cons_self ..),
      env_mem vs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem proj_of_get : ∀ (env : List K.N) (i : Nat) (t : K.N), (∀ x ∈ env, K.D x) →
    env[i]? = some t → (TreeCat.proj (C := Obj T) env.length i).rel (encE K env) t
  | [], _, _, _, h => by cases h
  | v :: vs, 0, t, henv, h => by
    cases h
    exact rel_fst.mpr ⟨henv v (List.mem_cons_self ..),
      env_mem (T := T) vs (fun x hx => henv x (List.mem_cons_of_mem _ hx)), rfl⟩
  | v :: vs, i + 1, t, henv, h => by
    have hvs : ∀ x ∈ vs, K.D x := fun x hx => henv x (List.mem_cons_of_mem _ hx)
    exact ⟨encE K vs, rel_snd.mpr ⟨henv v (List.mem_cons_self ..), env_mem (T := T) vs hvs, rfl⟩,
      proj_of_get vs i t hvs h⟩

theorem get_of_proj : ∀ (env : List K.N) (i : Nat) (t : K.N), i < env.length →
    (TreeCat.proj (C := Obj T) env.length i).rel (encE K env) t → env[i]? = some t
  | [], _, _, hi, _ => by cases hi
  | v :: vs, 0, t, _, h => by
    obtain ⟨_, _, rfl⟩ := rel_fst.mp h
    rfl
  | v :: vs, i + 1, t, hi, h => by
    obtain ⟨q, hq, h'⟩ := h
    obtain ⟨_, _, rfl⟩ := rel_snd.mp hq
    exact get_of_proj vs i t (Nat.lt_of_succ_lt_succ hi) h'

theorem rel_arg {a q : K.N} :
    (TreeCat.arg (C := Obj T)).rel a q ↔ K.D a ∧ q = encE K [a] := by
  constructor
  · rintro ⟨_, _, ⟨ha, rfl⟩, ⟨_, rfl⟩, rfl⟩
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨_, _, ⟨ha, rfl⟩, ⟨ha, rfl⟩, rfl⟩

/-- Every run is in the graph of the interpretation, for any family of maps
that contains the graphs of the function bodies. -/
theorem rel_interp_of_run {P : List FO} {φ : Nat → PMap T .tree .tree}
    (hcall : ∀ f body a r, P[f]? = some body → K.D a → RunC K P [a] body r →
      (TreeCat.interp (C := Obj T) φ body 1).rel (encE K [a]) r → (φ f).rel a r)
    {env : List K.N} {e : FO} {r : K.N} (h : RunC K P env e r) (henv : ∀ x ∈ env, K.D x) :
    (TreeCat.interp (C := Obj T) φ e env.length).rel (encE K env) r := by
  induction h with
  | var hv => exact proj_of_get _ _ _ henv hv
  | leaf => exact ⟨K.lf, ⟨env_mem _ henv, rfl⟩, rfl, rfl⟩
  | stem hr ih => exact ⟨_, ih henv, hr.D henv, rfl⟩
  | fork h1 h2 ih1 ih2 =>
    exact ⟨_, ⟨_, _, ih1 henv, ih2 henv, rfl⟩,
      Ob.mem_prod.mpr ⟨h1.D henv, h2.D henv⟩, rfl⟩
  | caseLeaf _ _ ih ih0 =>
    exact ⟨_, ⟨_, _, ih henv, ⟨env_mem _ henv, rfl⟩, rfl⟩, caseRel_lf.mpr (ih0 henv)⟩
  | caseStem _ hu _ ih ih1 =>
    exact ⟨_, ⟨_, _, ih henv, ⟨env_mem _ henv, rfl⟩, rfl⟩,
      (caseRel_st hu).mpr (ih1 fun x hx => mem_cons_D hu henv hx)⟩
  | caseFork _ hu hv _ ih ih2 =>
    exact ⟨_, ⟨_, _, ih henv, ⟨env_mem _ henv, rfl⟩, rfl⟩, (caseRel_fk hu hv).mpr
      (ih2 fun x hx => mem_cons_D hv (fun y hy => mem_cons_D hu henv hy) hx)⟩
  | call ha hP hb ih ihb =>
    have hD := ha.D henv
    exact ⟨_, ih henv, hcall _ _ _ _ hP hD hb (ihb fun x hx => mem_one hD hx)⟩

/-- The graph of a function of `P`, read off the runs. -/
def runRel (K : Carrier) (P : List FO) (f : Nat) (a r : K.N) : Prop :=
  K.D a ∧ ∃ body, P[f]? = some body ∧ RunC K P [a] body r

/-- The functions of `P` as maps of the category, given that their graphs are
admitted. -/
def runSol (P : List FO) (htrk : ∀ f, T.Trk .tree (runRel K P f)) (f : Nat) :
    PMap T .tree .tree where
  rel := runRel K P f
  dom h := h.1
  cod := fun ⟨ha, _, _, h⟩ => h.D fun _ hx => mem_one ha hx
  fn := fun ⟨_, _, hb, h⟩ ⟨_, _, hb', h'⟩ => by
    cases hb.symm.trans hb'
    exact h.det h'
  trk := htrk f

/-- Conversely, on well-scoped expressions the interpretation through the
run graphs contains only runs. -/
theorem run_of_rel_interp {P : List FO} (htrk : ∀ f, T.Trk .tree (runRel K P f)) :
    ∀ (e : FO) (env : List K.N) (r : K.N), WFE P.length e env.length → (∀ x ∈ env, K.D x) →
      (TreeCat.interp (C := Obj T) (runSol P htrk) e env.length).rel (encE K env) r →
      RunC K P env e r
  | .var i, env, r, hwf, _, h => .var (get_of_proj _ _ _ hwf h)
  | .leaf, env, r, _, _, h => by
    obtain ⟨_, ⟨_, rfl⟩, _, rfl⟩ := h
    exact .leaf
  | .stem e, env, r, hwf, henv, h => by
    obtain ⟨t, ht, _, rfl⟩ := h
    exact .stem (run_of_rel_interp htrk e env t hwf henv ht)
  | .fork a b, env, r, hwf, henv, h => by
    obtain ⟨_, ⟨x, y, hx, hy, rfl⟩, _, rfl⟩ := h
    exact .fork (run_of_rel_interp htrk a env x hwf.1 henv hx)
      (run_of_rel_interp htrk b env y hwf.2 henv hy)
  | .case e e0 e1 e2, env, r, hwf, henv, h => by
    obtain ⟨_, ⟨d, _, hd, ⟨_, rfl⟩, rfl⟩, hc⟩ := h
    have hrun := run_of_rel_interp htrk e env d hwf.1 henv hd
    have hD : K.D d := hrun.D henv
    rcases K.D_cases hD with rfl | ⟨u, hu, rfl⟩ | ⟨u, v, hu, hv, rfl⟩
    · exact .caseLeaf hrun (run_of_rel_interp htrk e0 env r hwf.2.1 henv (caseRel_lf.mp hc))
    · exact .caseStem hrun hu (run_of_rel_interp htrk e1 (u :: env) r hwf.2.2.1
        (fun x hx => mem_cons_D hu henv hx) ((caseRel_st hu).mp hc))
    · exact .caseFork hrun hu hv (run_of_rel_interp htrk e2 (v :: u :: env) r hwf.2.2.2
        (fun x hx => mem_cons_D hv (fun y hy => mem_cons_D hu henv hy) hx)
        ((caseRel_fk hu hv).mp hc))
  | .call f e, env, r, hwf, henv, h => by
    obtain ⟨a, ha, _, body, hb, hrun⟩ := h
    exact .call (run_of_rel_interp htrk e env a hwf.2 henv ha) hb hrun

theorem runSol_isSol {P : List FO} (hP : WFP P) (htrk : ∀ f, T.Trk .tree (runRel K P f)) :
    TreeCat.IsSol (C := Obj T) P (runSol P htrk) := by
  intro f body hb
  refine PMap.ext fun a r => ⟨?_, ?_⟩
  · rintro ⟨ha, body', hb', hrun⟩
    cases hb.symm.trans hb'
    exact ⟨_, rel_arg.mpr ⟨ha, rfl⟩,
      rel_interp_of_run (φ := runSol P htrk)
        (fun f body a r hP hD hrun _ => ⟨hD, body, hP, hrun⟩) hrun
        fun _ hx => mem_one ha hx⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨ha, rfl⟩ := rel_arg.mp hq
    exact ⟨ha, body, hb,
      run_of_rel_interp htrk body [a] r (hP f body hb) (fun _ hx => mem_one ha hx) h⟩

/-- **Existence of least solutions.** In a category of partial maps whose
admitted maps include the run graphs, the run graphs of a well-formed program are
the least solution of its equations. -/
theorem runSol_isLeastSol {P : List FO} (hP : WFP P) (htrk : ∀ f, T.Trk .tree (runRel K P f)) :
    TreeCat.IsLeastSol (C := Obj T) P (runSol P htrk) := by
  refine ⟨runSol_isSol hP htrk, fun ψ hψ f => le_iff.mpr ?_⟩
  rintro a r ⟨ha, body, hb, hrun⟩
  have hcall : ∀ f body a r, P[f]? = some body → K.D a → RunC K P [a] body r →
      (TreeCat.interp (C := Obj T) ψ body 1).rel (encE K [a]) r → (ψ f).rel a r := by
    intro f body a r hP hD _ hi
    rw [PMap.rel_congr (hψ f body hP)]
    exact ⟨_, rel_arg.mpr ⟨hD, rfl⟩, hi⟩
  exact hcall f body a r hb ha hrun (rel_interp_of_run hcall hrun fun _ hx => mem_one ha hx)

theorem hasLeastSolutions (htrk : ∀ P : List FO, WFP P → ∀ f, T.Trk .tree (runRel K P f)) :
    TreeCat.HasLeastSolutions (Obj T) :=
  fun P hP => ⟨runSol P (htrk P hP), runSol_isLeastSol hP (htrk P hP)⟩

/-- **Adequacy.** The least solution of a well-formed program has the run graphs
as its graphs. -/
theorem IsLeastSol.rel_iff {P : List FO} (hP : WFP P) (htrk : ∀ f, T.Trk .tree (runRel K P f))
    {φ : Nat → PMap T .tree .tree} (hφ : TreeCat.IsLeastSol (C := Obj T) P φ) (f : Nat)
    (a r : K.N) : (φ f).rel a r ↔ runRel K P f a r := by
  rw [TreeCat.IsLeastSol.unique hφ (runSol_isLeastSol hP htrk)]
  rfl

end Par
end Restriction
end TreeCalculus
