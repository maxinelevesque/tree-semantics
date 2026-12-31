/-
Typed effective descent for unary equational presentations.

The carrier is a type, rather than the ambient raw universe of `Gat.Model`.
An overlap isomorphism therefore never constrains ill-typed raw entries.
The signature and equation lists may be finite; no finiteness or inhabitedness
assumption is needed for the descent construction itself. Carrier universes
may differ. Equations are words in unary operations, universally quantified
over one variable. The actual GAT embedding is in `GatDescent15Gat`.

Not proved here: dependent sorts, arbitrary operation arities, arbitrary spans
of GAT presentations, classifying topoi, or preservation of negation. No
execution, certificate-size, allocation, live-space or runtime bound is
asserted by these semantic constructions.
-/
import TreeCalculus.GatMigHom

namespace TreeCalculus.Gat

universe u v w z a b c

/-- A typed unary algebra. Laws are proved separately, not stored here. -/
structure r15DescAlg (O : Type u) (X : Type v) where
  op : O → X → X

def r15DescRestrict {O : Type u} {P : Type a} {X : Type v}
    (f : P → O) (A : r15DescAlg O X) : r15DescAlg P X := ⟨fun p => A.op (f p)⟩

def r15DescEval {O : Type u} {X : Type v} (A : r15DescAlg O X) : List O → X → X
  | [], x => x
  | o :: os, x => A.op o (r15DescEval A os x)

def r15DescHolds {O : Type u} {X : Type v} (A : r15DescAlg O X)
    (E : List (List O × List O)) : Prop :=
  ∀ e ∈ E, ∀ x, r15DescEval A e.1 x = r15DescEval A e.2 x

def r15DescMapEq {O : Type u} {P : Type a} (f : O → P)
    (e : List O × List O) : List P × List P := (e.1.map f, e.2.map f)

theorem r15DescEval_restrict {O : Type u} {P : Type a} {X : Type v}
    (f : P → O) (A : r15DescAlg O X) (os : List P) (x : X) :
    r15DescEval (r15DescRestrict f A) os x = r15DescEval A (os.map f) x := by
  induction os with
  | nil => rfl
  | cons o os ih => exact congrArg (A.op (f o)) ih

/-- Satisfaction commutes with signature migration, including non-injective maps. -/
theorem r15DescHolds_restrict {O : Type u} {P : Type a} {X : Type v}
    (f : P → O) (A : r15DescAlg O X) (E : List (List P × List P)) :
    r15DescHolds (r15DescRestrict f A) E ↔
      r15DescHolds A (E.map (r15DescMapEq f)) := by
  constructor
  · intro h e he x
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
    simpa only [r15DescMapEq, ← r15DescEval_restrict] using h d hd x
  · intro h e he x
    have hx := h (r15DescMapEq f e) (List.mem_map.2 ⟨e, he, rfl⟩) x
    simpa only [r15DescMapEq, ← r15DescEval_restrict] using hx

structure r15DescHom {O : Type u} {X : Type v} {Y : Type w}
    (A : r15DescAlg O X) (B : r15DescAlg O Y) where
  toFun : X → Y
  map_op : ∀ o x, toFun (A.op o x) = B.op o (toFun x)

structure r15DescIso {O : Type u} {X : Type v} {Y : Type w}
    (A : r15DescAlg O X) (B : r15DescAlg O Y) extends r15DescHom A B where
  invFun : Y → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

theorem r15DescHom_eval {O : Type u} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (h : r15DescHom A B)
    (os : List O) (x : X) :
    h.toFun (r15DescEval A os x) = r15DescEval B os (h.toFun x) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [r15DescEval, h.map_op, ih]

theorem r15DescIso_injective {O : Type u} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (e : r15DescIso A B)
    {x y : X} (h : e.toFun x = e.toFun y) : x = y := by
  have := congrArg e.invFun h
  simpa only [e.left_inv] using this

theorem r15DescIso_inv_op {O : Type u} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (e : r15DescIso A B) (o : O) (y : Y) :
    e.invFun (B.op o y) = A.op o (e.invFun y) := by
  apply r15DescIso_injective e
  rw [e.right_inv, e.map_op, e.right_inv]

def r15DescIso_symm {O : Type u} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (e : r15DescIso A B) : r15DescIso B A where
  toFun := e.invFun
  map_op := r15DescIso_inv_op e
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

def r15DescIso_refl {O : Type u} {X : Type v} (A : r15DescAlg O X) : r15DescIso A A where
  toFun := id
  invFun := id
  map_op := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def r15DescIso_comp {O : Type u} {X : Type v} {Y : Type w} {Z : Type z}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} {C : r15DescAlg O Z}
    (e : r15DescIso A B) (f : r15DescIso B C) : r15DescIso A C where
  toFun := fun x => f.toFun (e.toFun x)
  invFun := fun z => e.invFun (f.invFun z)
  map_op := by intro o x; rw [e.map_op, f.map_op]
  left_inv := by intro x; rw [f.left_inv, e.left_inv]
  right_inv := by intro z; rw [e.right_inv, f.right_inv]

theorem r15DescIso_holds {O : Type u} {X : Type v} {Y : Type w}
    {A : r15DescAlg O X} {B : r15DescAlg O Y} (e : r15DescIso A B)
    (E : List (List O × List O)) : r15DescHolds A E ↔ r15DescHolds B E := by
  have forward : ∀ {C : r15DescAlg O X} {D : r15DescAlg O Y},
      r15DescIso C D → r15DescHolds C E → r15DescHolds D E := by
    intro C D i h q hq y
    have hx := congrArg i.toFun (h q hq (i.invFun y))
    simpa only [r15DescHom_eval, i.right_inv] using hx
  constructor
  · exact forward e
  · intro h q hq x
    apply r15DescIso_injective e
    rw [r15DescHom_eval, r15DescHom_eval]
    exact h q hq (e.toFun x)

/-- Inclusions of the left and right charts into the glued signature. -/
def r15DescLeft {O : Type u} {L : Type a} {R : Type b} : Sum O L → Sum O (Sum L R)
  | .inl o => .inl o
  | .inr l => .inr (.inl l)

def r15DescRight {O : Type u} {L : Type a} {R : Type b} : Sum O R → Sum O (Sum L R)
  | .inl o => .inl o
  | .inr r => .inr (.inr r)

/-- The carrier is the left carrier; right operations are transported. -/
def r15DescGlue {O : Type u} {L : Type a} {R : Type b} {X : Type v} {Y : Type w}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    r15DescAlg (Sum O (Sum L R)) X where
  op
    | .inl o => A.op (.inl o)
    | .inr (.inl l) => A.op (.inr l)
    | .inr (.inr r) => fun x => e.invFun (B.op (.inr r) (e.toFun x))

theorem r15DescGlue_left {O : Type u} {L : Type a} {R : Type b} {X : Type v} {Y : Type w}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    r15DescRestrict r15DescLeft (r15DescGlue A B e) = A := by
  cases A with
  | mk op =>
    apply congrArg r15DescAlg.mk
    funext o x
    cases o <;> rfl

/-- Descent map from the right chart into the glued carrier. -/
def r15DescGlue_right {O : Type u} {L : Type a} {R : Type b} {X : Type v} {Y : Type w}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B)) :
    r15DescIso B (r15DescRestrict r15DescRight (r15DescGlue A B e)) where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_op := by
    intro o y
    cases o with
    | inl o => exact r15DescIso_inv_op e o y
    | inr r =>
      change e.invFun (B.op (.inr r) y) =
        e.invFun (B.op (.inr r) (e.toFun (e.invFun y)))
      rw [e.right_inv]

/-- Both sets of local equations hold in the constructed model. -/
theorem r15DescGlue_equations {O : Type u} {L : Type a} {R : Type b}
    {X : Type v} {Y : Type w}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (E : List (List (Sum O L) × List (Sum O L)))
    (F : List (List (Sum O R) × List (Sum O R)))
    (hA : r15DescHolds A E) (hB : r15DescHolds B F) :
    r15DescHolds (r15DescGlue A B e)
      (E.map (r15DescMapEq r15DescLeft) ++ F.map (r15DescMapEq r15DescRight)) := by
  have hl : r15DescHolds (r15DescGlue A B e) (E.map (r15DescMapEq r15DescLeft)) := by
    apply (r15DescHolds_restrict _ _ _).1
    rw [r15DescGlue_left]
    exact hA
  have hr : r15DescHolds (r15DescGlue A B e) (F.map (r15DescMapEq r15DescRight)) :=
    (r15DescHolds_restrict _ _ _).1 ((r15DescIso_holds (r15DescGlue_right A B e) F).1 hB)
  intro q hq x
  rcases List.mem_append.1 hq with hq | hq
  · exact hl q hq x
  · exact hr q hq x

/-- An arbitrary compatible pair of chart maps glues to a homomorphism. -/
def r15DescGlue_hom {O : Type u} {L : Type a} {R : Type b}
    {X : Type v} {Y : Type w} {X' : Type z} {Y' : Type c}
    {A : r15DescAlg (Sum O L) X} {B : r15DescAlg (Sum O R) Y}
    {A' : r15DescAlg (Sum O L) X'} {B' : r15DescAlg (Sum O R) Y'}
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (e' : r15DescIso (r15DescRestrict Sum.inl A') (r15DescRestrict Sum.inl B'))
    (f : r15DescHom A A') (g : r15DescHom B B')
    (comm : ∀ x, e'.toFun (f.toFun x) = g.toFun (e.toFun x)) :
    r15DescHom (r15DescGlue A B e) (r15DescGlue A' B' e') where
  toFun := f.toFun
  map_op := by
    have hi : ∀ y, f.toFun (e.invFun y) = e'.invFun (g.toFun y) := by
      intro y
      have h := congrArg e'.invFun (comm (e.invFun y))
      simpa only [e'.left_inv, e.right_inv] using h
    intro o x
    cases o with
    | inl o => exact f.map_op (.inl o) x
    | inr o => cases o with
      | inl l => exact f.map_op (.inr l) x
      | inr r =>
        change f.toFun (e.invFun (B.op (.inr r) (e.toFun x))) =
          e'.invFun (B'.op (.inr r) (e'.toFun (f.toFun x)))
        rw [hi, g.map_op, comm]

/-- Local maps determine the glued map uniquely on the typed carrier. -/
theorem r15DescGlue_hom_unique {O : Type u} {L : Type a} {R : Type b}
    {X : Type v} {Y : Type w} {Z : Type z}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (f g : r15DescHom (r15DescGlue A B e) C)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk f hf => cases g with
    | mk g hg =>
      have : f = g := funext h
      subst g
      rfl

/-- Any other effective realization of these charts has the stated unique
underlying carrier isomorphism to the constructed glue. -/
def r15DescGlue_uniqueIso {O : Type u} {L : Type a} {R : Type b}
    {X : Type v} {Y : Type w} {Z : Type z}
    (A : r15DescAlg (Sum O L) X) (B : r15DescAlg (Sum O R) Y)
    (e : r15DescIso (r15DescRestrict Sum.inl A) (r15DescRestrict Sum.inl B))
    (C : r15DescAlg (Sum O (Sum L R)) Z)
    (a : r15DescIso (r15DescRestrict r15DescLeft C) A)
    (b : r15DescIso (r15DescRestrict r15DescRight C) B)
    (comm : ∀ z, e.toFun (a.toFun z) = b.toFun z) :
    r15DescIso C (r15DescGlue A B e) where
  toFun := a.toFun
  invFun := a.invFun
  left_inv := a.left_inv
  right_inv := a.right_inv
  map_op := by
    intro o z
    cases o with
    | inl o => exact a.map_op (.inl o) z
    | inr o => cases o with
      | inl l => exact a.map_op (.inr l) z
      | inr r =>
        apply r15DescIso_injective e
        change e.toFun (a.toFun (C.op (.inr (.inr r)) z)) =
          e.toFun (e.invFun (B.op (.inr r) (e.toFun (a.toFun z))))
        simp only [e.right_inv, comm]
        exact b.map_op (.inr r) z

/-- Restricting an existing global algebra and gluing the restrictions with
their actual identity overlap recovers all its operations, not just laws. -/
theorem r15DescGlue_restrict {O : Type u} {L : Type a} {R : Type b} {X : Type v}
    (C : r15DescAlg (Sum O (Sum L R)) X) :
    r15DescGlue (r15DescRestrict r15DescLeft C) (r15DescRestrict r15DescRight C)
      (r15DescIso_refl (r15DescRestrict Sum.inl (r15DescRestrict r15DescLeft C))) = C := by
  cases C with
  | mk op =>
    apply congrArg r15DescAlg.mk
    funext o x
    cases o with
    | inl o => rfl
    | inr o => cases o <;> rfl

/-- Restriction is functorial on the nose: the migration/restriction square. -/
theorem r15DescRestrict_square {O : Type u} {P : Type a} {Q : Type b} {X : Type v}
    (f : P → O) (g : Q → P) (A : r15DescAlg O X) :
    r15DescRestrict g (r15DescRestrict f A) = r15DescRestrict (fun q => f (g q)) A := rfl

end TreeCalculus.Gat
