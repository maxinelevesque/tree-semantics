/-
Effective descent for a family of charts with one common overlap signature.
Finite families, in particular three charts, are instances of this theorem.
Every chart shares the whole carrier sort. Private operations belong to their
own chart; there are no extra pairwise intersections of private signatures.
The cocycle is proved necessary and sufficient for realizing the prescribed
transition maps. No model or gluing law is a field of the input data.

Not proved here: arbitrary intersection diagrams, dependent sort families,
or descent of structures whose operations mix private sorts of two charts.
-/
import TreeCalculus.GatDescent15

namespace TreeCalculus.Gat

universe u v w a b

def r15DescFamilyInc {I : Type u} {O : Type v} {P : I → Type w} (i : I) :
    Sum O (P i) → Sum O (Sigma P)
  | .inl o => .inl o
  | .inr p => .inr ⟨i, p⟩

def r15DescFamilyGlue {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) : r15DescAlg (Sum O (Sigma P)) (X base) where
  op
    | .inl o => (A base).op (.inl o)
    | .inr ⟨i, p⟩ => fun x => (e base i).invFun ((A i).op (.inr p) ((e base i).toFun x))

/-- Restricting the glued algebra recovers each local algebra up to iso. -/
def r15DescFamilyChart {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (i : I) :
    r15DescIso (r15DescRestrict (r15DescFamilyInc i) (r15DescFamilyGlue A base e)) (A i) where
  toFun := (e base i).toFun
  invFun := (e base i).invFun
  left_inv := (e base i).left_inv
  right_inv := (e base i).right_inv
  map_op := by
    intro o x
    cases o with
    | inl o => exact (e base i).map_op o x
    | inr p => exact (e base i).right_inv ((A i).op (.inr p) ((e base i).toFun x))

/-- The actual descent maps realize every given transition, by the cocycle. -/
theorem r15DescFamily_effective {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (i j : I) (x : X base) :
    (e i j).toFun ((r15DescFamilyChart A base e i).toFun x) =
      (r15DescFamilyChart A base e j).toFun x := cocycle base i j x

/-- Every finite local equation list is retained by the global model. -/
theorem r15DescFamily_equations {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j)))
    (E : ∀ i, List (List (Sum O (P i)) × List (Sum O (P i))))
    (h : ∀ i, r15DescHolds (A i) (E i)) (i : I) :
    r15DescHolds (r15DescFamilyGlue A base e)
      ((E i).map (r15DescMapEq (r15DescFamilyInc i))) := by
  apply (r15DescHolds_restrict _ _ _).1
  exact (r15DescIso_holds (r15DescFamilyChart A base e i) (E i)).2 (h i)

/-- A realization by bijective chart maps forces the cocycle; thus a twisted
three-cycle cannot be rescued by choosing a different global carrier. -/
theorem r15DescFamily_cocycle_necessary {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} {Z : Type b}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j)))
    (C : r15DescAlg (Sum O (Sigma P)) Z)
    (d : ∀ i, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (A i))
    (comm : ∀ i j z, (e i j).toFun ((d i).toFun z) = (d j).toFun z)
    (i j k : I) (x : X i) :
    (e j k).toFun ((e i j).toFun x) = (e i k).toFun x := by
  have h1 := comm i j ((d i).invFun x)
  have h2 := comm j k ((d i).invFun x)
  have h3 := comm i k ((d i).invFun x)
  have h := (congrArg (e j k).toFun h1).trans (h2.trans h3.symm)
  simpa only [(d i).right_inv] using h

/-- For the three-chart instance this is an effective descent criterion,
with an actual constructed carrier and operations in the reverse direction. -/
theorem r15DescFamily_realizable_iff {O : Type v} {P : Fin 3 → Type w}
    {X : Fin 3 → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) :
    (∃ (C : r15DescAlg (Sum O (Sigma P)) (X 0))
        (d : ∀ i, r15DescIso (r15DescRestrict (r15DescFamilyInc i) C) (A i)),
      ∀ i j x, (e i j).toFun ((d i).toFun x) = (d j).toFun x) ↔
    (∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x) := by
  constructor
  · rintro ⟨C, d, comm⟩
    exact r15DescFamily_cocycle_necessary A e C d comm
  · intro h
    exact ⟨r15DescFamilyGlue A 0 e, r15DescFamilyChart A 0 e,
      r15DescFamily_effective A 0 e h⟩

/-- Migration to any selected subalphabet commutes with chart restriction. -/
theorem r15DescFamily_migration_square {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} {Q : Type b}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (i : I) (f : Q → Sum O (P i)) :
    r15DescRestrict f (r15DescRestrict (r15DescFamilyInc i) (r15DescFamilyGlue A base e)) =
      r15DescRestrict (fun q => r15DescFamilyInc i (f q)) (r15DescFamilyGlue A base e) := rfl

end TreeCalculus.Gat
