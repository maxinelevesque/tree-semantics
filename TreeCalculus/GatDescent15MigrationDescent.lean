/-
Same-data composition of effective descent and actual GAT migration.
Choose three common-overlap operation symbols, allowing repetitions, then
apply any (possibly noninjective) symbol-selection morphism. The actual
embedded chart models, chart maps and transitions use the original native
carriers, isomorphisms and operations. No new realization is assumed.

UNCOMPILED. Not proved here: dependent-fiber descent, arbitrary intersection
sites, a classifying topos, or costed proof migration.
-/
import TreeCalculus.GatDescent15Migration

namespace TreeCalculus.Gat

universe u v w a

def r15DescOverlapSelect {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (c : Fin 3 → O) (i : I) :
    r15DescAlg (Fin 3) (X i) := r15DescRestrict (fun o => Sum.inl (c o)) (A i)

def r15DescOverlapGlobal {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (c : Fin 3 → O) :
    r15DescAlg (Fin 3) (X base) :=
  r15DescRestrict (fun o => Sum.inl (c o)) (r15DescFamilyGlue A base e)

def r15DescOverlapChart {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (c : Fin 3 → O) (i : I) :
    r15DescIso (r15DescOverlapGlobal A base e c) (r15DescOverlapSelect A c i) :=
  r15DescIso_restrict c (e base i)

/-- These are the actual migrated chart models on the original carriers. -/
def r15DescMigratedOverlap {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (c : Fin 3 → O)
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3))) (i : I) :
    SetModel (Option (X i)) :=
  gmSetModel (r15DescGatMigration f E) (r15DescToGat (r15DescOverlapSelect A c i) (junk i))

theorem r15DescMigratedOverlap_model {I : Type u} {O : Type v} {P : I → Type w} {X : I → Type a}
    (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (c : Fin 3 → O)
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ i, r15DescHolds (r15DescOverlapSelect A c i) (E.map (r15DescMapEq f))) (i : I) :
    (r15DescMigratedOverlap A c junk f E i).IsModel (r15DescPres E) :=
  r15DescMigration_embedded _ _ f E (h i)

/-- Source equations hold in those very migrated chart models, by actual
GAT axiom derivations and the repository's soundness theorem. -/
theorem r15DescMigratedOverlap_equations {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (c : Fin 3 → O)
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ i, r15DescHolds (r15DescOverlapSelect A c i) (E.map (r15DescMapEq f)))
    (i : I) (q : List (Fin 3) × List (Fin 3)) (hq : q ∈ E) :
    (r15DescMigratedOverlap A c junk f E i).Holds
      (.tmEq [r15DescSort] (r15DescWordTm q.1) (r15DescWordTm q.2) r15DescSort) :=
  SetModel.gat_sound_of_WF (r15DescPres_WF E)
    (r15DescMigratedOverlap_model A c junk f E h i) (r15DescAx_pres E hq)

/-- The given transition iso is an actual hom between the migrated embedded
models. This is proved using `ggSetIsHom_gm`, rather than postulated. -/
theorem r15DescMigratedOverlap_transition {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i))
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (c : Fin 3 → O)
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ i, r15DescHolds (r15DescOverlapSelect A c i) (E.map (r15DescMapEq f))) (i j : I) :
    ggSetIsHom (r15DescPres E) (r15DescMigratedOverlap A c junk f E i)
      (r15DescMigratedOverlap A c junk f E j) (Option.map (e i j).toFun) :=
  r15DescMigration_hom f E (r15DescToGat_isModel _ _ _ (h i))
    (r15DescToGat_isModel _ _ _ (h j))
    (r15DescToGat_hom (r15DescIso_restrict c (e i j)).tor15DescHom _ _ _)

/-- The original constructed global carrier yields actual migrated descent
maps. Equation validity follows from one local chart by the proved iso. -/
theorem r15DescMigratedOverlap_chart {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j))) (c : Fin 3 → O)
    (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ i, r15DescHolds (r15DescOverlapSelect A c i) (E.map (r15DescMapEq f))) (i : I) :
    ggSetIsHom (r15DescPres E)
      (gmSetModel (r15DescGatMigration f E)
        (r15DescToGat (r15DescOverlapGlobal A base e c) (junk base)))
      (r15DescMigratedOverlap A c junk f E i) (Option.map (e base i).toFun) := by
  have hg : r15DescHolds (r15DescOverlapGlobal A base e c) (E.map (r15DescMapEq f)) :=
    (r15DescIso_holds (r15DescOverlapChart A base e c i) _).2 (h i)
  exact r15DescMigration_hom f E (r15DescToGat_isModel _ _ _ hg)
    (r15DescToGat_isModel _ _ _ (h i))
    (r15DescToGat_hom (r15DescOverlapChart A base e c i).tor15DescHom _ _ _)

/-- After the actual GAT migration, the chart and transition functions are
still the same data, and still realize the prescribed cocycle. -/
theorem r15DescMigratedOverlap_coherent {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (i j : I) (x : Option (X base)) :
    Option.map (e i j).toFun (Option.map (e base i).toFun x) = Option.map (e base j).toFun x := by
  cases x with
  | none => rfl
  | some x => exact congrArg some (cocycle base i j x)

/-- End-to-end effective descent after actual GAT migration, on the same
native carrier, chart maps and transition maps as the constructed glue. -/
theorem r15DescMigration_effective {I : Type u} {O : Type v} {P : I → Type w}
    {X : I → Type a} (A : ∀ i, r15DescAlg (Sum O (P i)) (X i)) (base : I)
    (e : ∀ i j, r15DescIso (r15DescRestrict Sum.inl (A i))
      (r15DescRestrict Sum.inl (A j)))
    (cocycle : ∀ i j k x, (e j k).toFun ((e i j).toFun x) = (e i k).toFun x)
    (c : Fin 3 → O) (junk : ∀ i, Nat → List (Option (X i)) → Option (X i))
    (f : Fin 3 → Fin 3) (E : List (List (Fin 3) × List (Fin 3)))
    (h : ∀ i, r15DescHolds (r15DescOverlapSelect A c i) (E.map (r15DescMapEq f))) :
    let G := gmSetModel (r15DescGatMigration f E)
      (r15DescToGat (r15DescOverlapGlobal A base e c) (junk base))
    G.IsModel (r15DescPres E) ∧
      (∀ i, (r15DescMigratedOverlap A c junk f E i).IsModel (r15DescPres E)) ∧
      (∀ i, ggSetIsHom (r15DescPres E) G (r15DescMigratedOverlap A c junk f E i)
        (Option.map (e base i).toFun)) ∧
      (∀ i j, ggSetIsHom (r15DescPres E) (r15DescMigratedOverlap A c junk f E i)
        (r15DescMigratedOverlap A c junk f E j) (Option.map (e i j).toFun)) ∧
      (∀ i j x, Option.map (e i j).toFun (Option.map (e base i).toFun x) =
        Option.map (e base j).toFun x) := by
  have hg : r15DescHolds (r15DescOverlapGlobal A base e c) (E.map (r15DescMapEq f)) :=
    (r15DescIso_holds (r15DescOverlapChart A base e c base) _).2 (h base)
  exact ⟨r15DescMigration_embedded _ _ f E hg,
    r15DescMigratedOverlap_model A c junk f E h,
    r15DescMigratedOverlap_chart A base e c junk f E h,
    r15DescMigratedOverlap_transition A e c junk f E h,
    r15DescMigratedOverlap_coherent A base e cocycle⟩

end TreeCalculus.Gat
