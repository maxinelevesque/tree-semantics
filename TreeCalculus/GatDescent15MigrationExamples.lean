/-
Aggregate target for the mathematical continuation and frozen checkpoint.
Noninjective symbol migration preserves genuine equations, and changes a
typed operation in the actual restricted GAT model. Binary descent has a
nonidentity coordinate example with an equation in two variables.
UNCOMPILED until a separately authorized remote check.
-/
import TreeCalculus.GatDescent15Examples
import TreeCalculus.GatDescent15MigrationDescent
import TreeCalculus.GatDescent15MigrationArity

namespace TreeCalculus.Gat

def r15DescCollapse (o : Fin 3) : Fin 3 := if o.val = 1 then 0 else o

theorem r15DescCollapse_noninjective : r15DescCollapse 0 = r15DescCollapse 1 ∧
    (0 : Fin 3) ≠ 1 := by decide

def r15DescCollapseLaws : List (List (Fin 3) × List (Fin 3)) :=
  [([0, 0], []), ([1, 1], []), ([2, 0], [0, 2])]

def r15DescCollapseAlg : r15DescAlg (Fin 3) Bool where
  op o := if o.val = 0 then Bool.not else if o.val = 1 then (fun _ => false) else id

theorem r15DescCollapse_targetLaws :
    r15DescHolds r15DescCollapseAlg (r15DescCollapseLaws.map (r15DescMapEq r15DescCollapse)) := by
  intro q hq x
  simp only [r15DescCollapseLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> cases x <;> rfl

/-- Applying the unrenamed equations to the target would be incorrect. -/
theorem r15DescCollapse_unrenamedFails : ¬ r15DescHolds r15DescCollapseAlg r15DescCollapseLaws := by
  intro h
  have hx := h ([1, 1], []) (by simp [r15DescCollapseLaws]) true
  change false = true at hx
  cases hx

theorem r15DescCollapse_actualModel :
    (gmSetModel (r15DescGatMigration r15DescCollapse r15DescCollapseLaws)
      (r15DescToGat r15DescCollapseAlg (fun _ _ => none))).IsModel
        (r15DescPres r15DescCollapseLaws) :=
  r15DescMigration_embedded _ _ _ _ r15DescCollapse_targetLaws

theorem r15DescCollapse_actualChange :
    (gmSetModel (r15DescGatMigration r15DescCollapse r15DescCollapseLaws)
      (r15DescToGat r15DescCollapseAlg (fun _ _ => none))).op 2 [some false] = some true ∧
    (r15DescToGat r15DescCollapseAlg (fun _ _ => none)).op 2 [some false] = some false := by
  exact ⟨rfl, rfl⟩

/-- A genuine two-input operation; conjunction transports to disjunction. -/
def r15DescBinaryBoolLeft : r15DescBinaryAlg Unit Unit Bool :=
  ⟨r15DescBoolOverlap, fun _ x y => x && y⟩

def r15DescBinaryBoolRight : r15DescBinaryAlg Unit Unit Bool :=
  ⟨r15DescBoolOverlap, fun _ x y => x || y⟩

theorem r15DescBinaryBool_transport (x y : Bool) :
    (r15DescBinaryGlue r15DescBinaryBoolLeft r15DescBinaryBoolRight r15DescFlipIso).binary
      (.inr ()) x y = (x && y) := by
  cases x <;> cases y <;> rfl

/-- Omitting transport of the second argument breaks this very operation. -/
theorem r15DescBinary_wrongOneInput :
    r15DescFlipIso.invFun
      (r15DescBinaryBoolRight.binary () (r15DescFlipIso.toFun true) false) ≠
    (r15DescBinaryGlue r15DescBinaryBoolLeft r15DescBinaryBoolRight r15DescFlipIso).binary
      (.inr ()) true false := by decide

def r15DescBinaryCommutative :
    List (r15DescBinaryTerm Unit Unit 2 × r15DescBinaryTerm Unit Unit 2) :=
  [(.binary () (.var 0) (.var 1), .binary () (.var 1) (.var 0))]

theorem r15DescBinaryBoolRight_commutative :
    r15DescBinaryHolds r15DescBinaryBoolRight r15DescBinaryCommutative := by
  intro q hq ρ
  simp only [r15DescBinaryCommutative, List.mem_singleton] at hq
  subst q
  change (ρ 0 || ρ 1) = (ρ 1 || ρ 0)
  cases ρ 0 <;> cases ρ 1 <;> rfl

theorem r15DescBinaryBoolGlue_commutative :
    r15DescBinaryHolds
      (r15DescBinaryRestrict Sum.inr
        (r15DescBinaryGlue r15DescBinaryBoolLeft r15DescBinaryBoolRight r15DescFlipIso))
      r15DescBinaryCommutative :=
  r15DescBinaryGlue_equations _ _ _ _ r15DescBinaryBoolRight_commutative

end TreeCalculus.Gat
