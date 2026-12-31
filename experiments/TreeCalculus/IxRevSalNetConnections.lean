/-
# The previously checked peaks in the indirection quotient

**`Regression.containment`** and **`Regression.compound`** transport both
old interaction peaks and their `→+` closing paths to `Net.Step`.
**`containment_distinct`** checks the containment sources are distinct
classes using presence of the kind `a`; **`compound_distinct`** transports
the existing Boolean model invariant to prove distinctness of the compound
sources with W3's fixed free labels. Thus both are distinct-arm net peaks
with closing paths in this formulation.

Not proved here. No new general diamond follows from these two closures.
The compound distinctness result retains W3's free-label convention; it
is not a distinctness statement when free names may also be renamed.
-/
import TreeCalculus.IxRevSalNetSupport
import TreeCalculus.IxRevSalRepairContainmentPlus
import TreeCalculus.IxRevSalRepairCompoundPlus
import TreeCalculus.IxRevSalRepairCounterexample

namespace TreeCalculus.Ix.Rev.Sal.Net.Regression

/-- The old containment peak and its common predecessor are genuine
one-interaction edges on the new quotient. -/
theorem containment :
    Step Repair.Containment.table
      (of Repair.Containment.source₀ Repair.Containment.wellFormed.1)
      (of Repair.Containment.target Repair.Containment.wellFormed.2.2) ∧
    Step Repair.Containment.table
      (of Repair.Containment.source₁ Repair.Containment.wellFormed.2.1)
      (of Repair.Containment.target Repair.Containment.wellFormed.2.2) ∧
    ∃ P : Object Repair.Containment.signature,
      Step Repair.Containment.table P
        (of Repair.Containment.source₀ Repair.Containment.wellFormed.1) ∧
      Step Repair.Containment.table P
        (of Repair.Containment.source₁ Repair.Containment.wellFormed.2.1) := by
  refine ⟨step_of_interaction _ _ Repair.Containment.interactions.1,
    step_of_interaction _ _ Repair.Containment.interactions.2, ?_⟩
  exact ⟨of Repair.Containment.plusPredecessor Repair.Containment.plus_wellFormed.1,
    step_of_plus _ _ (Repair.InteractionPlus.of_interaction_indirection
      Repair.Containment.closing_interactions.1 Repair.Containment.closing_indirections.1),
    step_of_plus _ _ (Repair.InteractionPlus.of_interaction_indirection
      Repair.Containment.closing_interactions.2 Repair.Containment.closing_indirections.2)⟩

/-- The containment regression has distinct arms even after forgetting
all alpha and wire-subdivision choices. -/
theorem containment_distinct :
    of Repair.Containment.source₀ Repair.Containment.wellFormed.1 ≠
      of Repair.Containment.source₁ Repair.Containment.wellFormed.2.1 := by
  intro he
  have heq := (of_eq_iff Repair.Containment.wellFormed.1
    Repair.Containment.wellFormed.2.1).mp he
  have hs : Avoids Repair.Containment.Kind.a Repair.Containment.source₁ := by
    constructor
    · intro t ht
      have ht' : t = .name 1 := List.mem_singleton.mp ht
      subst t
      change avoidsTerm (K := Repair.Containment.Kind) .a (.name 1)
      simp only [avoidsTerm]
    · intro e he'
      have he'' : e = Repair.Containment.pair₁.equation := List.mem_singleton.mp he'
      subst e
      change avoidsEquation (K := Repair.Containment.Kind) .a
        (Equation.mk (.agent .k [.agent .e []]) (.agent .k [.name 1]))
      simp [avoidsTerm, List.mem_cons]
  have hr : ¬ Avoids Repair.Containment.Kind.a Repair.Containment.source₀ := by
    intro h
    have hp := h.2 _ List.mem_cons_self
    change avoidsEquation (K := Repair.Containment.Kind) .a
      (Equation.mk (.agent .a [.name 0]) (.agent .b [])) at hp
    simp [avoidsTerm] at hp
  exact hr ((heq.avoids _).mpr hs)

/-- The compound regression retains both its peak and its closing paths
with the original fixed free labels. -/
theorem compound :
    Step [Repair.Compound.rule 0]
      (of Repair.Compound.source₀ Repair.Compound.wellFormed.1)
      (of Repair.Compound.target Repair.Compound.wellFormed.2.2) ∧
    Step [Repair.Compound.rule 0]
      (of Repair.Compound.source₁ Repair.Compound.wellFormed.2.1)
      (of Repair.Compound.target Repair.Compound.wellFormed.2.2) ∧
    ∃ P : Object Repair.Compound.signature,
      Step [Repair.Compound.rule 0] P
        (of Repair.Compound.source₀ Repair.Compound.wellFormed.1) ∧
      Step [Repair.Compound.rule 0] P
        (of Repair.Compound.source₁ Repair.Compound.wellFormed.2.1) := by
  refine ⟨step_of_interaction _ _ Repair.Compound.interactions.1,
    step_of_interaction _ _ Repair.Compound.interactions.2, ?_⟩
  exact ⟨of Repair.Compound.plusPredecessor Repair.Compound.plus_wellFormed.1,
    step_of_plus _ _ (Repair.InteractionPlus.of_interaction_indirection
      Repair.Compound.closing_interactions.1 Repair.Compound.closing_indirections.1),
    step_of_plus _ _ (Repair.InteractionPlus.of_interaction_indirection
      Repair.Compound.closing_interactions.2 Repair.Compound.closing_indirections.2)⟩

/-- The existing Boolean-model invariant extends through the generated
equivalence, with exactly W3's fixed-free-name convention. -/
theorem equivalent_realizes (paint : S.Kind → Bool) (env : Nat → Bool)
    {c d : Configuration S} (h : Equivalent c d) :
    Repair.Model.Realizes paint env c ↔ Repair.Model.Realizes paint env d := by
  induction h with
  | refl => exact Iff.rfl
  | alpha h => exact Repair.Model.realizes_alpha h
  | indirection h => exact Repair.Model.realizes_indirection h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The compound regression also has distinct arms on W3's quotient,
with its original free labels `10,11` fixed. -/
theorem compound_distinct :
    of Repair.Compound.source₀ Repair.Compound.wellFormed.1 ≠
      of Repair.Compound.source₁ Repair.Compound.wellFormed.2.1 := by
  intro he
  have heq := (of_eq_iff Repair.Compound.wellFormed.1 Repair.Compound.wellFormed.2.1).mp he
  exact Repair.Compound.source₁_not_realizes
    ((equivalent_realizes Repair.Compound.paint Repair.Compound.environment heq).mp
      Repair.Compound.source₀_realizes)

end TreeCalculus.Ix.Rev.Sal.Net.Regression
