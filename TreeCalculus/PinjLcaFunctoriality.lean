/-
# Monoidal functoriality for promoted GoI endomorphisms

**`combF`** opens the copied function's two interfaces using the copy
functor's tensorator. **`app_F`** proves equation 8 of AHS02 Definition
3.4, `F !x !y = !(x y)`, for all partial endomorphisms and reflexive data.
It implements Proposition 4.2, Figure 13; preservation of feedback uses
Haghverdi--Scott (2006), Definition 1 and Example 8.

Not proved here. The general Int construction and general categorical
LCA theorem are not formalized. This module alone does not supply B or
package the eight equations as an LCA.
-/
import TreeCalculus.PinjLcaContraction

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {X : Type w}

/-- Copying transports an opened operation to the distributed copy ports. -/
theorem feedback_ports (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    sandwich (comp (tensorator U U) (bang r.tensorEmbed)) (bang x) =
      feedback (ports r x) := by
  simp only [sandwich, ports, feedback, dagger_comp, ← bang_dagger,
    ← bang_composition, comp_assoc]

/-- The transported copy functor preserves the closing of one interface. -/
theorem feedback_cut (f : Map (A ⊕ X) (A ⊕ X)) (x : Map X X) :
    cut (feedback f) (bang x) = bang (cut f x) := by
  unfold cut
  rw [bang_trace]
  congr 1
  unfold feedback
  have hn := tensorator_natural (id A) x
  rw [bang_identity] at hn
  have he : comp (dagger (tensorator A X)) (sum (id (bangObj A)) (bang x)) =
      comp (bang (sum (id A) x)) (dagger (tensorator A X)) := by
    calc
      _ = comp (comp (dagger (tensorator A X)) (sum (id (bangObj A)) (bang x)))
          (comp (tensorator A X) (dagger (tensorator A X))) := by
            rw [(tensorator_inverse A X).1, comp_id]
      _ = _ := by
        rw [comp_assoc, ← comp_assoc (sum (id (bangObj A)) (bang x)), hn]
        simp only [← comp_assoc, (tensorator_inverse A X).2, id_comp]
  simp only [comp_assoc]
  rw [he, ← comp_assoc (bang f), bang_composition]

/-- Route represented copied ports into the represented copied function. -/
def functorAdaptor (r : ReflexiveData U (bangObj U)) : Map U U :=
  comp (comp (comp (comp (dagger r.tensorEmbed)
    (sum (dagger r.copiesEmbed) (dagger r.copiesEmbed)))
    (tensorator U U)) (bang r.tensorEmbed)) r.copiesEmbed

/-- AHS02 Proposition 4.2, Figure 13, with the tensorator explicit. -/
def combF (r : ReflexiveData U (bangObj U)) : Map U U := wire r (functorAdaptor r)

/-- The first application opens the copied function and represents its ports. -/
theorem app_F_first (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    app r (combF r) (promote r x) =
      encode r (sandwich (sum (dagger r.copiesEmbed) (dagger r.copiesEmbed))
        (feedback (ports r x))) := by
  rw [combF, app_wire]
  change sandwich (functorAdaptor r) (transport r.copiesEmbed (bang x)) = _
  rw [functorAdaptor, sandwich_transport_eq _ r.copies_retract]
  rw [← sandwich_chain, ← sandwich_chain, ← sandwich_chain, sandwich_chain (tensorator U U), feedback_ports]
  rfl

/-- Monoidal functoriality, equation 8 of AHS02 Definition 3.4. -/
theorem app_F (r : ReflexiveData U (bangObj U)) (x y : Map U U) :
    app r (app r (combF r) (promote r x)) (promote r y) =
      promote r (app r x y) := by
  rw [app_F_first, app_encode]
  change cut (sandwich (sum (dagger r.copiesEmbed) (dagger r.copiesEmbed))
    (feedback (ports r x))) (promote r y) = _
  rw [cut_sandwich]
  have hy : transport (dagger r.copiesEmbed) (promote r y) = bang y :=
    transport_open r.copiesEmbed r.copies_retract (bang y)
  rw [hy, feedback_cut, app_cut]
  rfl

end TreeCalculus.Pinj.Lca
