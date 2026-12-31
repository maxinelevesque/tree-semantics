/-
# Contraction for promoted GoI endomorphisms

**`combW`** splits a promoted argument's copy indices into even and odd
copies. **`app_W`** proves equation 5 of AHS02 Definition 3.4,
`W x !y = (x !y) !y`, for arbitrary endomorphisms and reflexive data.
This uses the contraction retraction of Definition 4.1 and the wiring
of Proposition 4.2, Figure 10.

Not proved here. Contraction of arbitrary unpromoted endomorphisms is
not asserted. This module does not supply B or F or package an LCA.
-/
import TreeCalculus.PinjLcaExchange

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {B : Type w}

/-- Opening an encoding while traversing an outer interface cancels it. -/
theorem sandwich_transport_eq (e : Map A B) (h : comp e (dagger e) = id A)
    (l : Map U A) (f : Map A A) :
    sandwich (comp l e) (transport e f) = sandwich l f :=
  sandwich_transport e h l f

/-- Two independent interface changes preserve the sum decomposition. -/
theorem sandwich_sum (e : Map U A) {X Y : Type v} (g : Map X Y)
    (f : Map A A) (h : Map Y Y) :
    sandwich (sum e g) (sum f h) = sum (sandwich e f) (sandwich g h) := by
  simp only [sandwich, dagger_sum, sum_comp]

/-- Combine two represented copy families into one represented family. -/
def contractionPorts (r : ReflexiveData U (bangObj U)) : Map (U ⊕ U) U :=
  comp (comp (sum (dagger r.copiesEmbed) (dagger r.copiesEmbed)) (con U)) r.copiesEmbed

/-- Opening the parity split gives two independent copies of a promoted map. -/
theorem contraction_promote (r : ReflexiveData U (bangObj U)) (y : Map U U) :
    sandwich (contractionPorts r) (promote r y) = sum (promote r y) (promote r y) := by
  rw [contractionPorts, promote, sandwich_transport_eq _ r.copies_retract,
    ← sandwich_chain]
  have hc : sandwich (con U) (bang y) = sum (bang y) (bang y) :=
    sandwich_natural (con U) _ _ (con_natural y) (exponential_retracts U).2.2.1
  rw [hc, sandwich_sum]
  rfl

/-- Route a single argument port to the two argument ports of the function. -/
def contractionAdaptor (r : ReflexiveData U (bangObj U)) : Map U U :=
  comp (comp (dagger r.tensorEmbed) (sum (id U) (dagger (contractionPorts r)))) (triple r)

/-- AHS02 Proposition 4.2, Figure 10, as a two-way interface adaptor. -/
def combW (r : ReflexiveData U (bangObj U)) : Map U U :=
  wire r (contractionAdaptor r)

/-- Opening the function interface exposes the contraction port directly. -/
theorem ports_contraction (r : ReflexiveData U (bangObj U)) :
    comp r.tensorEmbed (contractionAdaptor r) =
      comp (sum (id U) (dagger (contractionPorts r))) (triple r) := by
  unfold contractionAdaptor
  rw [← comp_assoc, ← comp_assoc, r.tensor_retract, id_comp]

/-- Contraction, equation 5 of AHS02 Definition 3.4. -/
theorem app_W (r : ReflexiveData U (bangObj U)) (x y : Map U U) :
    app r (app r (combW r) x) (promote r y) =
      app r (app r x (promote r y)) (promote r y) := by
  rw [combW, app_wire]
  change app r (sandwich (contractionAdaptor r) x) (promote r y) = _
  rw [app_cut]
  unfold ports
  rw [sandwich_chain, ports_contraction, ← sandwich_chain, cut_sandwich, sandwich_id]
  change cut (sandwich (triple r) x)
    (sandwich (contractionPorts r) (promote r y)) = _
  rw [contraction_promote, app_twice]

end TreeCalculus.Pinj.Lca
