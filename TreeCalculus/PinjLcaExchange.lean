/-
# Exchange for GoI endomorphisms

**`combC`** is a two-way interface adaptor interchanging the two
argument ports. **`app_C`** proves equation 2 of AHS02 Definition 3.4,
`C x y z = (x z) y`, for arbitrary partial endomorphisms and arbitrary
reflexive data. The construction implements Proposition 4.2, Figure 8.

Not proved here. This module does not establish the B, W, or F equations,
or package an LCA or its induced ordinary combinatory algebra.
-/
import TreeCalculus.PinjLcaWiring

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {B : Type w}

/-- Consecutive interface changes compose. -/
theorem sandwich_chain (l : Map U A) (e : Map A B) (f : Map B B) :
    sandwich l (sandwich e f) = sandwich (comp l e) f := by
  simp only [sandwich, dagger_comp, comp_assoc]

/-- Identity does not change an interface. -/
theorem sandwich_id (x : Map U U) : sandwich (id U) x = x := by
  simp only [sandwich, dagger_id, id_comp, comp_id]

/-- Exchange the argument summands, preserving the result summand. -/
def exchangePorts (U : Type u) : Map (U ⊕ (U ⊕ U)) (U ⊕ (U ⊕ U)) :=
  sum (id U) (sumSwap U U)

/-- The encoded argument permutation. -/
def exchangeAdaptor (r : ReflexiveData U (bangObj U)) : Map U U :=
  comp (comp (dagger (triple r)) (exchangePorts U)) (triple r)

/-- AHS02 Proposition 4.2, Figure 8, with explicit interface transports. -/
def combC (r : ReflexiveData U (bangObj U)) : Map U U :=
  wire r (exchangeAdaptor r)

/-- Opening three interfaces cancels their encoding in the exchange adaptor. -/
theorem triple_exchange (r : ReflexiveData U (bangObj U)) :
    comp (triple r) (exchangeAdaptor r) = comp (exchangePorts U) (triple r) := by
  unfold exchangeAdaptor
  rw [← comp_assoc, ← comp_assoc, triple_retract, id_comp]

/-- Swapping the feedback ports exchanges the supplied maps. -/
theorem transport_swap (x y : Map U U) :
    transport (sumSwap U U) (sum x y) = sum y x := by
  unfold transport
  have hd : dagger (sumSwap U U) = sumSwap U U := by
    apply ext
    intro a b
    cases a <;> cases b <;> simp [dagger, sumSwap, ofBijection, ofInjection, eq_comm]
  rw [hd, comp_assoc, Monoidal.swap_naturality x y, ← comp_assoc, sumSwap_inverse, id_comp]

/-- Exchange, equation 2 of AHS02 Definition 3.4. -/
theorem app_C (r : ReflexiveData U (bangObj U)) (x y z : Map U U) :
    app r (app r (app r (combC r) x) y) z = app r (app r x z) y := by
  rw [combC, app_wire]
  change app r (app r (sandwich (exchangeAdaptor r) x) y) z = _
  rw [app_twice, sandwich_chain, triple_exchange, ← sandwich_chain,
    exchangePorts, cut_sandwich, sandwich_id, transport_swap, app_twice]

end TreeCalculus.Pinj.Lca
