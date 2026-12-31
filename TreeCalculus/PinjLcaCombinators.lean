/-
# Dereliction and digging equations for GoI endomorphisms

**`app_D`** proves `D · !x = x`; **`app_delta`** proves
`δ · !x = !!x`, for every endomorphism and every reflexive data record.
Together with `app_I`, these establish exactly equations 3, 6 and 7 of
Abramsky--Haghverdi--Scott (2002), Definition 3.4. The interface adaptors
use the fixed-copy and index-pairing embeddings of Definition 4.1 and
Proposition 5.2. `combDelta` is the two-way wiring of Proposition 4.2,
Figure 12, with all copy-object transports explicit.

Not proved here. This module does not prove the B, C, K, W or F equations,
the general Int construction, a full LCA, or the induced PCA. In particular
proving some exponential equations does not establish an LCA.
-/
import TreeCalculus.PinjLcaApp

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {B : Type w}

/-- A natural split embedding can be traversed to compute its source action. -/
theorem sandwich_natural (e : Map A B) (f : Map A A) (g : Map B B)
    (hn : comp f e = comp e g) (hr : comp e (dagger e) = id A) :
    comp (comp e g) (dagger e) = f := by
  rw [← hn, comp_assoc, hr, comp_id]

/-- Factor the traversal of a composite interface into two traversals. -/
theorem sandwich_comp (l : Map U A) (e : Map A B) (f : Map B B) :
    comp (comp (comp l e) f) (dagger (comp l e)) =
      comp (comp l (comp (comp e f) (dagger e))) (dagger l) := by
  simp only [dagger_comp, comp_assoc]

/-- A split encoding cancels while an outer interface is traversed. -/
theorem sandwich_transport (e : Map A B) (h : comp e (dagger e) = id A)
    (l : Map U A) (f : Map A A) :
    comp (comp (comp l e) (transport e f)) (dagger (comp l e)) =
      comp (comp l f) (dagger l) := by
  rw [sandwich_comp, transport_open e h]

/-- The dereliction combinator connects ordinary values to copy zero. -/
def combD (r : ReflexiveData U (bangObj U)) : Map U U :=
  wire r (comp (der U) r.copiesEmbed)

/-- Dereliction, equation 6 of AHS02 Definition 3.4: `D !x = x`. Source note: the
accessible AHS author preprint (Figure 11, Appendix III) also states a two-argument
form `D x !y = x y`, matching its later `D′` formulation; this is the one-argument
equation of Definition 3.4(6). -/
theorem app_D (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    app r (combD r) (promote r x) = x := by
  rw [combD, app_wire, promote, sandwich_transport _ r.copies_retract]
  exact sandwich_natural (der U) x (bang x) (der_natural x) (exponential_retracts U).2.1

/-- Open an outer copy and then the inner represented copy. -/
def openDouble (r : ReflexiveData U (bangObj U)) : Map U (bangObj (bangObj U)) :=
  comp (dagger r.copiesEmbed) (bang (dagger r.copiesEmbed))

/-- Digging routes the two open indices through Cantor pairing. -/
def combDelta (r : ReflexiveData U (bangObj U)) : Map U U :=
  wire r (comp (comp (openDouble r) (dig U)) r.copiesEmbed)

/-- Digging, equation 7 of AHS02 Definition 3.4. -/
theorem app_delta (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    app r (combDelta r) (promote r x) = promote r (promote r x) := by
  rw [combDelta, app_wire, promote, sandwich_transport _ r.copies_retract,
    sandwich_comp, sandwich_natural (dig U) (bang (bang x)) (bang x)
      (dig_natural x) (exponential_retracts U).1]
  simp only [openDouble, promote, transport, dagger_comp, ← bang_dagger,
    dagger_dagger, ← bang_composition, comp_assoc]

end TreeCalculus.Pinj.Lca
