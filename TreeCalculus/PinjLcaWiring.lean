/-
# Interface changes and multiple GoI arguments

**`cut`** closes a selected interface against an endomorphism.
**`cut_sandwich`** moves arbitrary partial interface maps across that
feedback, and **`app_twice`** exposes two applications as one feedback
against the sum of the arguments. These are wiring normalization lemmas
for the construction in AHS02 Proposition 4.2, using the trace axioms
listed by Haghverdi--Scott (2006), Definition 1.

Not proved here. This module alone supplies no new combinator equation,
Int category, LCA, or induced combinatory algebra.
-/
import TreeCalculus.PinjLcaAffine

namespace TreeCalculus.Pinj.Lca

universe u v w z
variable {A : Type u} {B : Type v} {X : Type w} {Y : Type z}

/-- Follow an interface map, an operation, and the reverse interface map. -/
def sandwich (e : Map A B) (f : Map B B) : Map A A :=
  comp (comp e f) (dagger e)

/-- Close the right interface against the supplied argument. -/
def cut (f : Map (A ⊕ X) (A ⊕ X)) (x : Map X X) : Map A A :=
  trace (comp f (sum (id A) x))

/-- Interface transport in the external and feedback positions. No totality
or inverse assumption on either interface map is necessary. -/
theorem cut_sandwich (l : Map A B) (e : Map X Y)
    (f : Map (B ⊕ Y) (B ⊕ Y)) (x : Map X X) :
    cut (sandwich (sum l e) f) x =
      sandwich l (cut f (transport e x)) := by
  have hs : comp (comp (sum l e) f)
      (comp (dagger (sum l e)) (sum (id A) x)) =
      comp (comp (sum l (id X))
        (comp (sum (id B) e) (comp f (sum (id B) (comp (dagger e) x)))))
        (sum (dagger l) (id X)) := by
    simp only [dagger_sum, comp_assoc, sum_comp, id_comp, comp_id]
    rw [← comp_assoc (sum l (id X)), sum_comp, comp_id, id_comp]
  unfold cut sandwich
  rw [comp_assoc, hs, trace_naturality]
  congr 1
  congr 1
  rw [← trace_sliding, comp_assoc, sum_comp, id_comp]
  rfl

/-- Open the function's two ports. -/
def ports {U : Type u} (r : ReflexiveData U (bangObj U)) (x : Map U U) :=
  sandwich r.tensorEmbed x

/-- Application is feedback on the opened function. -/
theorem app_cut {U : Type u} (r : ReflexiveData U (bangObj U)) (x y : Map U U) :
    app r x y = cut (ports r x) y := rfl

/-- The left-associated three-port embedding. Its ports are result,
last argument, and first argument, in that order. -/
def tripleLeft {U : Type u} (r : ReflexiveData U (bangObj U)) :
    Map ((U ⊕ U) ⊕ U) U := comp (sum r.tensorEmbed (id U)) r.tensorEmbed

/-- The right-associated version of the three-port embedding. -/
def triple {U : Type u} (r : ReflexiveData U (bangObj U)) :
    Map (U ⊕ (U ⊕ U)) U :=
  comp (dagger (sumAssoc U U U)) (tripleLeft r)

/-- Split embeddings compose. -/
theorem split_comp (f : Map A B) {C : Type w} (g : Map B C)
    (hf : comp f (dagger f) = id A) (hg : comp g (dagger g) = id B) :
    comp (comp f g) (dagger (comp f g)) = id A := by
  rw [dagger_comp, comp_assoc, ← comp_assoc g, hg, id_comp, hf]

/-- The three exposed ports retract from the reflexive object. -/
theorem triple_retract {U : Type u} (r : ReflexiveData U (bangObj U)) :
    comp (triple r) (dagger (triple r)) = id (U ⊕ (U ⊕ U)) := by
  apply split_comp
  · exact (Monoidal.assoc_inverse U U U).2
  · apply split_comp
    · rw [dagger_sum, sum_comp, r.tensor_retract, dagger_id, comp_id, sum_id]
    · exact r.tensor_retract

/-- Move an external operation into the body of a trace. -/
theorem trace_post (f : Map (A ⊕ X) (B ⊕ X)) (g : Map B A) :
    comp (trace f) g = trace (comp f (sum g (id X))) := by
  simpa only [sum_id, id_comp] using (trace_naturality (id A) f g).symm

/-- Opening after one application opens only the external trace interface. -/
theorem ports_app {U : Type u} (r : ReflexiveData U (bangObj U))
    (x y : Map U U) :
    ports r (app r x y) = trace
      (comp (sandwich (tripleLeft r) x) (sum (id (U ⊕ U)) y)) := by
  rw [app_cut]
  unfold ports cut sandwich tripleLeft
  rw [← trace_naturality]
  congr 1
  simp only [dagger_comp, dagger_sum, dagger_id, comp_assoc]
  simp only [sum_comp, id_comp, comp_id]

/-- Two successive applications are feedback against the two arguments.
The last supplied argument occupies the first feedback summand. -/
theorem app_twice {U : Type u} (r : ReflexiveData U (bangObj U))
    (x y z : Map U U) :
    app r (app r x y) z = cut (sandwich (triple r) x) (sum z y) := by
  rw [app_cut, ports_app]
  unfold cut
  rw [trace_post, trace_vanishing_sum]
  congr 1
  unfold triple sandwich
  simp only [dagger_comp, dagger_dagger, comp_assoc]
  rw [← comp_assoc (sum (id (U ⊕ U)) y), sum_comp, id_comp, comp_id]
  rw [Monoidal.assoc_naturality (id U) z y]

end TreeCalculus.Pinj.Lca
