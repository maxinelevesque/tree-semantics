/-
# GoI application and the identity combinator

**`app`** and **`promote`** are the operations on `Map U U` in
Abramsky--Haghverdi--Scott (2002), Proposition 4.2: application is the
execution trace after opening the function's two interfaces, while
promotion conjugates countable copies by the reflexive-object retraction.
**`app_I`** proves the identity equation for every partial injection and
any reflexive data. **`app_wire`** computes application of a two-way
interface adaptor. **`promote_injective`** proves promotion loses no
endomorphism information.

These are genuine equations on all endomorphisms, including non-total
maps; no executable-domain or finite-support hypothesis is imposed.

Not proved here. The Int category and the general AHS02 Proposition 4.2
are not formalized. This module proves only the I equation of AHS02
Definition 3.4; it does not claim a BCI algebra, LCA, PCA, or comparison
with tree application. Further exponential equations are in the next module.
-/
import TreeCalculus.PinjLcaGoI

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {B : Type w}

/-- Transport an endomorphism into the image of an embedding. -/
def transport (e : Map A B) (f : Map A A) : Map B B :=
  comp (comp (dagger e) f) e

/-- Opening an encoded operation cancels the reflexive retraction. -/
theorem transport_open (e : Map A B) (h : comp e (dagger e) = id A) (f : Map A A) :
    comp (comp e (transport e f)) (dagger e) = f := by
  simp only [transport, comp_assoc]
  rw [← comp_assoc e (dagger e), h, id_comp, comp_id]

/-- Promotion along any split embedding is injective on endomorphisms. -/
theorem transport_injective (e : Map A B) (h : comp e (dagger e) = id A)
    {f g : Map A A} (eq : transport e f = transport e g) : f = g := by
  have := congrArg (fun k => comp (comp e k) (dagger e)) eq
  simpa only [transport_open e h] using this

/-- Execution-order version of AHS02 Proposition 4.2's application formula. -/
def app (r : ReflexiveData U (bangObj U)) (f g : Map U U) : Map U U :=
  trace (comp (comp (comp r.tensorEmbed f) (dagger r.tensorEmbed)) (sum (id U) g))

/-- AHS02 Proposition 4.2's unary operation on endomorphisms. -/
def promote (r : ReflexiveData U (bangObj U)) (f : Map U U) : Map U U :=
  transport r.copiesEmbed (bang f)

/-- Countable copies reflect equality of arbitrary partial injections. -/
theorem bang_injective {f g : Map A B} (h : bang f = bang g) : f = g := by
  apply ext
  intro a b
  have e := congrArg (fun k => k.rel (0, a) (0, b)) h
  simpa [bang, prod, id] using (Iff.of_eq e)

/-- Distinct endomorphisms remain distinct after GoI promotion. -/
theorem promote_injective (r : ReflexiveData U (bangObj U)) {f g : Map U U}
    (h : promote r f = promote r g) : f = g :=
  bang_injective (transport_injective r.copiesEmbed r.copies_retract h)

/-- Package a two-interface operation as an endomorphism of the reflexive object. -/
def encode (r : ReflexiveData U (bangObj U)) (f : Map (U ⊕ U) (U ⊕ U)) : Map U U :=
  transport r.tensorEmbed f

/-- Application of an encoded operation is its feedback against the argument. -/
theorem app_encode (r : ReflexiveData U (bangObj U))
    (f : Map (U ⊕ U) (U ⊕ U)) (g : Map U U) :
    app r (encode r f) g = trace (comp f (sum (id U) g)) := by
  unfold app encode
  rw [transport_open r.tensorEmbed r.tensor_retract]

/-- Generalized yanking, with possibly partial maps on both crossed wires. -/
theorem trace_cross (p : Map A U) (q : Map U B) :
    trace (comp (sum p q) (sumSwap U B)) = comp p q := by
  apply ext
  intro a b
  constructor
  · rintro ⟨us, h⟩
    cases h with
    | direct h =>
      obtain ⟨y, hp, he⟩ := h
      cases y with
      | inl u => cases he
      | inr b => exact False.elim hp
    | @step _ u us h hu =>
      obtain ⟨y, hp, he⟩ := h
      cases y with
      | inr b => exact False.elim hp
      | inl v =>
        have eq : v = u := Sum.inr.inj he
        subst v
        cases hu with
        | direct h =>
          obtain ⟨y, hq, he⟩ := h
          cases y with
          | inl v => exact False.elim hq
          | inr c =>
            have eq : c = b := Sum.inl.inj he
            subst c
            exact ⟨u, hp, hq⟩
        | step h _ =>
          obtain ⟨y, hq, he⟩ := h
          cases y with
          | inl v => exact False.elim hq
          | inr c => cases he
  · rintro ⟨u, hp, hq⟩
    exact ⟨[u], .step ⟨.inl u, hp, rfl⟩ (.direct ⟨.inr b, hq, rfl⟩)⟩

/-- A partial interface embedding, traversed in both directions. -/
def wire (r : ReflexiveData U (bangObj U)) (e : Map U U) : Map U U :=
  encode r (comp (sum e (dagger e)) (sumSwap U U))

/-- Applying an interface adaptor conjugates its argument by that adaptor. -/
theorem app_wire (r : ReflexiveData U (bangObj U)) (e x : Map U U) :
    app r (wire r e) x = comp (comp e x) (dagger e) := by
  rw [wire, app_encode, comp_assoc, ← Monoidal.swap_naturality x (id U),
    ← comp_assoc, sum_comp, comp_id, trace_cross]

/-- AHS02's identity combinator (Proposition 4.2, Figure 6). -/
def combI (r : ReflexiveData U (bangObj U)) : Map U U := encode r (sumSwap U U)

/-- The I equation of AHS02 Definition 3.4, for all endomorphisms. -/
theorem app_I (r : ReflexiveData U (bangObj U)) (x : Map U U) : app r (combI r) x = x := by
  rw [combI, app_encode, ← Monoidal.swap_naturality x (id U)]
  exact (trace_cross x (id U)).trans (comp_id x)

end TreeCalculus.Pinj.Lca
