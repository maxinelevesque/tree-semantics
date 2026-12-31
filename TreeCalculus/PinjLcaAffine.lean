/-
# The weakening combinator for GoI partial injections

**`app_K_any`** proves `K · x · y = x` for all endomorphisms; hence
**`app_K`** proves equation 4 of Abramsky--Haghverdi--Scott (2002),
Definition 3.4, `K · x · !y = x`. In this sum-style model the unused
interface is the empty partial injection. This is the vanishing component
`f_K` in AHS02 Proposition 4.2, Figure 9. The proof identifies the first
application with a map supported on its left interface, whose trace is
independent of the discarded argument.

Not proved here. The B, C, W and F equations, the general Int construction,
a full LCA and its induced PCA remain unproved. The stronger affine K
identity does not supply contraction of arbitrary endomorphisms.
-/
import TreeCalculus.PinjLcaCombinators

namespace TreeCalculus.Pinj.Lca

universe u v w
variable {U : Type u} {A : Type v} {B : Type w}

/-- The nowhere-defined partial injection. -/
def zero (A : Type v) (B : Type w) : Map A B where
  rel _ _ := False
  functional h := False.elim h
  injective h := False.elim h

/-- Include just the result interface in a function's two interfaces. -/
def leftPort (U : Type u) : Map U (U ⊕ U) :=
  ofInjection Sum.inl (fun h => Sum.inl.inj h)

/-- Inclusion and partial projection isolate precisely the left summand. -/
theorem left_supported (x : Map U U) :
    comp (comp (dagger (leftPort U)) x) (leftPort U) = sum x (zero U U) := by
  apply ext
  intro a b
  cases a <;> cases b <;> simp [leftPort, zero, sum, comp, dagger, ofInjection]

/-- An independent feedback summand has no effect on the external map. -/
theorem trace_sum (f : Map A B) (g : Map U U) : trace (sum f g) = f := by
  apply ext
  intro a b
  constructor
  · rintro ⟨us, h⟩
    cases h with
    | direct h => exact h
    | step h _ => exact False.elim h
  · intro h
    exact ⟨[], .direct h⟩

/-- Weakening disconnects the argument interface of the returned function. -/
def combK (r : ReflexiveData U (bangObj U)) : Map U U :=
  wire r (comp (dagger r.tensorEmbed) (dagger (leftPort U)))

/-- The first application stores the value exclusively on the result interface. -/
theorem app_K_first (r : ReflexiveData U (bangObj U)) (x : Map U U) :
    app r (combK r) x = encode r (sum x (zero U U)) := by
  rw [combK, app_wire, sandwich_comp, dagger_dagger, left_supported]
  rfl

/-- The stronger affine weakening law for the sum-style PInj model. -/
theorem app_K_any (r : ReflexiveData U (bangObj U)) (x y : Map U U) :
    app r (app r (combK r) x) y = x := by
  rw [app_K_first, app_encode, sum_comp, comp_id, trace_sum]

/-- Weakening, equation 4 of AHS02 Definition 3.4. -/
theorem app_K (r : ReflexiveData U (bangObj U)) (x y : Map U U) :
    app r (app r (combK r) x) (promote r y) = x := app_K_any r x (promote r y)

end TreeCalculus.Pinj.Lca
