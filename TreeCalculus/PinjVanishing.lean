/-
# Eliminating two feedback interfaces in either order

**`trace_vanishing_sum`** proves nested vanishing: hiding `V` and then `U`
is the same partial injection as hiding `U ⊕ V` at once, with the explicit
sum associators. Paths are expanded by concatenation and compressed by
accumulating each consecutive run through `V` into one inner trace edge.
This is the second vanishing law of Joyal--Street--Verity (1996), for the
execution formula of Abramsky--Haghverdi--Scott (2002).

Not proved here. Commutation of two concrete interaction-net firings: that
requires a comparison of the net's wire composition with these paths.
Monoidal coherence, Int, exponentials and a GoI situation are also absent.
-/
import TreeCalculus.PinjExecution

namespace TreeCalculus.Pinj

universe u v w z
variable {A : Type u} {B : Type v} {U : Type w} {V : Type z}

/-- Concatenate at an internal endpoint, recording the intervening visit. -/
theorem Path.append {f : Map (A ⊕ U) (B ⊕ U)} {x u y us vs}
    (h : Path f x (.inr u) us) (k : Path f (.inr u) y vs) :
    Path f x y (us ++ u :: vs) := by
  induction h with
  | direct h => exact .step h k
  | step h _ ih => exact .step h ih

/-- Reassociate the external interface and the two feedback tags. -/
def flatten (f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)) :
    Map (A ⊕ (U ⊕ V)) (B ⊕ (U ⊕ V)) :=
  comp (comp (dagger (sumAssoc A U V)) f) (sumAssoc B U V)

/-- The underlying tag change of the sum associator. -/
def assocTag {X : Type u} {Y : Type v} {Z : Type w} :
    ((X ⊕ Y) ⊕ Z) → (X ⊕ (Y ⊕ Z))
  | .inl (.inl x) => .inl x
  | .inl (.inr y) => .inr (.inl y)
  | .inr z => .inr (.inr z)

/-- The graph of reassociation at arbitrary endpoints. -/
theorem flatten_rel (f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)) (x y) :
    (TreeCalculus.Pinj.flatten f).rel (assocTag x) (assocTag y) ↔ f.rel x y := by
  constructor
  · rintro ⟨q, ⟨p, hp, hf⟩, hq⟩
    have ep : x = p := by
      apply (sumAssoc A U V).injective
      · exact (show (sumAssoc A U V).rel x (assocTag x) from rfl)
      · exact hp
    have eq : q = y := (sumAssoc B U V).injective hq rfl
    subst p
    subst q
    exact hf
  · intro h
    exact ⟨y, ⟨x, rfl, h⟩, rfl⟩

/-- Expand an inner path, replacing every `V` visit by its right tag. -/
theorem Path.flatten {f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)} {x y vs}
    (h : Path f x y vs) :
    Path (TreeCalculus.Pinj.flatten f) (assocTag x) (assocTag y) (vs.map Sum.inr) := by
  induction h with
  | direct h => exact .direct ((flatten_rel f _ _).mpr h)
  | step h _ ih => exact .step ((flatten_rel f _ _).mpr h) ih

/-- Expand all inner executions occurring in an outer feedback path. -/
theorem Path.flatten_nested {f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)} {x b us}
    (h : Path (trace f) x (.inl b) us) :
    ∃ ws, Path (TreeCalculus.Pinj.flatten f) (assocTag (.inl x)) (.inl b) ws := by
  induction h with
  | direct h =>
    obtain ⟨vs, hv⟩ := h
    exact ⟨_, (Path.flatten hv)⟩
  | @step x u us h _ ih =>
    obtain ⟨vs, hv⟩ := h
    obtain ⟨ws, hw⟩ := ih
    exact ⟨_, Path.append (Path.flatten hv) hw⟩

/-- Compress a flattened path. At a `V` input, accept an accumulated inner
prefix; at an external or `U` input, produce an outer path immediately. -/
theorem Path.unflatten {f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)} {x b ws}
    (h : Path (TreeCalculus.Pinj.flatten f) x (.inl b) ws) :
    match x with
    | .inl a => ∃ us, Path (trace f) (.inl a) (.inl b) us
    | .inr (.inl u) => ∃ us, Path (trace f) (.inr u) (.inl b) us
    | .inr (.inr v) => ∀ s vs, Path f (.inl s) (.inr v) vs →
        ∃ us, Path (trace f) s (.inl b) us := by
  induction h with
  | @direct x h =>
    cases x with
    | inl a =>
      exact ⟨[], .direct ⟨[], .direct ((flatten_rel f _ _).mp h)⟩⟩
    | inr uv =>
      cases uv with
      | inl u =>
        exact ⟨[], .direct ⟨[], .direct ((flatten_rel f _ _).mp h)⟩⟩
      | inr v =>
        intro s vs hp
        exact ⟨[], .direct ⟨_, Path.snoc hp ((flatten_rel f _ _).mp h)⟩⟩
  | @step x uv ws h _ ih =>
    cases uv with
    | inl u =>
      obtain ⟨us, hu⟩ := ih
      cases x with
      | inl a =>
        exact ⟨u :: us, .step ⟨[], .direct ((flatten_rel f _ _).mp h)⟩ hu⟩
      | inr uv =>
        cases uv with
        | inl v =>
          exact ⟨u :: us, .step ⟨[], .direct ((flatten_rel f _ _).mp h)⟩ hu⟩
        | inr v =>
          intro s vs hp
          exact ⟨u :: us, .step ⟨_, Path.snoc hp ((flatten_rel f _ _).mp h)⟩ hu⟩
    | inr v =>
      cases x with
      | inl a => exact ih (.inl a) [] (.direct ((flatten_rel f _ _).mp h))
      | inr uv =>
        cases uv with
        | inl u => exact ih (.inr u) [] (.direct ((flatten_rel f _ _).mp h))
        | inr u =>
          intro s vs hp
          exact ih s _ (Path.snoc hp ((flatten_rel f _ _).mp h))

/-- Vanishing for a sum of two feedback objects, with explicit associators. -/
theorem trace_vanishing_sum (f : Map ((A ⊕ U) ⊕ V) ((B ⊕ U) ⊕ V)) :
    trace (trace f) = trace
      (comp (comp (dagger (sumAssoc A U V)) f) (sumAssoc B U V)) := by
  apply ext
  intro a b
  constructor
  · rintro ⟨us, h⟩
    exact Path.flatten_nested h
  · rintro ⟨ws, h⟩
    exact Path.unflatten h

end TreeCalculus.Pinj
