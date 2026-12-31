/-
# Superposing independent execution paths

**`trace_superposing`** proves that adding an independent partial injection
beside a feedback computation commutes with trace, with explicit sum
shuffles. An execution on the independent summand exits immediately; an
execution on the other summand follows exactly the original feedback path.
This is the superposing law of Joyal--Street--Verity (1996), for the
partial-injection execution formula of Abramsky--Haghverdi--Scott (2002).

Not proved here. Monoidal coherence diagrams or an abstract traced-category
instance; Int, the exponential data of a GoI situation, and an LCA remain
later work. No comparison with concrete interaction-net composition is made.
-/
import TreeCalculus.PinjExecution

namespace TreeCalculus.Pinj

universe u v w z t
variable {A : Type u} {B : Type v} {U : Type w} {C : Type z} {D : Type t}

/-- Swap the last two sum tags, fixing the first. -/
def shuffleTag {X : Type u} {Y : Type v} {Z : Type w} :
    ((X ⊕ Y) ⊕ Z) → ((X ⊕ Z) ⊕ Y)
  | .inl (.inl x) => .inl (.inl x)
  | .inl (.inr y) => .inr y
  | .inr z => .inl (.inr z)

/-- The composite canonical shuffle has the expected graph. -/
theorem sumShuffle_rel (x : (A ⊕ C) ⊕ U) (y : (A ⊕ U) ⊕ C) :
    (sumShuffle A C U).rel x y ↔ shuffleTag x = y := by
  rcases x with ((a | c) | u) <;> rcases y with ((b | v) | d) <;>
    simp [sumShuffle, sumAssoc, sumSwap, ofBijection, ofInjection, comp, sum, id,
      shuffleTag]

/-- Place an independent map beside execution, preserving the feedback tag. -/
def superpose (f : Map (A ⊕ U) (B ⊕ U)) (g : Map C D) :
    Map ((A ⊕ C) ⊕ U) ((B ⊕ D) ⊕ U) :=
  comp (comp (sumShuffle A C U) (sum f g)) (dagger (sumShuffle B D U))

/-- Remove the two shuffle transports from the graph. -/
theorem superpose_rel (f : Map (A ⊕ U) (B ⊕ U)) (g : Map C D) (x y) :
    (superpose f g).rel x y ↔ (sum f g).rel (shuffleTag x) (shuffleTag y) := by
  constructor
  · rintro ⟨q, ⟨p, hp, h⟩, hq⟩
    have ep := (sumShuffle_rel x p).mp hp
    have eq := (sumShuffle_rel y q).mp hq
    subst p
    subst q
    exact h
  · intro h
    exact ⟨shuffleTag y, ⟨shuffleTag x, (sumShuffle_rel _ _).mpr rfl, h⟩,
      (sumShuffle_rel _ _).mpr rfl⟩

/-- Lift an execution to the first external summand. -/
theorem Path.superpose {f : Map (A ⊕ U) (B ⊕ U)} {g : Map C D} {x b us}
    (h : Path f x (.inl b) us) :
    Path (TreeCalculus.Pinj.superpose f g)
      (match x with | .inl a => .inl (.inl a) | .inr u => .inr u)
      (.inl (.inl b)) us := by
  induction h with
  | @direct x h =>
    cases x <;> exact .direct ((superpose_rel _ _ _ _).mpr h)
  | @step x u us h _ ih =>
    cases x <;> exact .step ((superpose_rel _ _ _ _).mpr h) ih

/-- Every successful superposed path belongs to exactly its own summand. -/
theorem Path.unsuperpose {f : Map (A ⊕ U) (B ⊕ U)} {g : Map C D} {x y us}
    (h : Path (TreeCalculus.Pinj.superpose f g) x (.inl y) us) :
    match x with
    | .inl (.inl a) => ∃ b, y = .inl b ∧ Path f (.inl a) (.inl b) us
    | .inl (.inr c) => ∃ d, y = .inr d ∧ g.rel c d
    | .inr u => ∃ b, y = .inl b ∧ Path f (.inr u) (.inl b) us := by
  induction h with
  | @direct x h =>
    have hf := (superpose_rel _ _ _ _).mp h
    rcases x with ((a | c) | u)
    · cases y with
      | inl b => exact ⟨b, rfl, .direct hf⟩
      | inr d => exact False.elim hf
    · cases y with
      | inl b => exact False.elim hf
      | inr d => exact ⟨d, rfl, hf⟩
    · cases y with
      | inl b => exact ⟨b, rfl, .direct hf⟩
      | inr d => exact False.elim hf
  | @step x u us h _ ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    have hf := (superpose_rel _ _ _ _).mp h
    rcases x with ((a | c) | v)
    · exact ⟨b, rfl, .step hf hb⟩
    · exact False.elim hf
    · exact ⟨b, rfl, .step hf hb⟩

/-- Superposing an arbitrary independent partial injection commutes with trace. -/
theorem trace_superposing (f : Map (A ⊕ U) (B ⊕ U)) (g : Map C D) :
    sum (trace f) g = trace
      (comp (comp (sumShuffle A C U) (sum f g)) (dagger (sumShuffle B D U))) := by
  apply ext
  intro x y
  constructor
  · intro h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        obtain ⟨us, hp⟩ := h
        exact ⟨us, Path.superpose hp⟩
      | inr d => exact False.elim h
    | inr c =>
      cases y with
      | inl b => exact False.elim h
      | inr d => exact ⟨[], .direct ((superpose_rel f g _ _).mpr h)⟩
  · rintro ⟨us, h⟩
    have hp := Path.unsuperpose h
    cases x with
    | inl a =>
      obtain ⟨b, rfl, hb⟩ := hp
      exact ⟨us, hb⟩
    | inr c =>
      obtain ⟨d, rfl, hd⟩ := hp
      exact hd

end TreeCalculus.Pinj
