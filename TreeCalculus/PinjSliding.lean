/-
# Sliding feedback across an arbitrary partial injection

**`trace_sliding`** proves dinaturality for arbitrary partial injections on
feedback objects, without totality or bijectivity assumptions. The proof
moves one feedback edge at a time; its converse follows by dagger.
This is the disjoint-sum sliding law of Joyal--Street--Verity (1996), in the
partial-injection setting of Abramsky--Haghverdi--Scott (2002); see the
repository's `lit-categorical.md` sections 2.5 and 5 for bibliographic data.

Not proved here. The monoidal coherence diagrams, Int construction, a GoI
situation or the resulting linear combinatory algebra. The trace used here
records terminating paths only; infinite feedback has no external result.
-/
import TreeCalculus.PinjExecution

namespace TreeCalculus.Pinj

universe u v w z

variable {A : Type u} {B : Type v} {U : Type w} {V : Type z}

/-- Move the last half of each feedback edge to the next input. -/
theorem Path.slide {f : Map (A ⊕ U) (B ⊕ V)} {g : Map V U} {x b us}
    (h : Path (comp f (sum (id B) g)) x (.inl b) us)
    {x'} (hx : (sum (id A) g).rel x' x) :
    ∃ vs, Path (comp (sum (id A) g) f) x' (.inl b) vs := by
  induction h generalizing x' with
  | direct h =>
    obtain ⟨y, hf, hg⟩ := h
    cases y with
    | inl c =>
      have e : c = b := hg
      subst c
      exact ⟨[], .direct ⟨_, hx, hf⟩⟩
    | inr v => exact False.elim hg
  | @step x u us h _ ih =>
    obtain ⟨y, hf, hg⟩ := h
    cases y with
    | inl b => exact False.elim hg
    | inr v =>
      obtain ⟨vs, hv⟩ := ih (x' := .inr v) hg
      exact ⟨v :: vs, .step ⟨_, hx, hf⟩ hv⟩

/-- One direction of sliding, useful directly for execution witnesses. -/
theorem trace_slide_forward (f : Map (A ⊕ U) (B ⊕ V)) (g : Map V U)
    {a b} (h : (trace (comp f (sum (id B) g))).rel a b) :
    (trace (comp (sum (id A) g) f)).rel a b := by
  obtain ⟨us, hp⟩ := h
  exact Path.slide hp (show (sum (id A) g).rel (.inl a) (.inl a) from rfl)

/-- Dinaturality (sliding) for arbitrary partial injections on feedback. -/
theorem trace_sliding (f : Map (A ⊕ U) (B ⊕ V)) (g : Map V U) :
    trace (comp f (sum (id B) g)) = trace (comp (sum (id A) g) f) := by
  apply ext
  intro a b
  constructor
  · exact trace_slide_forward f g
  · intro h
    have hr : (trace (comp (dagger f) (sum (id A) (dagger g)))).rel b a := by
      have hd : (dagger (trace (comp (sum (id A) g) f))).rel b a := h
      simpa only [trace_dagger, dagger_comp, dagger_sum, dagger_id] using hd
    have hs := trace_slide_forward (dagger f) (dagger g) hr
    have hd : (dagger (trace (comp f (sum (id B) g)))).rel b a := by
      simpa only [trace_dagger, dagger_comp, dagger_sum, dagger_id] using hs
    exact hd

end TreeCalculus.Pinj
