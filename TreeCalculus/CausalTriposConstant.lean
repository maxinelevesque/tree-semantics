/-
# Constant realizability predicates and their hypotheses

**`CPred.ofR_ent_iff`** preserves and reflects ordinary tree entailment
when causal time is nonempty. **`CPred.atLeast_adj_ofR`** generalizes
evaluation at zero: its hypothesis is an event below every event.
**`CPred.ofR_adj_lim`** gives the limit adjunction for nonempty time (the hypothesis
is sufficient, not necessary: the adjunction also holds for empty time, unproved here).
**`CPred.empty_entailment`** records why nonemptiness cannot be dropped.

Not proved here. A general causal order need not have a least event, so no
unconditional replacement for natural-number evaluation at zero is asserted.
No categorical completion is constructed.
-/
import TreeCalculus.CausalTriposLater

namespace TreeCalculus.Causal.Tripos

open Tree

universe u v

namespace CPred
variable {E : Type u} {T : Time E} {X : Type}

/-- An ordinary realizability predicate, held constant in causal time. -/
def ofR (φ : Tree.RPred X) : CPred T X := ⟨fun x _ a => φ x a, fun _ h => h⟩

/-- Reflection of entailment requires an actual event to inspect. -/
theorem ofR_ent_iff [Nonempty E] (φ ψ : Tree.RPred X) :
    CEnt (ofR (T := T) φ) (ofR ψ) ↔ Tree.Ent φ ψ := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x a ha => hr x (Classical.choice ‹Nonempty E›) a ha⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x _ a ha => hr x a ha⟩

/-- Evaluation at a specified event. -/
def atEvent (e : E) (φ : CPred T X) : Tree.RPred X := fun x a => φ.P x e a

/-- Evaluation is left adjoint to constants if that event is least. -/
theorem atLeast_adj_ofR (e₀ : E) (least : ∀ e, T.le e₀ e)
    (φ : CPred T X) (ψ : Tree.RPred X) :
    Tree.Ent (atEvent e₀ φ) ψ ↔ CEnt φ (ofR ψ) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x e a ha => hr x a (φ.down (least e) ha)⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, fun x a ha => hr x e₀ a ha⟩

/-- The limit retains trees realizing the predicate at every event. -/
def lim (φ : CPred T X) : Tree.RPred X := fun x a => ∀ e, φ.P x e a

/-- Evaluation determinism makes the uniform limit a right adjoint. -/
theorem ofR_adj_lim [Nonempty E] (ψ : Tree.RPred X) (φ : CPred T X) :
    CEnt (ofR ψ) φ ↔ Tree.Ent ψ (lim φ) := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, fun x a ha => ?_⟩
    obtain ⟨b, hb, _⟩ := hr x (Classical.choice ‹Nonempty E›) a ha
    refine ⟨b, hb, fun e => ?_⟩
    obtain ⟨b', hb', hp⟩ := hr x e a ha
    cases hb.det hb'
    exact hp
  · rintro ⟨r, hr⟩
    refine ⟨r, fun x e a ha => ?_⟩
    obtain ⟨b, hb, hp⟩ := hr x a ha
    exact ⟨b, hb, hp e⟩

/-- With no events uniform entailment has no constraints at all. -/
theorem empty_entailment {T : Time Empty} (φ ψ : CPred T X) : CEnt φ ψ :=
  ⟨leaf, fun _ e => nomatch e⟩

/-- Ordinary truth does not entail falsehood: empty time cannot reflect it. -/
theorem ordinary_top_not_bot :
    ¬ Tree.Ent (Tree.rtop : Tree.RPred Unit) Tree.rbot := by
  rintro ⟨r, hr⟩
  obtain ⟨_, _, hf⟩ := hr () leaf trivial
  exact hf

end CPred
end TreeCalculus.Causal.Tripos
