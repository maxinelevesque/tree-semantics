/-
# Socket simulations preserve finite composition and its scalars

**`Wire.sim_compose`** transports a finite composition along an injective
map of sockets. The target may contain additional disconnected components;
only equality on the mapped sockets is required. Both the observed wiring
and the exact number of newly closed loops are preserved. `compose_none`
records that finite composition cannot create support at an absent socket.

Not proved here. The common socket space for two net firings and its
projection back to live ports are constructed separately.
-/
import TreeCalculus.IxWirePerm

namespace TreeCalculus.Ix.Wire

/-- An injective observation of a wire store inside a larger store. -/
def Sim {P Q : Type} (f : P → Q) (w : Wire P) (v : Wire Q) : Prop :=
  ∀ p, v (f p) = (w p).map f

private theorem option_map_if {P Q : Type} (f : P → Q) (c : Prop) [Decidable c]
    (x y : Option P) : (if c then x else y).map f = if c then x.map f else y.map f := by
  by_cases h : c <;> simp [h]

/-- One join respects an injective observation, including the loop scalar. -/
theorem sim_glue {P Q : Type} [DecidableEq P] [DecidableEq Q]
    (f : P → Q) (inj : ∀ p q, f p = f q → p = q)
    {w : Wire P} {v : Wire Q} (h : Sim f w v) (x y : P) :
    Sim f (glue w x y).1 (glue v (f x) (f y)).1 ∧
      (glue v (f x) (f y)).2 = (glue w x y).2 := by
  have eq : ∀ p q, f p = f q ↔ p = q := fun p q => ⟨inj p q, congrArg f⟩
  by_cases hxy : x = y
  · subst y; simp only [glue, ite_true]; exact ⟨h, True.intro⟩
  cases hx : w x with
  | none => simp only [glue, eq, hxy, h x, hx, Option.map_none, ite_false]; exact ⟨h, True.intro⟩
  | some p =>
    cases hy : w y with
    | none => simp only [glue, eq, hxy, h x, h y, hx, hy, Option.map_some, Option.map_none, ite_false]; exact ⟨h, True.intro⟩
    | some q =>
      constructor
      · intro z
        by_cases hpy : p = y <;>
          simp [glue, hxy, eq, h x, h y, hx, hy, hpy, h z, option_map_if]
      · by_cases hpy : p = y <;> simp [glue, hxy, eq, h x, h y, hx, hy, hpy]

/-- Finite elimination respects the observation and preserves all scalars. -/
theorem sim_compose {P Q : Type} [DecidableEq P] [DecidableEq Q]
    (f : P → Q) (inj : ∀ p q, f p = f q → p = q)
    {w : Wire P} {v : Wire Q} (h : Sim f w v) (js : List (P × P)) :
    Sim f (compose w js).1 (compose v (js.map fun e => (f e.1, f e.2))).1 ∧
      (compose v (js.map fun e => (f e.1, f e.2))).2 = (compose w js).2 := by
  induction js generalizing w v with
  | nil => exact ⟨h, rfl⟩
  | cons e js ih =>
    rcases e with ⟨x, y⟩
    obtain ⟨hg, hl⟩ := sim_glue f inj h x y
    obtain ⟨hc, hk⟩ := ih hg
    exact ⟨hc, by simp only [List.map_cons, compose, hl, hk]⟩

/-- An absent socket stays absent through all finite eliminations. -/
theorem compose_none {P : Type} [DecidableEq P] {w : Wire P} (hw : Valid w)
    {z : P} (hz : w z = none) (js : List (P × P)) : (compose w js).1 z = none := by
  induction js generalizing w with
  | nil => exact hz
  | cons e js ih => exact ih (glue_valid hw e.1 e.2) (glue_none hw hz e.1 e.2)

end TreeCalculus.Ix.Wire
