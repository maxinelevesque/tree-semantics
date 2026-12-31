/-
# Replugging the boundaries of the three eraser rules

`erasePlugs` describes each constructor auxiliary's reconnection to the
principal of its new eraser. **`erase_plugMap`** computes endpoint
replacement, and **`fire_epsilon_replug`** follows every old wire through
that replacement, including auxiliary adjacency inside the fired pair.

Not proved here. This module describes Ix surgery; the identification of
these endpoints with relocated textual edges is a separate obligation.
-/
import TreeCalculus.IxPolarSimSurgery

namespace TreeCalculus.Ix.Polar

/-- The constructor's arity, excluding ports at use sites. -/
def eraseArity : INet.W → Nat
  | .stem _ => 1
  | .fork _ _ => 2
  | _ => 0

/-- Each erased constructor auxiliary is replaced by its child eraser principal. -/
def erasePortMap (t : INet.W) (a b : Name) (p : Port) : Port :=
  match p with
  | .auxiliary c i => if c = b ∧ i < eraseArity t then .principal (.made a b i) else p
  | _ => p

/-- Explicit plugs in the left-to-right order used by the Ix firing. -/
def erasePlugs (t : INet.W) (a b : Name) : List (BoundaryPlug Socket) :=
  (List.range (eraseArity t)).map fun i =>
    ⟨.port (.auxiliary b i), .boundary i, .port (.principal (.made a b i))⟩

/-- The plug list uses precisely the eraser rule's boundary enumeration. -/
theorem erase_plugJoins (t : INet.W) (a b : Name) :
    plugJoins (erasePlugs t a b) = (epsilonRule t).joins a b := by
  cases t <;> rfl

/-- Following plugs replaces exactly the erased constructor's valid auxiliaries. -/
theorem erase_plugMap (t : INet.W) (a b : Name) (p : Port) :
    plugMap (erasePlugs t a b) (.port p) = .port (erasePortMap t a b p) := by
  cases t <;> cases p <;>
    simp [erasePlugs, eraseArity, List.range_succ, plugMap, erasePortMap]
  all_goals
    rename_i c i
    by_cases hc : c = b
    · subst hc
      cases i with
      | zero => simp
      | succ i => cases i with
        | zero => simp
        | succ i => simp
    · simp [hc]

/-- An old wire survives eraser surgery with both boundary endpoints replaced. -/
theorem fire_epsilon_replug {M : Net netsSignature} (hm : WF M)
    {t : INet.W} {a b : Name} (he : Enabled M (epsilonRule t) a b)
    {p q : Port} (hpq : M.wire p = some q)
    (hout : ¬ ((erasePortMap t a b p).owner = some a ∨
      (erasePortMap t a b p).owner = some b)) :
    (fire M (epsilonRule t) a b).wire (erasePortMap t a b p) =
      some (erasePortMap t a b q) := by
  apply fire_replug_wire hm (netsTable_wellFormed _ (epsilonRule_mem t)) he
    (erasePlugs t a b) (erase_plugJoins t a b) ?_ ?_ ?_ hpq
    (erase_plugMap t a b p) (erase_plugMap t a b q) hout
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    cases t with
    | leaf => cases hi'
    | port m c => cases hi'
    | stem w =>
      have ei : i = 0 := by change i < 1 at hi'; omega
      subst i
      rfl
    | fork u v =>
      have ei : i = 0 ∨ i = 1 := by change i < 2 at hi'; omega
      rcases ei with rfl | rfl <;> rfl
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    constructor <;> simp
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, i, rfl, rfl, rfl⟩

end TreeCalculus.Ix.Polar
