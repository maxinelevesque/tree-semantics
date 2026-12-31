/-
# Boundary replugging and internal RHS wires for all copy rules

**`fire_delta_replug`** follows an old wire through every copy boundary,
including wires between auxiliaries of the fired pair. **`fire_delta_internal`**
preserves the new edges from child duplicator outputs to copied-head auxiliaries.

Not proved here. These are graph surgery statements; textual endpoint
identification and full one-step simulation are separate obligations.
-/
import TreeCalculus.IxPolarSimEraseWire

namespace TreeCalculus.Ix.Polar

/-- Replace old duplicator outputs and old constructor children by new principals. -/
def copyPortMap (t : INet.W) (a b : Name) (p : Port) : Port :=
  match p with
  | .auxiliary c i =>
    if c = a ∧ i < 2 then .principal (.made a b i)
    else if c = b ∧ i < eraseArity t then .principal (.made a b (i + 2)) else p
  | _ => p

/-- Copy boundaries enumerate copied heads first, then child duplicators. -/
def copyPlugs (t : INet.W) (a b : Name) : List (BoundaryPlug Socket) :=
  (List.range (2 + eraseArity t)).map fun i =>
    ⟨.port ((deltaRule t).oldAux a b i), .boundary i, .port (.principal (.made a b i))⟩

theorem copy_plugJoins (t : INet.W) (a b : Name) :
    plugJoins (copyPlugs t a b) = (deltaRule t).joins a b := by
  cases t <;> rfl

theorem copy_plugMap (t : INet.W) (a b : Name) (hab : a ≠ b) (p : Port) :
    plugMap (copyPlugs t a b) (.port p) = .port (copyPortMap t a b p) := by
  cases t <;> cases p <;>
    simp [copyPlugs, eraseArity, deltaRule, netsDeltaLeaf, netsDeltaStem, netsDeltaFork,
      Rule.oldAux, netsSignature, List.range_succ, plugMap, copyPortMap]
  all_goals
    rename_i c i
    by_cases hca : c = a
    · subst c
      cases i with
      | zero => simp
      | succ i => cases i with
        | zero => simp
        | succ i => simp [hab]
    · by_cases hcb : c = b
      · subst c
        cases i with
        | zero => simp [hca]
        | succ i => cases i with
          | zero => simp [hca]
          | succ i => simp [hca]
      · simp [hca, hcb]

/-- Follow every old wire, replacing both endpoints at the copy rule boundaries. -/
theorem fire_delta_replug {M : Net netsSignature} (hm : WF M)
    {t : INet.W} {a b : Name} (he : Enabled M (deltaRule t) a b)
    {p q : Port} (hpq : M.wire p = some q)
    (hout : ¬ ((copyPortMap t a b p).owner = some a ∨
      (copyPortMap t a b p).owner = some b)) :
    (fire M (deltaRule t) a b).wire (copyPortMap t a b p) =
      some (copyPortMap t a b q) := by
  have hab := he.active.ne hm.wiring
  apply fire_replug_wire hm (netsTable_wellFormed _ (deltaRule_mem t)) he
    (copyPlugs t a b) (copy_plugJoins t a b) ?_ ?_ ?_ hpq
    (copy_plugMap t a b hab p) (copy_plugMap t a b hab q) hout
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := List.mem_range.mp hi
    cases t <;>
      simp only [eraseArity, Nat.reduceAdd] at hi' <;>
      cases i with
      | zero => rfl
      | succ i => cases i with
        | zero => rfl
        | succ i => cases i with
          | zero => first | rfl | omega
          | succ i => cases i with
            | zero => first | rfl | omega
            | succ i => omega
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    constructor
    · by_cases hj : j < netsSignature.arity (deltaRule t).left <;> simp [Rule.oldAux, hj]
    · simp
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, i, rfl, rfl, rfl⟩

/-- An internal RHS auxiliary edge is untouched by boundary socket elimination. -/
theorem fire_internal_aux_wire {M : Net netsSignature} (hm : WF M)
    {r : Rule netsSignature} {a b : Name} (hr : r.WellFormed) (he : Enabled M r a b)
    (i j u v : Nat)
    (hlink : wireOf r.rhs.links (.cell i (u + 1)) = some (.cell j (v + 1))) :
    (fire M r a b).wire (.auxiliary (.made a b i) u) =
      some (.auxiliary (.made a b j) v) := by
  have hi : initialWire M r a b (.port (.auxiliary (.made a b i) u)) =
      some (.port (.auxiliary (.made a b j) v)) := by
    simp [initialWire, createdPort, createdIndex, hlink, Rule.embed, Port.cell]
  have outside : ∀ k l, ∀ e ∈ r.joins a b,
      Socket.port (.auxiliary (.made a b k) l) ≠ e.1 ∧
      Socket.port (.auxiliary (.made a b k) l) ≠ e.2 := by
    intro k l e hem
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hem
    constructor
    · by_cases hidx : idx < netsSignature.arity r.left <;>
        simp [Rule.oldAux, hidx, Ne.symm (Name.ne_made_left a b k),
          Ne.symm (Name.ne_made_right a b k)]
    · simp
  have hc := Wire.compose_preserves (initialWire_valid hm hr he.active.left) hi
    (r.joins a b) (outside i u) (outside j v)
  simp [fire, hc, Port.owner, Ne.symm (Name.ne_made_left a b i),
    Ne.symm (Name.ne_made_right a b i)]

/-- Newly copied constructor children connect to their corresponding child duplicator outputs. -/
theorem fire_delta_internal {M : Net netsSignature} (hm : WF M)
    {t : INet.W} {a b : Name} (he : Enabled M (deltaRule t) a b)
    (i bchild : Bool) (hb : (t.child bchild).isSome) :
    (fire M (deltaRule t) a b).wire
      (.auxiliary (.made a b (if bchild then 3 else 2)) (if i then 1 else 0)) =
      some (.auxiliary (.made a b (if i then 1 else 0)) (if bchild then 1 else 0)) := by
  apply fire_internal_aux_wire hm (netsTable_wellFormed _ (deltaRule_mem t)) he
  cases t <;> cases bchild <;> cases i <;> simp [INet.W.child] at hb <;> rfl

end TreeCalculus.Ix.Polar
