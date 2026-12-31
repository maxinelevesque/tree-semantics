/-
# The five-agent duplicator/eraser signature and polarized rules

`NetsKind` has the three constructors L/S/F, duplicator delta and eraser
epsilon, corresponding to the agents described in `Nets.lean`. The six
rules in **`netsTable`** copy or erase a constructor and propagate consumers
to its children. Kernel decisions prove linear RHS coverage, determinism
and port polarization. **`netsTable_covers`** covers every opposite-principal
pair. **`nets_step_invariant`** specializes generic polarity preservation.

Not proved here. This is the interaction-rule signature, not a translation
of `INet.Net`. `INet.WF` and `INet.Valid` do not ensure finite support or
linear use of duplicator outputs. No finite linear fragment preservation,
one-step simulation relation, transfer of `copy_tree` or `short_sound`, or
literal `INet.diamond` is asserted. A simulation would transfer interaction
counts and normal forms up to its naming relation; literal equality of textual
nets requires a separate argument.
-/
import TreeCalculus.IxPolarPreserve

namespace TreeCalculus.Ix.Polar

/-- The five agents of the textual constructor/duplicator/eraser fragment. -/
inductive NetsKind where
  | leaf | stem | fork | delta | epsilon
  deriving DecidableEq, Repr

/-- Constructor arities 0/1/2, binary duplicator and nullary eraser. -/
def netsSignature : Signature where
  Kind := NetsKind
  arity := fun | .leaf => 0 | .stem => 1 | .fork => 2 | .delta => 2 | .epsilon => 0
  kindDecEq := inferInstance

/-- Constructors produce at principals and consume at auxiliaries;
duplicators and erasers consume at principals, duplicators produce at outputs. -/
def netsAssignment : Assignment netsSignature where
  principal := fun | .leaf | .stem | .fork => true | .delta | .epsilon => false
  auxiliary := fun k _ => match k with | .delta => true | _ => false

/-- Copy a leaf to the two duplicator outputs. -/
def netsDeltaLeaf : Rule netsSignature where
  left := .delta
  right := .leaf
  rhs := ⟨[.leaf, .leaf], [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0)], 0⟩

/-- Copy a stem and put one duplicator on its child. -/
def netsDeltaStem : Rule netsSignature where
  left := .delta
  right := .stem
  rhs := ⟨[.stem, .stem, .delta],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0),
     (.boundary 2, .cell 2 0), (.cell 0 1, .cell 2 1), (.cell 1 1, .cell 2 2)], 0⟩

/-- Copy a fork and put a duplicator on each child, preserving child order. -/
def netsDeltaFork : Rule netsSignature where
  left := .delta
  right := .fork
  rhs := ⟨[.fork, .fork, .delta, .delta],
    [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0),
     (.boundary 2, .cell 2 0), (.boundary 3, .cell 3 0),
     (.cell 0 1, .cell 2 1), (.cell 1 1, .cell 2 2),
     (.cell 0 2, .cell 3 1), (.cell 1 2, .cell 3 2)], 0⟩

/-- Erase a leaf. -/
def netsEpsilonLeaf : Rule netsSignature where
  left := .epsilon
  right := .leaf
  rhs := ⟨[], [], 0⟩

/-- Erase a stem and propagate the eraser to its child. -/
def netsEpsilonStem : Rule netsSignature where
  left := .epsilon
  right := .stem
  rhs := ⟨[.epsilon], [(.boundary 0, .cell 0 0)], 0⟩

/-- Erase a fork and propagate an eraser to each child. -/
def netsEpsilonFork : Rule netsSignature where
  left := .epsilon
  right := .fork
  rhs := ⟨[.epsilon, .epsilon], [(.boundary 0, .cell 0 0), (.boundary 1, .cell 1 0)], 0⟩

/-- The six constructor interactions, all oriented consumer first. -/
def netsTable : Table netsSignature :=
  [netsDeltaLeaf, netsDeltaStem, netsDeltaFork,
    netsEpsilonLeaf, netsEpsilonStem, netsEpsilonFork]

/-- Every RHS covers every valid port exactly once. -/
theorem netsTable_wellFormed : WellFormed netsTable := by decide

/-- At most one rule covers each unordered pair. -/
theorem netsTable_deterministic : Deterministic netsTable := by decide

/-- The port-level check includes principal and every RHS link polarity. -/
theorem netsTable_checked : TableChecked netsAssignment netsTable := by decide

/-- The executable checker accepts this nonempty six-rule example. -/
theorem netsTable_check : tableCheck netsAssignment netsTable = true := by decide

/-- All same-kind symmetry obligations are vacuous: no self-rule is present. -/
theorem netsTable_selfSymmetric : SelfSymmetric netsTable := by decide

/-- Every sink-principal kind interacts with every source-principal kind. -/
theorem netsTable_covers : Covers netsAssignment netsTable := by
  intro α β hα hβ
  cases α <;> cases β <;>
    simp_all [netsAssignment]
  · exact ⟨netsDeltaLeaf, by decide, rfl, rfl⟩
  · exact ⟨netsDeltaStem, by decide, rfl, rfl⟩
  · exact ⟨netsDeltaFork, by decide, rfl, rfl⟩
  · exact ⟨netsEpsilonLeaf, by decide, rfl, rfl⟩
  · exact ⟨netsEpsilonStem, by decide, rfl, rfl⟩
  · exact ⟨netsEpsilonFork, by decide, rfl, rfl⟩

/-- Actual constructor-fragment interactions preserve port polarity. -/
theorem nets_step_invariant {ι : Nat → Bool} {N M : Net netsSignature}
    (hw : WF N) (hn : Invariant netsAssignment ι N) (hs : Step netsTable N M) :
    Invariant netsAssignment ι M :=
  step_invariant netsTable_wellFormed netsTable_checked hw hn hs

/-- On polarized well-formed nets this table has no stuck active pairs. -/
theorem nets_normal_iff {ι : Nat → Bool} {N : Net netsSignature}
    (hw : WF N) (hn : Invariant netsAssignment ι N) :
    Normal netsTable N ↔ ¬ ∃ a b, ActivePair N a b :=
  normal_iff_no_activePair netsTable_covers hw hn

/-- A duplicator meeting a leaf with its two outputs at free sink ports. -/
def netsCopyLeaf : Net netsSignature where
  agents := fun n => if n = .base 0 then some .delta else if n = .base 1 then some .leaf else none
  wire := wireOf [(.principal (.base 0), .principal (.base 1)),
    (.auxiliary (.base 0) 0, .free 0), (.auxiliary (.base 0) 1, .free 1)]
  interface := 2
  loops := 0

/-- The small polarized example satisfies all W1 net invariants. -/
theorem netsCopyLeaf_wf : WF netsCopyLeaf := by
  have present : ∀ n, (netsCopyLeaf.agents n).isSome ↔ n = .base 0 ∨ n = .base 1 := by
    intro n
    by_cases h₀ : n = .base 0 <;> by_cases h₁ : n = .base 1 <;>
      simp [netsCopyLeaf, h₀, h₁] <;> rfl
  constructor
  · exact ⟨[.base 0, .base 1], fun n => by simpa using present n⟩
  · exact wireOf_valid (by decide)
  · intro p
    cases p with
    | principal n =>
      by_cases h₀ : n = .base 0 <;> by_cases h₁ : n = .base 1 <;>
        simp [netsCopyLeaf, HasPort, wireOf_support, wireEnds, h₀, h₁] <;> rfl
    | auxiliary n i =>
      by_cases h₀ : n = .base 0 <;> by_cases h₁ : n = .base 1 <;>
        simp [netsCopyLeaf, HasPort, wireOf_support, wireEnds, h₀, h₁, netsSignature] <;> omega
    | free i => simp [netsCopyLeaf, HasPort, wireOf_support, wireEnds] <;> omega
  · intro a b ha hb hab
    rcases (present a).1 ha with rfl | rfl <;>
      rcases (present b).1 hb with rfl | rfl <;> simp_all [Name.ancestors]

/-- Its three wires all join source to sink, checked by kernel reduction. -/
theorem netsCopyLeaf_invariant : Invariant netsAssignment (fun _ => false) netsCopyLeaf :=
  wireOf_opposite _ _ (by decide)

/-- The example has an actual enabled interaction. -/
theorem netsCopyLeaf_step : Step netsTable netsCopyLeaf
    (fire netsCopyLeaf netsDeltaLeaf (.base 0) (.base 1)) :=
  .fire (by decide) (by decide) (by decide) (by decide) (.inl (by decide))

/-- Generic preservation applies to this nonempty, enabled port graph. -/
theorem netsCopyLeaf_reduct_invariant : Invariant netsAssignment (fun _ => false)
    (fire netsCopyLeaf netsDeltaLeaf (.base 0) (.base 1)) :=
  nets_step_invariant netsCopyLeaf_wf netsCopyLeaf_invariant netsCopyLeaf_step

end TreeCalculus.Ix.Polar
