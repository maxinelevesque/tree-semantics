/-
# Decidable standard resource rules for constructor signatures

`Resources` selects an arity-two duplicator and nullary eraser, distinct
from the three constructors. `copyRule` supports both constructor-first
and child-first cell enumeration. `erasing` propagates one eraser to
each child. **`ResourceShape`** is a decidable finite table predicate:
the six specified rules must occur literally in the table. Extra rules
are allowed. Enumeration affects creation names, so both layouts are explicit.

Not proved here. The predicate supplies no normalization theorem by itself.
It does not recognize every isomorphic presentation of a resource rule.
Constructor arities beyond zero, one and two are not treated.
-/
import TreeCalculus.IxRegionFrame

namespace TreeCalculus.Ix.Region

/-- Resource kinds with exactly the standard arities and distinct principals. -/
structure Resources {S : Signature} (C : Constructors S) where
  dup : S.Kind
  erase : S.Kind
  arity_dup : S.arity dup = 2
  arity_erase : S.arity erase = 0
  dup_leaf : dup ≠ C.leaf
  dup_stem : dup ≠ C.stem
  dup_fork : dup ≠ C.fork
  erase_leaf : erase ≠ C.leaf
  erase_stem : erase ≠ C.stem
  erase_fork : erase ≠ C.fork

/-- The three permitted constructor arities. -/
inductive Tag where
  | leaf | stem | fork
  deriving DecidableEq

variable {S : Signature} {C : Constructors S}

/-- Select a constructor kind by its shape. -/
def constructor (C : Constructors S) : Tag → S.Kind
  | .leaf => C.leaf
  | .stem => C.stem
  | .fork => C.fork

private abbrev CP := RPort.cell
private abbrev BP := RPort.boundary

/-- Canonical copying rules. `false` lists output constructors first (F2);
`true` lists recursive duplicators first (the LTC table). -/
def copyRule (R : Resources C) : Bool → Tag → Rule S
  | _, .leaf => ⟨R.dup, C.leaf, ⟨[C.leaf, C.leaf],
      [(BP 0, CP 0 0), (BP 1, CP 1 0)], 0⟩, []⟩
  | false, .stem => ⟨R.dup, C.stem, ⟨[C.stem, C.stem, R.dup],
      [(BP 0, CP 0 0), (BP 1, CP 1 0), (BP 2, CP 2 0),
       (CP 0 1, CP 2 1), (CP 1 1, CP 2 2)], 0⟩, []⟩
  | false, .fork => ⟨R.dup, C.fork, ⟨[C.fork, C.fork, R.dup, R.dup],
      [(BP 0, CP 0 0), (BP 1, CP 1 0), (BP 2, CP 2 0), (BP 3, CP 3 0),
       (CP 0 1, CP 2 1), (CP 1 1, CP 2 2),
       (CP 0 2, CP 3 1), (CP 1 2, CP 3 2)], 0⟩, []⟩
  | true, .stem => ⟨R.dup, C.stem, ⟨[R.dup, C.stem, C.stem],
      [(CP 0 0, BP 2), (CP 0 1, CP 1 1), (CP 0 2, CP 2 1),
       (CP 1 0, BP 0), (CP 2 0, BP 1)], 0⟩, []⟩
  | true, .fork => ⟨R.dup, C.fork, ⟨[R.dup, R.dup, C.fork, C.fork],
      [(CP 0 0, BP 2), (CP 1 0, BP 3), (CP 0 1, CP 2 1),
       (CP 0 2, CP 3 1), (CP 1 1, CP 2 2), (CP 1 2, CP 3 2),
       (CP 2 0, BP 0), (CP 3 0, BP 1)], 0⟩, []⟩

/-- The alternative leaf list order used in LTC, with the same wire function. -/
def leafCopyRule (R : Resources C) (layout : Bool) : Rule S :=
  if layout then
    ⟨R.dup, C.leaf, ⟨[C.leaf, C.leaf], (if layout then [(CP 0 0, BP 0), (CP 1 0, BP 1)]
       else [(BP 0, CP 0 0), (BP 1, CP 1 0)]), 0⟩, []⟩
  else copyRule R false .leaf

/-- Match literal cell and wire enumeration in the selected standard layout. -/
def copying (R : Resources C) (layout : Bool) : Tag → Rule S
  | .leaf => ⟨R.dup, C.leaf, (leafCopyRule R layout).rhs, []⟩
  | .stem => ⟨R.dup, C.stem, (copyRule R layout .stem).rhs, []⟩
  | .fork => ⟨R.dup, C.fork, (copyRule R layout .fork).rhs, []⟩

/-- An eraser propagates to precisely the constructor's children. -/
def erasing (R : Resources C) (layout : Bool) : Tag → Rule S
  | .leaf => ⟨R.erase, C.leaf, ⟨[], [], 0⟩, []⟩
  | .stem => ⟨R.erase, C.stem, ⟨[R.erase], (if layout then [(CP 0 0, BP 0)] else [(BP 0, CP 0 0)]), 0⟩, []⟩
  | .fork => ⟨R.erase, C.fork, ⟨[R.erase, R.erase],
      (if layout then [(CP 0 0, BP 0), (CP 1 0, BP 1)]
       else [(BP 0, CP 0 0), (BP 1, CP 1 0)]), 0⟩, []⟩

/-- A finite, decidable check for the six standard copy/erase entries. -/
def ResourceShape (T : Table S) (R : Resources C) (layout : Bool) : Prop :=
  copying R layout .leaf ∈ T ∧ copying R layout .stem ∈ T ∧
  copying R layout .fork ∈ T ∧ erasing R layout .leaf ∈ T ∧
  erasing R layout .stem ∈ T ∧ erasing R layout .fork ∈ T

instance (T : Table S) (R : Resources C) (layout : Bool) :
    Decidable (ResourceShape T R layout) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem ResourceShape.copy_mem {T : Table S} {R : Resources C} {layout : Bool}
    (h : ResourceShape T R layout) (tag : Tag) : copying R layout tag ∈ T := by
  cases tag
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

theorem ResourceShape.erase_mem {T : Table S} {R : Resources C} {layout : Bool}
    (h : ResourceShape T R layout) (tag : Tag) : erasing R layout tag ∈ T := by
  cases tag
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

/-- Output constructor position in a standard copying body. -/
def rootIndex (layout : Bool) (tag : Tag) (i : Nat) : Nat :=
  match layout, tag with
  | true, .stem => i + 1
  | true, .fork => i + 2
  | _, _ => i

/-- Recursive duplicator position in a standard copying body. -/
def childIndex (layout : Bool) (i : Nat) : Nat := if layout then i else i + 2

end TreeCalculus.Ix.Region
