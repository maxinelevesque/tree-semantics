/-
# LTC constructor regions and exact resource runs

**`constructors`**, **`resources`** and **`resource_shape`** instantiate the
generic region machinery with the existing LTC signature and its actual
child-first resource rules. **`copy_value`** and **`erase_value`** construct
contextual W1 runs with exact constructor volume and support replacement.
`valueTerm` interprets the structural readback as an LTC normal term;
**`output_normal`** and **`output_readback`** give the no-garbage endpoint API.

LTC is Zya's design [disp], `docs/interaction-nets/disp-ic.md` §3.1.
The net table, generic resource machinery and proofs are independent.

Not proved here. An arbitrary `StrictEval` derivation is not yet composed
through all nine dispatches. Constructor regions represent already evaluated
values; their existence for a general compiled computation is not assumed.
-/
import TreeCalculus.IxRegionCopy
import TreeCalculus.IxRegionErase
import TreeCalculus.LtcNetEval

namespace TreeCalculus.Ltc.Interaction

/-- The three LTC producer kinds, selected by their auxiliary arities [disp]. -/
def constructors : Ix.Region.Constructors signature :=
  ⟨.leaf, .stem, .fork, rfl, rfl, rfl⟩

/-- The independent LTC table's explicit duplicator and eraser. -/
def resources : Ix.Region.Resources constructors where
  dup := .dup
  erase := .erase
  arity_dup := rfl
  arity_erase := rfl
  dup_leaf := by intro h; cases h
  dup_stem := by intro h; cases h
  dup_fork := by intro h; cases h
  erase_leaf := by intro h; cases h
  erase_stem := by intro h; cases h
  erase_fork := by intro h; cases h

/-- The literal LTC table has the six generic child-first resource rules. -/
theorem resource_shape : Ix.Region.ResourceShape table resources true := by decide

/-- Interpret a structural constructor tree as a normal LTC term [disp]. -/
def valueTerm : Tree → Tm
  | .leaf => .L
  | .stem t => .A .L (valueTerm t)
  | .fork t u => .A (.A .L (valueTerm t)) (valueTerm u)

/-- The structural readback always denotes an LTC normal form [disp]. -/
theorem valueTerm_nf (t : Tree) : Nf (valueTerm t) := by
  induction t with
  | leaf => exact .leaf
  | stem t ih => exact .stem ih
  | fork t u iht ihu => exact .fork iht ihu

/-- Structural constructor volume is precisely the LTC literal-node size. -/
theorem valueTerm_size (t : Tree) : size (valueTerm t) = Ix.Region.volume t := by
  induction t with
  | leaf => rfl
  | stem t ih => simp only [valueTerm, size, Ix.Region.volume, Ix.TC.treeSize] at ih ⊢; omega
  | fork t u iht ihu =>
    simp only [valueTerm, size, Ix.Region.volume, Ix.TC.treeSize] at iht ihu ⊢
    omega

/-- Generic regions over the LTC signature. -/
abbrev ValueRegion := Ix.Region.Region constructors

/-- A complete result has exactly its constructor support, one port and no loops. -/
abbrev Output := Ix.Region.Output constructors

/-- Read constructor structure, then interpret it as an LTC term [disp]. -/
def readback (N : Ix.Net signature) (fuel : Nat) (q : Ix.Port) : Option Tm :=
  (Ix.Region.readback constructors N fuel q).map valueTerm

/-- All LTC rule consumers differ from every selected producer. -/
theorem left_not_constructor : ∀ r ∈ table,
    r.left ≠ constructors.leaf ∧ r.left ≠ constructors.stem ∧ r.left ≠ constructors.fork := by
  decide

/-- Exhaustive constructor output excludes every LTC interaction. -/
theorem output_normal {N : Ix.Net signature} {v : Tree} (h : Output N v) : Ix.Normal table N :=
  h.normal left_not_constructor

/-- A complete output reads back the indicated normal LTC value. -/
theorem output_readback {N : Ix.Net signature} {v : Tree} (h : Output N v)
    (fuel : Nat) (hf : Ix.Region.depth v < fuel) :
    readback N fuel (.free 0) = some (valueTerm v) := by
  obtain ⟨ns, hr, _, _, _⟩ := h
  unfold readback
  rw [hr.shape.readback fuel hf]
  rfl

/-- Contextual duplication of any already evaluated LTC value [disp]. -/
theorem copy_value (v : Tree) : Ix.Region.CopyAt resources table v :=
  Ix.Region.copy_local resource_shape table_wellFormed v

/-- Contextual erasure of any already evaluated LTC value [disp]. -/
theorem erase_value : Ix.Region.EraseSoundness resources table :=
  Ix.Region.erase_local resource_shape table_wellFormed

end TreeCalculus.Ltc.Interaction
