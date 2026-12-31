/-
# Closing the initial archive rail with an ordered cap

`ArchiveFrame` enumerates an eager net's cell ports and chooses one fresh
base name. **`closeArchive`** retains its entire ordinary wiring and adds
one inert cap, whose numbered ports connect to the corresponding archive
ports. The cap contains only a port count, not a tree, kind list, wiring
description, or canonical creation history. `compileCode` and `compileTm`
instantiate this construction on F2's preorder compiler.

This develops seam option (b): keep the fifteen computational rules and
retain ordered structural witnesses on the separate archive rail. Inserting
an inert cell into an ordinary return wire would block later principal
interactions; the cap therefore touches only archive ports.

Not proved here. A cap is not itself a preserved ordinary/archive pairing
invariant. Global labelled predecessor recovery and projection of arbitrary
runs require additional invariants. The RevTC interaction system is deferred.
-/
import TreeCalculus.IxRevHistLedger

namespace TreeCalculus.Ix.Rev.Hist

theorem history_cell_owner (n : Name) (j : Nat) : (Port.cell n j).owner = some n := by
  cases j <;> rfl

/-- Precisely the eager ports owned by present cells. -/
def CellPort (N : Net TC.treeSig) (p : Port) : Prop :=
  HasPort N p ∧ p.owner.isSome

/-- A finite, ordered archive closure; the cap name is fresh and base-named. -/
structure ArchiveFrame (N : Net TC.treeSig) where
  ports : List Port
  distinct : ports.Nodup
  covers : ∀ p, p ∈ ports ↔ CellPort N p
  positive : 0 < ports.length
  capIndex : Nat
  fresh : N.agents (.base capIndex) = none
  apart : ∀ n, (N.agents n).isSome → .base capIndex ∉ n.ancestors

/-- The archive copy of a principal or auxiliary port. -/
def archivePort (N : Net TC.treeSig) : Port → Port
  | .principal n => .auxiliary n (TC.treeSig.arity ((N.agents n).getD .L))
  | .auxiliary n i => .auxiliary n (TC.treeSig.arity ((N.agents n).getD .L) + i + 1)
  | .free i => .free i

/-- Decode just the additional archive slots of a live cell. -/
def archiveDecode (N : Net TC.treeSig) : Port → Option Port
  | .auxiliary n i => match N.agents n with
    | none => none
    | some k => if TC.treeSig.arity k ≤ i ∧ i ≤ 2 * TC.treeSig.arity k then
        some (Port.cell n (i - TC.treeSig.arity k)) else none
  | _ => none

theorem archiveDecode_archivePort {N : Net TC.treeSig} {p : Port}
    (hp : CellPort N p) : archiveDecode N (archivePort N p) = some p := by
  cases p with
  | principal n =>
    cases he : N.agents n with
    | none => simp [CellPort, HasPort, he] at hp
    | some k => simp [archivePort, archiveDecode, he, Option.getD, Port.cell] <;> omega
  | auxiliary n i =>
    obtain ⟨⟨k, hk, hi⟩, _⟩ := hp
    simp [archivePort, archiveDecode, hk, Option.getD,
      show TC.treeSig.arity k + i + 1 ≤ 2 * TC.treeSig.arity k by omega,
      show TC.treeSig.arity k + i + 1 - TC.treeSig.arity k = i + 1 by omega, Port.cell] <;> omega
  | free i => cases hp.2

theorem archiveDecode_sound {N : Net TC.treeSig} {p q : Port}
    (h : archiveDecode N p = some q) : CellPort N q ∧ archivePort N q = p := by
  cases p with
  | principal n => cases h
  | free i => cases h
  | auxiliary n i =>
    cases he : N.agents n with
    | none => simp [archiveDecode, he] at h
    | some k =>
      by_cases hi : TC.treeSig.arity k ≤ i ∧ i ≤ 2 * TC.treeSig.arity k
      · have eq : Port.cell n (i - TC.treeSig.arity k) = q := by
          simpa [archiveDecode, he, hi] using h
        subst q
        cases hj : i - TC.treeSig.arity k with
        | zero =>
          have eq : i = TC.treeSig.arity k := by omega
          subst i
          simp [CellPort, HasPort, Port.cell, Port.owner, archivePort, he, Option.getD]
        | succ j =>
          have hjk : j < TC.treeSig.arity k := by omega
          constructor
          · exact ⟨⟨k, he, hjk⟩, by simp [Port.cell, Port.owner]⟩
          · simp only [Port.cell, archivePort, he, Option.getD]
            congr 1
            omega
      · simp [archiveDecode, he, hi] at h

theorem archiveDecode_ordinary {N : Net TC.treeSig} {p : Port}
    (hp : HasPort N p) : archiveDecode N p = none := by
  cases p with
  | principal n => rfl
  | free i => rfl
  | auxiliary n i =>
    obtain ⟨k, hk, hi⟩ := hp
    simp [archiveDecode, hk, show ¬ TC.treeSig.arity k ≤ i by omega]

/-- Close all initial archive ports, preserving the eager interface and loops. -/
def closeArchive (N : Net TC.treeSig) (f : ArchiveFrame N) : Net historySig where
  agents := fun n => if n = .base f.capIndex then some (.cap f.ports.length)
    else (N.agents n).map Kind.live
  wire := fun p =>
    if p.owner = some (.base f.capIndex) then
      match p with
      | .principal _ => (f.ports[0]?).map (archivePort N)
      | .auxiliary _ i => (f.ports[i + 1]?).map (archivePort N)
      | .free _ => none
    else match archiveDecode N p with
      | some q => some (Port.cell (.base f.capIndex) (f.ports.idxOf q))
      | none => N.wire p
  interface := N.interface
  loops := N.loops

theorem ArchiveFrame.cap_absent {N : Net TC.treeSig} (f : ArchiveFrame N)
    {p : Port} (hp : HasPort N p) : p.owner ≠ some (.base f.capIndex) := by
  cases p with
  | principal n =>
    intro he
    have eq := Option.some.inj he
    subst n
    change (N.agents _).isSome at hp
    rw [f.fresh] at hp
    cases hp
  | auxiliary n i =>
    intro he
    have eq := Option.some.inj he
    subst n
    obtain ⟨k, hk, _⟩ := hp
    rw [f.fresh] at hk
    cases hk
  | free i => simp [Port.owner]

/-- Erasing archive wiring at an ordinary port gives the exact eager wire. -/
theorem closeArchive_ordinary {N : Net TC.treeSig} (f : ArchiveFrame N)
    {p : Port} (hp : HasPort N p) : (closeArchive N f).wire p = N.wire p := by
  simp only [closeArchive, ite_eq_right (f.cap_absent hp), archiveDecode_ordinary hp]

/-- The cap's slot order is explicit graph structure. -/
theorem closeArchive_cap {N : Net TC.treeSig} (f : ArchiveFrame N) (i : Nat) :
    (closeArchive N f).wire (Port.cell (.base f.capIndex) i) =
      (f.ports[i]?).map (archivePort N) := by
  cases i <;> simp [closeArchive, Port.cell, Port.owner]

/-- Every archive port points back to its unique ordered cap slot. -/
theorem closeArchive_archive {N : Net TC.treeSig} (f : ArchiveFrame N)
    {p : Port} (hp : p ∈ f.ports) :
    (closeArchive N f).wire (archivePort N p) =
      some (Port.cell (.base f.capIndex) (f.ports.idxOf p)) := by
  have hcp := (f.covers p).mp hp
  have ho : (archivePort N p).owner ≠ some (.base f.capIndex) := by
    have he : (archivePort N p).owner = p.owner := by cases p <;> rfl
    rw [he]
    exact f.cap_absent hcp.1
  simp only [closeArchive, ite_eq_right ho, archiveDecode_archivePort hcp]

/-- A compiler frame enumerates the original cell ports in preorder. -/
def codeFrame (c : TC.Code) : ArchiveFrame c.net where
  ports := TC.basePorts c.kinds 0
  distinct := TC.basePorts_nodup _ _
  covers p := by
    rw [TC.basePorts_coverage]
    cases p <;> simp [CellPort, HasPort, TC.Code.net, TC.baseNet, Port.owner] <;> rfl
  positive := by
    cases c <;> simp [TC.Code.kinds, TC.basePorts, TC.cellPorts]
  capIndex := c.kinds.length
  fresh := by
    cases he : c.net.agents (.base c.kinds.length) with
    | none => rfl
    | some k =>
      obtain ⟨i, hi, _, hu⟩ := TC.baseStore_bound he
      simp only [Name.base.injEq] at hi
      omega
  apart := by
    intro n hn hm
    cases he : c.net.agents n with
    | none => simp [he] at hn
    | some k =>
      obtain ⟨i, rfl, _, hu⟩ := TC.baseStore_bound he
      simp only [Name.ancestors, List.mem_singleton, Name.base.injEq] at hm
      omega

/-- F2's compiled circuit, with precisely one ordered archive cap. -/
def compileCode (c : TC.Code) : Net historySig := closeArchive c.net (codeFrame c)

/-- Closed tree programs use the same F2 circuit and ordinary cables. -/
def compileTm (m : TC.Tm) : Net historySig := compileCode m.code

/-- Compile a tree application with an archive cap. -/
def compile (f x : Tree) : Net historySig :=
  compileCode (.app (TC.ofTree f) (TC.ofTree x))

end TreeCalculus.Ix.Rev.Hist
