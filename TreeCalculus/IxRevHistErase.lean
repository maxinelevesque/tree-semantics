/-
# Erasing the archive rail of a compiled input

`erase` removes caps and records, restricts live agents to their ordinary
ports, and retains the free interface and scalar count.
**`erase_closeArchive`** proves exact erasure of a well-formed initial archive
closure. **`erase_compileTm`** and **`erase_compile`** identify the result with
F2's actual compiler, including its wiring. `RailClosed` states the separate
condition that ordinary wires stay on the ordinary rail.

Not proved here. Erasure is not yet proved to commute with an arbitrary
history firing. Preservation of `RailClosed`, same-length eager projection
of history runs, and the global record-labelled loop lemma remain open.
RevTC is deferred.
-/
import TreeCalculus.IxRevHistCompileWF

namespace TreeCalculus.Ix.Rev.Hist

def liveKind : Option Kind → Option TC.Kind
  | some (.live k) => some k
  | _ => none

/-- Test the ordinary ports of live cells and the original free interface. -/
def ordinary (N : Net historySig) : Port → Bool
  | .principal n => (liveKind (N.agents n)).isSome
  | .auxiliary n i => match liveKind (N.agents n) with
    | some k => decide (i < TC.treeSig.arity k)
    | none => false
  | .free i => decide (i < N.interface)

/-- Drop the archive agents and slots; retain every ordinary edge verbatim. -/
def erase (N : Net historySig) : Net TC.treeSig where
  agents := fun n => liveKind (N.agents n)
  wire := fun p => if ordinary N p then N.wire p else none
  interface := N.interface
  loops := N.loops

theorem ordinary_iff (N : Net historySig) (p : Port) :
    ordinary N p = true ↔ HasPort (erase N) p := by
  cases p with
  | principal n => rfl
  | free i => simp [ordinary, HasPort, erase]
  | auxiliary n i =>
    cases hk : liveKind (N.agents n) with
    | none => simp [ordinary, hk, HasPort, erase]
    | some k =>
      change (match liveKind (N.agents n) with
        | some k => decide (i < TC.treeSig.arity k)
        | none => false) = true ↔ ∃ l, liveKind (N.agents n) = some l ∧ i < TC.treeSig.arity l
      rw [hk, decide_eq_true_eq]
      constructor
      · intro hi; exact ⟨k, rfl, hi⟩
      · rintro ⟨l, hl, hi⟩
        have he := Option.some.inj hl
        exact he ▸ hi

theorem closeArchive_liveKind {N : Net TC.treeSig} (f : ArchiveFrame N) (n : Name) :
    liveKind ((closeArchive N f).agents n) = N.agents n := by
  by_cases hn : n = .base f.capIndex
  · subst n
    simp [closeArchive, liveKind, f.fresh] <;> rfl
  · cases hk : N.agents n <;> simp [closeArchive, liveKind, hn, hk] <;> rfl

theorem closeArchive_ordinary_iff {N : Net TC.treeSig} (f : ArchiveFrame N) (p : Port) :
    ordinary (closeArchive N f) p = true ↔ HasPort N p := by
  rw [ordinary_iff]
  cases p with
  | principal n =>
    change (liveKind ((closeArchive N f).agents n)).isSome = true ↔ (N.agents n).isSome = true
    rw [closeArchive_liveKind]
    exact Iff.rfl
  | auxiliary n i =>
    change (∃ k, liveKind ((closeArchive N f).agents n) = some k ∧ i < TC.treeSig.arity k) ↔ _
    rw [closeArchive_liveKind]
    exact Iff.rfl
  | free i => exact Iff.rfl

/-- **Archive compilation erases to the exact source net.** -/
theorem erase_closeArchive {N : Net TC.treeSig} (hw : WF N) (f : ArchiveFrame N) :
    erase (closeArchive N f) = N := by
  apply Net.ext'
  · exact closeArchive_liveKind f
  · intro p
    change (if ordinary (closeArchive N f) p then (closeArchive N f).wire p else none) = _
    by_cases hp : ordinary (closeArchive N f) p = true
    · rw [ite_eq_left hp]
      exact closeArchive_ordinary f ((closeArchive_ordinary_iff f p).mp hp)
    · rw [ite_eq_right hp]
      exact (hw.wire_none_of_noPort p (fun h => hp ((closeArchive_ordinary_iff f p).mpr h))).symm
  · rfl
  · rfl

theorem erase_compileCode (c : TC.Code) : erase (compileCode c) = c.net :=
  erase_closeArchive c.net_wf (codeFrame c)

theorem erase_compileTm (m : TC.Tm) : erase (compileTm m) = TC.compileTm m :=
  erase_compileCode _

theorem erase_compile (f x : Tree) : erase (compile f x) = TC.compile f x :=
  erase_compileCode _

/-- A physical separation condition, independent of reachability or simulation. -/
def RailClosed (N : Net historySig) : Prop :=
  ∀ p q, ordinary N p = true → N.wire p = some q → ordinary N q = true

theorem closeArchive_railClosed {N : Net TC.treeSig} (hw : WF N) (f : ArchiveFrame N) :
    RailClosed (closeArchive N f) := by
  intro p q hp hpq
  have hport := (closeArchive_ordinary_iff f p).mp hp
  rw [closeArchive_ordinary f hport] at hpq
  exact (closeArchive_ordinary_iff f q).mpr
    ((hw.coverage q).mp (by rw [hw.wiring.reverse hpq]; rfl))

end TreeCalculus.Ix.Rev.Hist
