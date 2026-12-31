/-
# Finite base-named presentations for the eager tree signature

`baseStore` assigns consecutive base names to a list of kinds, and `basePorts`
enumerates all their ports. **`baseNet_wf`** turns a linear, exactly covering
finite edge list into a well-formed net, including finite support and tidiness.
This small construction interface supports the compiler without changing the
general interaction-net substrate.

Not proved here. No interaction or evaluation simulation is asserted. The
wire-list coverage and linearity premises must be discharged by the compiler.
-/
import TreeCalculus.IxTree

namespace TreeCalculus.Ix.TC

/-- A finite agent store, starting at base name `start`. -/
def baseStore : List Kind → Nat → Name → Option Kind
  | [], _, _ => none
  | k :: ks, start, n =>
    if n = .base start then some k else baseStore ks (start + 1) n

/-- Every port of one base-named cell, principal first. -/
def cellPorts (k : Kind) (start : Nat) : List Port :=
  .principal (.base start) ::
    (List.range (treeSig.arity k)).map (Port.auxiliary (.base start))

/-- Enumerate all ports of a consecutive finite list of cells. -/
def basePorts : List Kind → Nat → List Port
  | [], _ => []
  | k :: ks, start => cellPorts k start ++ basePorts ks (start + 1)

theorem baseStore_bound {ks : List Kind} {start : Nat} {n : Name} {k : Kind}
    (h : baseStore ks start n = some k) :
    ∃ i, n = .base i ∧ start ≤ i ∧ i < start + ks.length := by
  induction ks generalizing start with
  | nil => cases h
  | cons c cs ih =>
    simp only [baseStore] at h
    split at h
    · rename_i he
      exact ⟨start, he, Nat.le_refl _, by simp⟩
    · obtain ⟨i, hn, hl, hu⟩ := ih h
      exact ⟨i, hn, by omega, by simp only [List.length_cons]; omega⟩

theorem baseStore_support (ks : List Kind) (start : Nat) (n : Name) :
    (baseStore ks start n).isSome ↔
      n ∈ (List.range' start ks.length).map Name.base := by
  induction ks generalizing start with
  | nil => simp [baseStore]
  | cons k ks ih =>
    by_cases he : n = .base start
    · simp [baseStore, he, List.range'_succ]
    · simpa [baseStore, he, List.range'_succ] using ih (start + 1)

theorem mem_cellPorts (k : Kind) (start : Nat) (p : Port) :
    p ∈ cellPorts k start ↔
      p = .principal (.base start) ∨
      ∃ j, p = .auxiliary (.base start) j ∧ j < treeSig.arity k := by
  simp [cellPorts, List.mem_map, eq_comm, and_comm]

theorem cellPorts_nodup (k : Kind) (start : Nat) : (cellPorts k start).Nodup := by
  cases k <;> simp [cellPorts, treeSig, List.range_succ]

theorem basePorts_owner {ks : List Kind} {start : Nat} {p : Port}
    (h : p ∈ basePorts ks start) :
    ∃ i, p.owner = some (.base i) ∧ start ≤ i ∧ i < start + ks.length := by
  induction ks generalizing start with
  | nil => cases h
  | cons k ks ih =>
    rcases List.mem_append.mp h with hc | ht
    · rcases (mem_cellPorts k start p).mp hc with rfl | ⟨j, rfl, _⟩
      · exact ⟨start, rfl, Nat.le_refl _, by simp⟩
      · exact ⟨start, rfl, Nat.le_refl _, by simp⟩
    · obtain ⟨i, hp, hl, hu⟩ := ih ht
      exact ⟨i, hp, by omega, by simp only [List.length_cons]; omega⟩

theorem basePorts_nodup (ks : List Kind) (start : Nat) :
    (basePorts ks start).Nodup := by
  induction ks generalizing start with
  | nil => exact .nil
  | cons k ks ih =>
    rw [basePorts, List.nodup_append]
    refine ⟨cellPorts_nodup k start, ih _, ?_⟩
    intro p hc q ht he
    subst q
    obtain ⟨i, hp, hl, _⟩ := basePorts_owner ht
    rcases (mem_cellPorts k start p).mp hc with rfl | ⟨j, rfl, _⟩ <;>
      simp only [Port.owner, Option.some.injEq, Name.base.injEq] at hp <;> omega

theorem basePorts_coverage (ks : List Kind) (start : Nat) (p : Port) :
    p ∈ basePorts ks start ↔
      match p with
      | .principal n => (baseStore ks start n).isSome
      | .auxiliary n j => ∃ k, baseStore ks start n = some k ∧ j < treeSig.arity k
      | .free _ => False := by
  induction ks generalizing start with
  | nil => cases p <;> simp [basePorts, baseStore]
  | cons k ks ih =>
    have absent : baseStore ks (start + 1) (.base start) = none := by
      cases h : baseStore ks (start + 1) (.base start) with
      | none => rfl
      | some c =>
        obtain ⟨i, he, hl, _⟩ := baseStore_bound h
        simp only [Name.base.injEq] at he
        omega
    cases p with
    | principal n =>
      by_cases he : n = .base start
      · subst n
        simp [basePorts, mem_cellPorts, ih, baseStore]
      · simp [basePorts, mem_cellPorts, ih, baseStore, he]
    | auxiliary n j =>
      by_cases he : n = .base start
      · subst n
        simp [basePorts, mem_cellPorts, ih, baseStore, absent]
      · simp [basePorts, mem_cellPorts, ih, baseStore, he]
    | free i => simp [basePorts, mem_cellPorts, ih]

/-- A finite edge-list presentation with one free output and no scalar loops. -/
def baseNet (ks : List Kind) (links : List (Port × Port)) : Net treeSig where
  agents := baseStore ks 0
  wire := wireOf links
  interface := 1
  loops := 0

/-- A permutation certificate of exact linear coverage gives all `WF` fields. -/
theorem baseNet_wf (ks : List Kind) (links : List (Port × Port))
    (h : (wireEnds links).Perm (.free 0 :: basePorts ks 0)) : WF (baseNet ks links) := by
  constructor
  · exact ⟨(List.range' 0 ks.length).map Name.base, baseStore_support ks 0⟩
  · apply wireOf_valid
    apply h.nodup_iff.mpr
    refine List.nodup_cons.mpr ⟨?_, basePorts_nodup ks 0⟩
    intro hp
    obtain ⟨i, he, _, _⟩ := basePorts_owner hp
    cases he
  · intro p
    change (wireOf links p).isSome ↔ HasPort (baseNet ks links) p
    rw [wireOf_support]
    rw [h.mem_iff]
    cases p with
    | principal n =>
      rw [List.mem_cons]
      constructor
      · rintro (he | hp)
        · cases he
        · exact (basePorts_coverage ks 0 (.principal n)).mp hp
      · intro hp
        exact Or.inr ((basePorts_coverage ks 0 (.principal n)).mpr hp)
    | auxiliary n j =>
      rw [List.mem_cons]
      constructor
      · rintro (he | hp)
        · cases he
        · exact (basePorts_coverage ks 0 (.auxiliary n j)).mp hp
      · intro hp
        exact Or.inr ((basePorts_coverage ks 0 (.auxiliary n j)).mpr hp)
    | free i => simp [HasPort, baseNet, basePorts_coverage, Nat.lt_one_iff]
  · intro a b ha hb hab
    obtain ⟨i, hi⟩ := List.mem_map.mp ((baseStore_support ks 0 a).mp ha)
    obtain ⟨j, hj⟩ := List.mem_map.mp ((baseStore_support ks 0 b).mp hb)
    rcases hi with ⟨_, rfl⟩
    rcases hj with ⟨_, rfl⟩
    simpa [Name.ancestors] using hab

end TreeCalculus.Ix.TC
