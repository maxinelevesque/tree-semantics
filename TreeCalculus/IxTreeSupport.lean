/-
# Exact finite support after a tree-table interaction

`nextSupport` filters the consumed pair and appends the canonical RHS names.
**`fire_support_exact`** proves that this explicit list is exactly the new
agent support, given an exact old support and `WF`. It retains the list as
data so finite execution certificates can compute their complete support.

Not proved here. This support calculation does not describe the result wires,
establish readback, or construct copy, erase, or application simulations.
-/
import TreeCalculus.IxTree

namespace TreeCalculus.Ix.TC

/-- The finite support update performed by one firing. -/
def nextSupport (ns : List Name) (r : Rule treeSig) (a b : Name) : List Name :=
  ns.filter (fun c => decide (c ≠ a ∧ c ≠ b)) ++
    (List.range r.rhs.kinds.length).map (Name.made a b)

/-- The support list is explicit, rather than hidden behind finite existence. -/
theorem fire_support_exact {N : Net treeSig} (hw : WF N) {ns : List Name}
    (hs : ∀ c, (N.agents c).isSome ↔ c ∈ ns) {r : Rule treeSig} {a b : Name}
    (ha : (N.agents a).isSome) (c : Name) :
    ((fire N r a b).agents c).isSome ↔ c ∈ nextSupport ns r a b := by
  constructor
  · intro hc
    rcases fire_present_cases hc with ⟨hca, hcb, hp⟩ | ⟨k, rfl, hk⟩
    · apply List.mem_append_left
      exact List.mem_filter.mpr ⟨(hs c).mp hp, by simp [hca, hcb]⟩
    · apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨k, List.mem_range.mpr ?_, rfl⟩
      by_cases hlt : k < r.rhs.kinds.length
      · exact hlt
      · have he : r.rhs.kinds[k]? = none := List.getElem?_eq_none (by omega)
        rw [he] at hk
        cases hk
  · intro hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨hc, he⟩ := List.mem_filter.mp hc
      have hne : c ≠ a ∧ c ≠ b := by simpa using he
      have hp := (hs c).mpr hc
      rw [fire_agents_old hw ha hp hne.1 hne.2]
      exact hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
      rw [fire_agents_created]
      rw [List.getElem?_eq_getElem (List.mem_range.mp hk)]
      rfl

end TreeCalculus.Ix.TC
