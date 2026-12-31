/-
# Full forward and backward structural simulation of the six interactions

**`R.forward`** maps every textual fragment interaction to one Ix interaction
with a related reduct. **`R.backward`** reflects every Ix interaction from a
representative, retaining the actual rule and both canonical parent names.
All three constructors are covered for both duplicators and erasers.

Not proved here. Literal equality of textual normal forms or a literal
textual diamond is not inferred from graph equality. A primitive graph
shortcut and general unpolarized textual readback are not defined.
-/
import TreeCalculus.IxPolarSimCopy
import TreeCalculus.IxPolarSimErase

namespace TreeCalculus.Ix.Polar

/-- Every textual interaction is simulated by one Ix interaction under `R`. -/
theorem R.forward {N N' : INet.Net} {M : Net netsSignature} (hr : R N M)
    (hs : INet.Step N N') : ∃ M', Step netsTable M M' ∧ R N' M' := by
  cases hs with
  | dup hn ht => exact hr.dup_forward hn ht
  | era hn ht => exact hr.era_forward hn ht

/-- Reflect the particular Ix firing, including its exact canonical reduct. -/
theorem R.backward {N : INet.Net} {M M' : Net netsSignature} (hr : R N M)
    (hs : Step netsTable M M') : ∃ N', INet.Step N N' ∧ R N' M' := by
  obtain ⟨ν, ha, hw, _, _⟩ := hr.named
  cases hs with
  | fire hmem hl hright hj ho =>
    rcases named_step_cases ν ha hw hmem ⟨hl, hright, hj, ho⟩ with
      ⟨n, t, hn, ht, ea, eb, er⟩ | ⟨n, t, hn, ht, ea, eb, er⟩
    · subst ea eb er
      exact ⟨_, .dup hn ht, hr.fireDup hn ht ν ha hw⟩
    · subst ea eb er
      exact ⟨_, .era hn ht, hr.fireEra hn ht ν ha hw⟩

end TreeCalculus.Ix.Polar
