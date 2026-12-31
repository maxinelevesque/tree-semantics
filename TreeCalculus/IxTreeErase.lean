/-
# Context-general erasure of a leaf region

**`erase_leaf_local`** proves the leaf case of `EraseSoundness`: an eraser
facing a leaf region removes exactly the eraser and that region in one step,
preserves every other agent and external wire, and creates no scalar loops.
The context and names are arbitrary, including canonical `made` names.

Not proved here. Structural erasure of stems and forks is proved in
`IxTreeEraseAll`; this module proves only the leaf case. Copying and application
simulation are supplied by `IxTreeCopyAll` and `IxTreeApplication`.
-/
import TreeCalculus.IxTreeSound

namespace TreeCalculus.Ix.TC

/-- The context-general leaf case of erasure, with exact support and no loops. -/
theorem erase_leaf_local (N : Net treeSig) (e : Name) (ns : List Name)
    (hwf : WF N) (he : N.agents e = some .E)
    (hr : Region N (.principal e) .leaf ns) :
    ∃ G, Steps eagerTable N 1 G ∧ LocalChange N G (e :: ns) [] := by
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have ha : (N.agents e).isSome := by rw [he]; rfl
    refine ⟨fire N ruleEL e b, .step (.fire (by decide) he hkind hwire
      (.inl (by decide))) (.refl _), ?_⟩
    constructor
    · intro c hc _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [fire]
    · intro c hc
      cases hc
    · intro c hc
      cases hc
    · intro c hc _
      have hce : c ≠ e := by intro hh; exact hc (by simp [hh])
      have hcb : c ≠ b := by intro hh; exact hc (by simp [hh])
      cases hn : N.agents c with
      | none =>
        cases hi : createdIndex e b c <;> simp [fire, hce, hcb, hi, hn, ruleEL]
      | some k =>
        rw [fire_agents_old (r := ruleEL) hwf ha (by rw [hn]; rfl) hce hcb]
        exact hn
    · intro p q hpq hp hq
      apply fire_preserves_old_wire hwf (eagerTable_wellFormed ruleEL (by decide)) ha hpq
      · rintro (hh | hh)
        · exact hp e (by simp) hh
        · exact hp b (by simp) hh
      · rintro (hh | hh)
        · exact hq e (by simp) hh
        · exact hq b (by simp) hh
    · rfl
    · simp [fire, ruleEL, Rule.joins, treeSig, Wire.compose]

end TreeCalculus.Ix.TC
