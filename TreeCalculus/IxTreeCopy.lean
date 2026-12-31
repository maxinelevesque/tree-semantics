/-
# Context-general duplication of a leaf region

**`copy_leaf_local`** proves the leaf case of `CopySoundness`: a duplicator
facing a leaf produces two distinct leaf regions in one interaction, with
exact support replacement, preserved external wires, and unchanged loops.
The surrounding net and names are unrestricted.

Not proved here. Structural copying of stems and forks is assembled in
`IxTreeCopyAll`; this module proves only the leaf case. Application simulation
is assembled separately in `IxTreeApplication`.
-/
import TreeCalculus.IxTreeLocal

namespace TreeCalculus.Ix.TC

/-- The context-general leaf case of copying, with both result regions and
all support, framing, freshness, and scalar obligations discharged. -/
theorem copy_leaf_local (N : Net treeSig) (d : Name) (ns : List Name) (q₀ q₁ : Port)
    (hwf : WF N) (hd : N.agents d = some .D)
    (hr : Region N (.principal d) .leaf ns)
    (hq₀ : N.wire q₀ = some (.auxiliary d 0))
    (hq₁ : N.wire q₁ = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) :
    ∃ G ns₀ ns₁, Steps eagerTable N 1 G ∧
      Region G q₀ .leaf ns₀ ∧ Region G q₁ .leaf ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁) := by
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have hpa : (N.agents d).isSome := by rw [hd]; rfl
    have hen : Enabled N ruleDL d b := ⟨hd, hkind, hwire, .inl (by decide)⟩
    have hwr : ruleDL.WellFormed := eagerTable_wellFormed ruleDL (by decide)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire (ruleDL.oldAux d b 0) = some q₀ := by
      simpa [Rule.oldAux, ruleDL, treeSig] using hwf.wiring.reverse hq₀
    have old₁ : N.wire (ruleDL.oldAux d b 1) = some q₁ := by
      simpa [Rule.oldAux, ruleDL, treeSig] using hwf.wiring.reverse hq₁
    have new₀ := fire_boundary_to_cell hwf hwr hen (i := 0) (k := 0) (j := 0)
      (by decide) old₀ (by decide) out₀
    have new₁ := fire_boundary_to_cell hwf hwr hen (i := 1) (k := 1) (j := 0)
      (by decide) old₁ (by decide) out₁
    have loopEq : (fire N ruleDL d b).loops = N.loops := by
      apply fire_no_loops hwf hwr hen (by decide)
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨q₀, old₀, out₀⟩
        · exact ⟨q₁, old₁, out₁⟩
      · intro i hi
        have hi' : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
        rcases hi' with rfl | rfl
        · exact ⟨0, 0, by decide⟩
        · exact ⟨1, 0, by decide⟩
    refine ⟨fire N ruleDL d b, [.made d b 0], [.made d b 1],
      .step (hen.step (by decide)) (.refl _), ?_, ?_, ?_, ?_⟩
    · refine ⟨.leaf new₀ ?_, by simp, ?_⟩
      · exact fire_agents_created N ruleDL d b 0
      · intro c hc
        have he : c = .made d b 0 := by simpa using hc
        subst c
        exact owner_not_created hwf hpa (by rw [hq₀]; rfl) 0
    · refine ⟨.leaf new₁ ?_, by simp, ?_⟩
      · exact fire_agents_created N ruleDL d b 1
      · intro c hc
        have he : c = .made d b 1 := by simpa using hc
        subst c
        exact owner_not_created hwf hpa (by rw [hq₁]; rfl) 1
    · simp
    · have hl := fire_localChange hwf hwr hen loopEq
      have heNames : createdNames ruleDL d b = [.made d b 0, .made d b 1] := rfl
      rw [heNames] at hl
      exact hl


end TreeCalculus.Ix.TC
