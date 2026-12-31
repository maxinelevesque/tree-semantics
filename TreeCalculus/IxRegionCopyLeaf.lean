/-
# Exact generic copying at a leaf and the local copy contract

`CopyAt` states contextual copying with exact constructor volume, two
disjoint outputs, and exact support replacement. **`copy_leaf_local`**
constructs its leaf case in either standard cell enumeration. External
wires, the interface and scalar loops are retained.

Not proved here. Recursive copying at stems and forks is assembled in the
following modules. No pending computation or whole-program evaluator is
simulated here.
-/
import TreeCalculus.IxRegionRules

namespace TreeCalculus.Ix.Region

variable {S : Signature} {C : Constructors S} {R : Resources C}

/-- The exact local copy contract, with the actual table in its run. -/
def CopyAt (R : Resources C) (T : Table S) (t : Tree) : Prop :=
  ∀ (N : Net S) (d : Name) (ns : List Name) (q₀ q₁ : Port),
    WF N → N.agents d = some R.dup → Region C N (.principal d) t ns →
    (d :: ns).Nodup → q₀ ≠ q₁ →
    N.wire q₀ = some (.auxiliary d 0) → N.wire q₁ = some (.auxiliary d 1) →
    (∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) →
    ∃ G ns₀ ns₁, Steps T N (volume t) G ∧
      Region C G q₀ t ns₀ ∧ Region C G q₁ t ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁)

/-- The context-general leaf case of copying, with both result regions and
all support, framing, freshness, and scalar obligations discharged. -/
theorem copy_leaf_local {T : Table S} {layout : Bool}
    (hT : ResourceShape T R layout) (hW : WellFormed T) (N : Net S) (d : Name) (ns : List Name) (q₀ q₁ : Port)
    (hwf : WF N) (hd : N.agents d = some R.dup)
    (hr : Region C N (.principal d) .leaf ns)
    (hq₀ : N.wire q₀ = some (.auxiliary d 0))
    (hq₁ : N.wire q₁ = some (.auxiliary d 1))
    (hout : ∀ a ∈ d :: ns, q₀.owner ≠ some a ∧ q₁.owner ≠ some a) :
    ∃ G ns₀ ns₁, Steps T N 1 G ∧
      Region C G q₀ .leaf ns₀ ∧ Region C G q₁ .leaf ns₁ ∧ (ns₀ ++ ns₁).Nodup ∧
      LocalChange N G (d :: ns) (ns₀ ++ ns₁) := by
  cases hr.shape with
  | @leaf q b hwire hkind =>
    have hpa : (N.agents d).isSome := by rw [hd]; rfl
    have hen : Enabled N (copying R layout .leaf) d b := ⟨hd, hkind, hwire, .inl (by cases layout <;> exact R.dup_leaf)⟩
    have hwr : (copying R layout .leaf).WellFormed := hW _ (hT.copy_mem .leaf)
    have out₀ : ¬ (q₀.owner = some d ∨ q₀.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).1, (hout b (by simp)).1⟩
    have out₁ : ¬ (q₁.owner = some d ∨ q₁.owner = some b) := by
      exact not_or.mpr ⟨(hout d (by simp)).2, (hout b (by simp)).2⟩
    have old₀ : N.wire ((copying R layout .leaf).oldAux d b 0) = some q₀ := by
      cases layout <;> simpa [Rule.oldAux, copying, leafCopyRule, copyRule, R.arity_dup] using hwf.wiring.reverse hq₀
    have old₁ : N.wire ((copying R layout .leaf).oldAux d b 1) = some q₁ := by
      cases layout <;> simpa [Rule.oldAux, copying, leafCopyRule, copyRule, R.arity_dup] using hwf.wiring.reverse hq₁
    have new₀ := Lazy.boundary_to_cell hwf hwr hen (i := 0) (k := 0) (j := 0)
      (by cases layout <;> simp [copying, leafCopyRule, copyRule, R.arity_dup, C.arity_leaf]) old₀ (by cases layout <;> simp [copying, leafCopyRule, copyRule, wireOf]) out₀
    have new₁ := Lazy.boundary_to_cell hwf hwr hen (i := 1) (k := 1) (j := 0)
      (by cases layout <;> simp [copying, leafCopyRule, copyRule, R.arity_dup, C.arity_leaf]) old₁ (by cases layout <;> simp [copying, leafCopyRule, copyRule, wireOf]) out₁
    have loopEq : (fire N (copying R layout .leaf) d b).loops = N.loops := by
      apply Lazy.no_loops_external hwf hwr hen (by cases layout <;> rfl)
      intro i hi
      have hi' : i < 2 := by
        cases layout <;>
          simpa [copying, leafCopyRule, copyRule, R.arity_dup, C.arity_leaf] using hi
      have ei : i = 0 ∨ i = 1 := by omega
      rcases ei with rfl | rfl
      · exact ⟨q₀, old₀, out₀⟩
      · exact ⟨q₁, old₁, out₁⟩
    refine ⟨fire N (copying R layout .leaf) d b, [.made d b 0], [.made d b 1],
      .step (hen.step (hT.copy_mem .leaf)) (.refl _), ?_, ?_, ?_, ?_⟩
    · refine ⟨.leaf new₀ ?_, by simp, ?_⟩
      · cases layout <;> exact fire_agents_created N (copying R _ .leaf) d b 0
      · intro c hc
        have he : c = .made d b 0 := by simpa using hc
        subst c
        exact Lazy.owner_not_allocated hwf hpa (by rw [hq₀]; rfl) 0
    · refine ⟨.leaf new₁ ?_, by simp, ?_⟩
      · cases layout <;> exact fire_agents_created N (copying R _ .leaf) d b 1
      · intro c hc
        have he : c = .made d b 1 := by simpa using hc
        subst c
        exact Lazy.owner_not_allocated hwf hpa (by rw [hq₁]; rfl) 1
    · simp
    · have hl := Lazy.fire_local_change hwf hwr hen loopEq
      have heNames : Lazy.allocated (copying R layout .leaf) d b = [.made d b 0, .made d b 1] := by cases layout <;> rfl
      rw [heNames] at hl
      exact hl


end TreeCalculus.Ix.Region
