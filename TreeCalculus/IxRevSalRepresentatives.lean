/-
# Actual reductions representing alpha-class reductions

**`Step.alpha_compatible_target`** lets a primitive reduction use any
alpha-equivalent target, moving its source by alpha equivalence. Together
with source compatibility, this yields **`AlphaStep.source_iff`** and
**`AlphaStep.target_iff`**: either displayed endpoint can be chosen as an
actual representative. **`alphaStronglyUpwardConfluent_iff`** reduces the
strict alpha-class diamond of [Sal18, Definition 2] to actual one-step peaks
with a literally common target. The two incoming arms still close up to alpha.

Not proved here. The actual peak-closing obligation is not discharged for
reversible systems. Propositions 1–2 and 4–6 and the main equivalence remain
open beyond the explicitly proved cases in the other modules.
-/
import TreeCalculus.IxRevSalSubst

namespace TreeCalculus.Ix.Rev.Sal

/-- Well-formedness is independent of internal names and equation order. -/
theorem Configuration.Alpha.wf {c d : Configuration S} (h : c.Alpha d)
    (hc : c.WF) : d.WF := by
  obtain ⟨π, _, he⟩ := h
  exact he.wf (Configuration.wf_rename π hc)

/-- Actual reduction can use any alpha-equivalent target representative. -/
theorem Step.alpha_compatible_target {T : List (Rule S)} {c d d' : Configuration S}
    (h : Step T c d) (hd : d.Alpha d') :
    ∃ c', c.Alpha c' ∧ Step T c' d' := by
  obtain ⟨π, hf, he⟩ := hd
  refine ⟨c.rename π.toFun, ⟨π, ?_, .refl _⟩,
    (h.rename π).equiv (.refl _) he⟩
  intro n hn
  exact hf n ((h.free_iff n).mp hn)

/-- A quotient reduction has an actual representative at its displayed source. -/
theorem AlphaStep.source_iff {T : List (Rule S)} {c d : Configuration S} :
    AlphaStep T c d ↔ ∃ d', Step T c d' ∧ d'.Alpha d := by
  constructor
  · rintro ⟨a, b, ha, hs, hb⟩
    obtain ⟨d', hd', he⟩ := hs.alpha_compatible ha.symm
    exact ⟨d', hd', he.symm.trans hb⟩
  · rintro ⟨d', hs, hd⟩
    exact ⟨c, d', .refl _, hs, hd⟩

/-- A quotient reduction has an actual representative at its displayed target. -/
theorem AlphaStep.target_iff {T : List (Rule S)} {c d : Configuration S} :
    AlphaStep T c d ↔ ∃ c', c.Alpha c' ∧ Step T c' d := by
  constructor
  · rintro ⟨a, b, ha, hs, hb⟩
    obtain ⟨c', hc', hs'⟩ := hs.alpha_compatible_target hb
    exact ⟨c', ha.trans hc', hs'⟩
  · rintro ⟨c', hc, hs⟩
    exact ⟨c', d, hc, hs, .refl _⟩

/-- Free labels are well-defined on reduction between alpha classes. -/
theorem AlphaStep.free_iff {T : List (Rule S)} {c d : Configuration S}
    (h : AlphaStep T c d) (n : Nat) : c.Free n ↔ d.Free n := by
  obtain ⟨a, b, ha, hs, hb⟩ := h
  exact (ha.free_iff n).trans ((hs.free_iff n).trans (hb.free_iff n))

/-- It suffices to close actual peaks with one chosen common target.
The closing reductions are strict one-step reductions on alpha classes. -/
theorem alphaStronglyUpwardConfluent_iff (T : List (Rule S)) :
    AlphaStronglyUpwardConfluent T ↔
      ∀ c₁ c₂ c : Configuration S, Step T c₁ c → Step T c₂ c →
        ∃ b, AlphaStep T b c₁ ∧ AlphaStep T b c₂ := by
  constructor
  · intro h c₁ c₂ c h₁ h₂
    exact h c₁ c₂ c ⟨c₁, c, .refl _, h₁, .refl _⟩
      ⟨c₂, c, .refl _, h₂, .refl _⟩
  · intro h c₁ c₂ c h₁ h₂
    obtain ⟨a, ha, hsa⟩ := AlphaStep.target_iff.mp h₁
    obtain ⟨b, hb, hsb⟩ := AlphaStep.target_iff.mp h₂
    obtain ⟨p, hp₁, hp₂⟩ := h a b c hsa hsb
    exact ⟨p, (AlphaStep.congr (.refl p) ha.symm).mp hp₁,
      (AlphaStep.congr (.refl p) hb.symm).mp hp₂⟩

/-- The original literal diamond implies the diamond on alpha classes.
This preserves the phase-a API while providing the intended class semantics. -/
theorem StronglyUpwardConfluent.alpha {T : List (Rule S)}
    (h : StronglyUpwardConfluent T) : AlphaStronglyUpwardConfluent T := by
  apply (alphaStronglyUpwardConfluent_iff T).mpr
  intro c₁ c₂ c h₁ h₂
  obtain ⟨b, hb₁, hb₂⟩ := h c₁ c₂ c h₁ h₂
  exact ⟨b, ⟨b, c₁, .refl _, hb₁, .refl _⟩, ⟨b, c₂, .refl _, hb₂, .refl _⟩⟩

/-- Regression for equation substitution: eliminate `0` in the equation's
terms, retaining the untouched name `1`. The replacement is `10`. -/
theorem equation_subst_regression :
    Equation.subst 0 (.name (K := Unit) 10) (Equation.mk (.name 0) (.name 1)) =
      Equation.mk (.name 10) (.name 1) := by
  change Equation.mk (Term.subst 0 (.name (K := Unit) 10) (.name 0))
    (Term.subst 0 (.name 10) (.name 1)) = _
  simp [Term.subst]

end TreeCalculus.Ix.Rev.Sal
