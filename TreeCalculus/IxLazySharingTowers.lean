/-
# Inhabited sharing examples at every suspension depth

`Spine.tower n` stores n genuinely nested suspended leaf applications.
**`Need.tower_sound`** and **`Need.tower_shared`** specialize the soundness
and sharing theorems: one normalized output or two complete copies finish
in 3*n+1 actual interactions. The shared body's n forcings and n applications
are paid once even though two complete copies are returned. This supplies
unconditional instances with arbitrarily large nonzero body work.

Not proved here. A general call-by-name tower formula and an unconditional
arbitrary-k fanout compiler are not provided. The separate S example supplies
the strict comparison between the two tables.
-/
import TreeCalculus.IxLazyNormalizeSound

namespace TreeCalculus.Ix.Lazy

/-- Exactly n suspended applications, each containing the next suspension. -/
def Spine.tower : Nat → Spine
  | 0 => .leaf
  | n + 1 => .app (tower n)

theorem Spine.tower_apps (n : Nat) : (tower n).apps = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, apps, ih]

theorem Spine.tower_value_size (n : Nat) : (tower n).value.size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower, value, Tree.size, ih]

namespace Need

/-- Single-output nested compilation, with a concrete exact bound at every depth. -/
theorem tower_sound (n : Nat) :
    ∃ G, Steps needTable (compileSyntax (Spine.tower n).syntax) (3 * n + 1) G ∧
      Output G (Spine.tower n).value ∧ Normal needTable G ∧
      readback G (TC.treeDepth (Spine.tower n).value + 1) (.free 0) =
        some (Spine.tower n).value := by
  obtain ⟨G, hs, ho, hn, hr⟩ := nested_spine_sound (Spine.tower n)
  rw [Spine.tower_apps, Spine.tower_value_size] at hs
  have eq : 2 * n + (n + 1) = 3 * n + 1 := by omega
  rw [eq] at hs
  exact ⟨G, hs, ho, hn, hr⟩

/-- Two full copies expose a nonzero body-once cost for every positive n. -/
theorem tower_shared (n : Nat) :
    ∃ G log, Outputs G (Spine.tower n).value ∧
      (∃ C, G = dispatchTranslation.net C ∧ AuditedSpineRun (spineCompile (Spine.tower n)) log C) ∧
      auditCount .forcing log = n ∧ auditCount .applying log = n ∧
      auditCount .copying log = n + 1 ∧
      Event.Run needTable (compileSpine (Spine.tower n)) (log.map Prod.snd) G ∧
      (∀ H es, Event.Run needTable (compileSpine (Spine.tower n)) es H → Normal needTable H →
        cost es = 3 * n + 1 ∧ attributedWork (bodyLabels log) es = 2 * n) := by
  obtain ⟨G, log, ho, haud, hf, ha, hc, run, all⟩ := spine_sharing_every_schedule (Spine.tower n)
  rw [Spine.tower_apps] at hf ha all
  rw [Spine.tower_value_size] at hc all
  refine ⟨G, log, ho, haud, hf, ha, hc, run, ?_⟩
  intro H es hs hn
  obtain ⟨work, body⟩ := all H es hs hn
  have eq : 2 * n + (n + 1) = 3 * n + 1 := by omega
  exact ⟨work.trans eq, body⟩

end Need

end TreeCalculus.Ix.Lazy
