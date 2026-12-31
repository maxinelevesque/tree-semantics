/-
# Exact classical entry-to-return correspondence

**qtm14Machine_path** identifies finite successful entry/return paths with
the actual RtcApply judgment, including eval and sym. **qtm14Machine_ticks**
states the same equivalence for the executable tick function; the returned
program is rtcRev p, not the unchanged input pointer.

Not proved here. These exact classical theorems do not assert termination
of all programs or identify a finite quantum evolution with unbounded
halting. Finite parking and synchronized operator agreement remain separate.
-/
import TreeCalculus.QTreeMachineComplete
import TreeCalculus.QTreeMachinePreserve

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Path_sound {p x q y : Tree} (h : qtm14Path (.entry p x) (.ret q y)) :
    RtcApply p x q y := by
  have hm := (qtm14Path_meaning h q y).mpr (show qtm14Meaning (.ret q y) q y from ⟨rfl, rfl⟩)
  change q = qtm14Rev p ∧ RtcRun p x y at hm
  apply rtcApply_iff_run.mpr
  exact ⟨hm.1.trans (qtm14Rev_of_run hm.2), hm.2⟩

theorem qtm14Machine_path {p x q y : Tree} :
    qtm14Path (.entry p x) (.ret q y) ↔ RtcApply p x q y := by
  constructor
  · exact qtm14Path_sound
  · intro h
    have he := rtcApply_rev h
    subst q
    exact qtm14Run_path h.run

theorem qtm14Ticks_path {n : Nat} {c d : qtm14Cfg} (h : qtm14Ticks n c = some d) :
    qtm14Path c d := by
  induction n generalizing c with
  | zero => cases h; exact .refl _
  | succ n ih =>
    cases hs : qtm14Step c with
    | none => simp [qtm14Ticks, hs] at h
    | some b =>
      simp only [qtm14Ticks, hs, Option.bind_some] at h
      exact .step hs (ih h)

theorem qtm14Machine_ticks {p x q y : Tree} :
    (∃ T, qtm14Ticks T (.entry p x) = some (.ret q y)) ↔ RtcApply p x q y := by
  constructor
  · rintro ⟨T, h⟩; exact qtm14Machine_path.mp (qtm14Ticks_path h)
  · intro h; exact qtm14Path_ticks (qtm14Machine_path.mpr h)

theorem qtm14Machine_run {p x y : Tree} :
    (∃ T, qtm14Ticks T (.entry p x) = some (.ret (rtcRev p) y)) ↔ RtcRun p x y :=
  qtm14Machine_ticks

end Gat
end TreeCalculus
