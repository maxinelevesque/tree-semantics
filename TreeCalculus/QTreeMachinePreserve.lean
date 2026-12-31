/-
# Source meaning is invariant along every actual classical step

**qtm14Step_meaning** treats ordinary edges, both Bw boundaries and the
outer entry/return ports. **qtm14Path_meaning** transports the independent
continuation meaning along any finite successful machine path.

Not proved here. Quantum wire transitions and their controlled rotations
are separate; this theorem concerns the classical executable machine.
-/
import TreeCalculus.QTreeMachinePreserveBase
import TreeCalculus.QTreeMachineTrace

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Run_unback {p q x y : Tree} (h : qtm14Unback p = some q) :
    RtcRun p x y ↔ RtcRun q y x := by
  simpa [qtm14Source] using qtm14Source_unback false x y h

theorem qtm14PlainDown_meaning {s : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain false qtm14Down s = some c) (o z : Tree) :
    qtm14Meaning (.run false s) o z ↔ qtm14Meaning c o z := by
  cases hd : qtm14Down s with
  | none => simp [qtm14Plain, hd] at h
  | some t =>
    simp only [qtm14Plain, hd, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_meaning hd o z).1

theorem qtm14PlainUp_meaning {s : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain true qtm14Up s = some c) (o z : Tree) :
    qtm14Meaning (.run true s) o z ↔ qtm14Meaning c o z := by
  cases hu : qtm14Up s with
  | none => simp [qtm14Plain, hu] at h
  | some t =>
    simp only [qtm14Plain, hu, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_meaning (qtm14Up_down hu) o z).2

theorem qtm14Unback_false_meaning {p q v o z : Tree} (fs : List qtm14Frame)
    (hu : qtm14Unback p = some q) :
    qtm14Meaning (.run false ⟨.enter, p, v, fs⟩) o z ↔
      qtm14Meaning (.run true ⟨.leave, q, v, .bw :: fs⟩) o z := by
  change (∃ y, RtcRun p v y ∧ qtm14Kont fs false p y o z) ↔
    ∃ y, RtcRun q y v ∧ ∃ r, qtm14Back q = some r ∧ qtm14Kont fs false r y o z
  constructor
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, (qtm14Run_unback hu).mp hy, p, qtm14Back_unback hu, hk⟩
  · rintro ⟨y, hy, r, hr, hk⟩
    have he : r = p := Option.some.inj (hr.symm.trans (qtm14Back_unback hu))
    subst r
    exact ⟨y, (qtm14Run_unback hu).mpr hy, hk⟩

theorem qtm14Unback_true_meaning {p q v o z : Tree} (fs : List qtm14Frame)
    (hu : qtm14Unback p = some q) :
    qtm14Meaning (.run true ⟨.leave, p, v, fs⟩) o z ↔
      qtm14Meaning (.run false ⟨.enter, q, v, .bw :: fs⟩) o z := by
  change (∃ y, RtcRun p y v ∧ qtm14Kont fs true p y o z) ↔
    ∃ y, RtcRun q v y ∧ ∃ r, qtm14Back q = some r ∧ qtm14Kont fs true r y o z
  constructor
  · rintro ⟨y, hy, hk⟩
    exact ⟨y, (qtm14Run_unback hu).mp hy, p, qtm14Back_unback hu, hk⟩
  · rintro ⟨y, hy, r, hr, hk⟩
    have he : r = p := Option.some.inj (hr.symm.trans (qtm14Back_unback hu))
    subst r
    exact ⟨y, (qtm14Run_unback hu).mpr hy, hk⟩

theorem qtm14Back_meaning (b : Bool) {p q v o z : Tree} (fs : List qtm14Frame)
    (hb : qtm14Back p = some q) :
    qtm14Kont (.bw :: fs) b p v o z ↔ qtm14Kont fs (!b) q v o z := by
  rw [qtm14Kont_bw]
  constructor
  · rintro ⟨r, hr, hk⟩
    have he : r = q := Option.some.inj (hr.symm.trans hb)
    subst r
    exact hk
  · exact fun hk => ⟨q, hb, hk⟩

theorem qtm14Step_meaning {c d : qtm14Cfg} (h : qtm14Step c = some d) (o z : Tree) :
    qtm14Meaning c o z ↔ qtm14Meaning d o z := by
  cases c with
  | entry p v =>
    cases h
    simp only [qtm14Meaning, qtm14Kont_nil]
    constructor
    · rintro ⟨hp, hr⟩; exact ⟨z, hr, hp, rfl⟩
    · rintro ⟨y, hr, hp, rfl⟩; exact ⟨hp, hr⟩
  | ret p v => cases h
  | run b s =>
    rcases s with ⟨m, p, v, fs⟩
    cases b with
    | false =>
      cases m with
      | enter =>
        cases hu : qtm14Unback p with
        | none => exact qtm14PlainDown_meaning (by simpa [qtm14Step, hu] using h) o z
        | some q =>
          simp only [qtm14Step, hu] at h
          cases h
          exact qtm14Unback_false_meaning fs hu
      | leave =>
        cases fs with
        | nil => cases h; exact Iff.rfl
        | cons f fs =>
          cases f <;> try exact qtm14PlainDown_meaning (by simpa [qtm14Step] using h) o z
          cases hb : qtm14Back p with
          | none => exact qtm14PlainDown_meaning (by simpa [qtm14Step, hb] using h) o z
          | some q =>
            simp only [qtm14Step, hb] at h
            cases h
            exact qtm14Back_meaning false fs hb
    | true =>
      cases m with
      | leave =>
        cases hu : qtm14Unback p with
        | none => exact qtm14PlainUp_meaning (by simpa [qtm14Step, hu] using h) o z
        | some q =>
          simp only [qtm14Step, hu] at h
          cases h
          exact qtm14Unback_true_meaning fs hu
      | enter =>
        cases fs with
        | nil => exact qtm14PlainUp_meaning (by simpa [qtm14Step] using h) o z
        | cons f fs =>
          cases f <;> try exact qtm14PlainUp_meaning (by simpa [qtm14Step] using h) o z
          cases hb : qtm14Back p with
          | none => exact qtm14PlainUp_meaning (by simpa [qtm14Step, hb] using h) o z
          | some q =>
            simp only [qtm14Step, hb] at h
            cases h
            exact qtm14Back_meaning true fs hb

theorem qtm14Path_meaning {c d : qtm14Cfg} (h : qtm14Path c d) (o z : Tree) :
    qtm14Meaning c o z ↔ qtm14Meaning d o z := by
  induction h with
  | refl => exact Iff.rfl
  | step hs _ ih => exact (qtm14Step_meaning hs o z).trans ih

end Gat
end TreeCalculus
