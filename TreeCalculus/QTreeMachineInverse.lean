/-
# The advancing machine's executable partial inverse

**qtm14Step_unstep** and **qtm14Unstep_step** prove both option-valued
inverse laws for the actual advancing transition functions. The proof covers
the two directions of Bw crossing and the distinct outer entry/return ports.
**qtm14Step_injective** is a consequence for successful machine transitions.

Not proved here. Local inversion does not imply the complete source path
correspondence. Finite endpoint restriction, parked completion and quantum
unitarity are subsequent constructions.
-/
import TreeCalculus.QTreeMachineStep

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Down_edges {x y : qtm14State} (h : qtm14Down x = some y) :
    qtm14Step (.run false x) = some (.run false y) ∧
    qtm14Unstep (.run false y) = some (.run false x) ∧
    qtm14Step (.run true y) = some (.run true x) ∧
    qtm14Unstep (.run true x) = some (.run true y) := by
  unfold qtm14Down at h
  repeat first | split at h
  all_goals cases h
  all_goals simp_all [qtm14Step, qtm14Unstep, qtm14Plain, qtm14Down, qtm14Up,
    qtm14Unback]

theorem qtm14Plain_down_unstep {x : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain false qtm14Down x = some c) :
    qtm14Unstep c = some (.run false x) := by
  cases hd : qtm14Down x with
  | none => simp [qtm14Plain, hd] at h
  | some y =>
    simp only [qtm14Plain, hd, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_edges hd).2.1

theorem qtm14Plain_up_unstep {x : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain true qtm14Up x = some c) :
    qtm14Unstep c = some (.run true x) := by
  cases hu : qtm14Up x with
  | none => simp [qtm14Plain, hu] at h
  | some y =>
    simp only [qtm14Plain, hu, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_edges (qtm14Up_down hu)).2.2.2

theorem qtm14Plain_up_step {x : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain false qtm14Up x = some c) :
    qtm14Step c = some (.run false x) := by
  cases hu : qtm14Up x with
  | none => simp [qtm14Plain, hu] at h
  | some y =>
    simp only [qtm14Plain, hu, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_edges (qtm14Up_down hu)).1

theorem qtm14Plain_down_step {x : qtm14State} {c : qtm14Cfg}
    (h : qtm14Plain true qtm14Down x = some c) :
    qtm14Step c = some (.run true x) := by
  cases hd : qtm14Down x with
  | none => simp [qtm14Plain, hd] at h
  | some y =>
    simp only [qtm14Plain, hd, Option.map_some, Option.some.injEq] at h
    subst c
    exact (qtm14Down_edges hd).2.2.1

theorem qtm14Step_unstep {x y : qtm14Cfg} (h : qtm14Step x = some y) :
    qtm14Unstep y = some x := by
  cases x with
  | entry p v =>
    cases h
    rfl
  | ret p v => cases h
  | run b s =>
    rcases s with ⟨m, p, v, fs⟩
    cases b with
    | false =>
      cases m with
      | enter =>
        cases hu : qtm14Unback p with
        | none => exact qtm14Plain_down_unstep (by simpa [qtm14Step, hu] using h)
        | some q =>
          simp only [qtm14Step, hu] at h
          cases h
          simp [qtm14Unstep, qtm14Back_unback hu]
      | leave =>
        cases fs with
        | nil =>
          cases h
          simp [qtm14Unstep]
        | cons f fs =>
          cases f <;> try exact qtm14Plain_down_unstep (by simpa [qtm14Step] using h)
          cases hb : qtm14Back p with
          | none => exact qtm14Plain_down_unstep (by simpa [qtm14Step, hb] using h)
          | some q =>
            simp only [qtm14Step, hb] at h
            cases h
            simp [qtm14Unstep, qtm14Unback_back hb]
    | true =>
      cases m with
      | leave =>
        cases hu : qtm14Unback p with
        | none => exact qtm14Plain_up_unstep (by simpa [qtm14Step, hu] using h)
        | some q =>
          simp only [qtm14Step, hu] at h
          cases h
          simp [qtm14Unstep, qtm14Back_unback hu]
      | enter =>
        cases fs with
        | nil => exact qtm14Plain_up_unstep (by simpa [qtm14Step] using h)
        | cons f fs =>
          cases f <;> try exact qtm14Plain_up_unstep (by simpa [qtm14Step] using h)
          cases hb : qtm14Back p with
          | none => exact qtm14Plain_up_unstep (by simpa [qtm14Step, hb] using h)
          | some q =>
            simp only [qtm14Step, hb] at h
            cases h
            simp [qtm14Unstep, qtm14Unback_back hb]

theorem qtm14Unstep_step {x y : qtm14Cfg} (h : qtm14Unstep y = some x) :
    qtm14Step x = some y := by
  cases y with
  | entry p v => cases h
  | ret p v =>
    cases h
    simp [qtm14Step]
  | run b s =>
    rcases s with ⟨m, p, v, fs⟩
    cases b with
    | false =>
      cases m with
      | leave =>
        cases hu : qtm14Unback p with
        | none => exact qtm14Plain_up_step (by simpa [qtm14Unstep, hu] using h)
        | some q =>
          simp only [qtm14Unstep, hu] at h
          cases h
          simp [qtm14Step, qtm14Back_unback hu]
      | enter =>
        cases fs with
        | nil => cases h; rfl
        | cons f fs =>
          cases f <;> try exact qtm14Plain_up_step (by simpa [qtm14Unstep] using h)
          cases hb : qtm14Back p with
          | none => exact qtm14Plain_up_step (by simpa [qtm14Unstep, hb] using h)
          | some q =>
            simp only [qtm14Unstep, hb] at h
            cases h
            simp [qtm14Step, qtm14Unback_back hb]
    | true =>
      cases m with
      | enter =>
        cases hu : qtm14Unback p with
        | none => exact qtm14Plain_down_step (by simpa [qtm14Unstep, hu] using h)
        | some q =>
          simp only [qtm14Unstep, hu] at h
          cases h
          simp [qtm14Step, qtm14Back_unback hu]
      | leave =>
        cases fs with
        | nil => exact qtm14Plain_down_step (by simpa [qtm14Unstep] using h)
        | cons f fs =>
          cases f <;> try exact qtm14Plain_down_step (by simpa [qtm14Unstep] using h)
          cases hb : qtm14Back p with
          | none => exact qtm14Plain_down_step (by simpa [qtm14Unstep, hb] using h)
          | some q =>
            simp only [qtm14Unstep, hb] at h
            cases h
            simp [qtm14Step, qtm14Unback_back hb]

theorem qtm14Step_injective {x x' y : qtm14Cfg}
    (h : qtm14Step x = some y) (h' : qtm14Step x' = some y) : x = x' :=
  Option.some.inj ((qtm14Step_unstep h).symm.trans (qtm14Step_unstep h'))

end Gat
end TreeCalculus
