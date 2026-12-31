/-
# Finite advancing traces and internal time reversal

**qtm14Path**, **qtm14Walk** record actual successful one-step transitions.
**qtm14Step_flip** reverses internal edges by flipping the execution bit,
and **qtm14Walk_flip** reverses complete internal traces.
**qtm14Path_ticks** extracts a finite executable tick count.

Not proved here. These trace facts do not themselves identify the entry-to-
return relation with RtcRun or prove finiteness of bounded configurations.
-/
import TreeCalculus.QTreeMachineInverse

namespace TreeCalculus
namespace Gat

open Tree RevTC

theorem qtm14Plain_flip {b b' : Bool} {f : qtm14State → Option qtm14State}
    {s t : qtm14State} (h : qtm14Plain b f s = some (.run b' t)) :
    qtm14Plain (!b) f s = some (.run (!b') t) := by
  cases hf : f s with
  | none => simp [qtm14Plain, hf] at h
  | some z =>
    simp only [qtm14Plain, hf, Option.map_some] at h
    cases h
    simp [qtm14Plain, hf]

theorem qtm14Plain_flip_false {b' : Bool} {f : qtm14State → Option qtm14State}
    {s t : qtm14State} (h : qtm14Plain false f s = some (.run b' t)) :
    qtm14Plain true f s = some (.run (!b') t) :=
  qtm14Plain_flip (b := false) (b' := b') (f := f) (s := s) (t := t) h

theorem qtm14Plain_flip_true {b' : Bool} {f : qtm14State → Option qtm14State}
    {s t : qtm14State} (h : qtm14Plain true f s = some (.run b' t)) :
    qtm14Plain false f s = some (.run (!b') t) :=
  qtm14Plain_flip (b := true) (b' := b') (f := f) (s := s) (t := t) h

theorem qtm14Unstep_flip {b b' : Bool} {s t : qtm14State}
    (h : qtm14Unstep (.run b s) = some (.run b' t)) :
    qtm14Step (.run (!b) s) = some (.run (!b') t) := by
  rcases s with ⟨m, p, v, fs⟩
  cases b with
  | false =>
    cases m with
    | leave =>
      cases hu : qtm14Unback p with
      | none =>
        simpa [qtm14Step, hu, Bool.not_false, Bool.not_true] using qtm14Plain_flip_false
          (by simpa [qtm14Unstep, hu] using h)
      | some q =>
        simp only [qtm14Unstep, hu] at h
        cases h
        simp [qtm14Step, hu, Bool.not_false, Bool.not_true]
    | enter =>
      cases fs with
      | nil => cases h
      | cons f fs =>
        cases f <;> try
          (simpa [qtm14Step, Bool.not_false, Bool.not_true] using qtm14Plain_flip_false (by simpa [qtm14Unstep] using h))
        cases hb : qtm14Back p with
        | none =>
          simpa [qtm14Step, hb, Bool.not_false, Bool.not_true] using qtm14Plain_flip_false
            (by simpa [qtm14Unstep, hb] using h)
        | some q =>
          simp only [qtm14Unstep, hb] at h
          cases h
          simp [qtm14Step, hb, Bool.not_false, Bool.not_true]
  | true =>
    cases m with
    | enter =>
      cases hu : qtm14Unback p with
      | none =>
        simpa [qtm14Step, hu, Bool.not_false, Bool.not_true] using qtm14Plain_flip_true
          (by simpa [qtm14Unstep, hu] using h)
      | some q =>
        simp only [qtm14Unstep, hu] at h
        cases h
        simp [qtm14Step, hu, Bool.not_false, Bool.not_true]
    | leave =>
      cases fs with
      | nil => simp [qtm14Unstep, qtm14Plain, qtm14Down] at h
      | cons f fs =>
        cases f <;> try
          (simpa [qtm14Step, Bool.not_false, Bool.not_true] using qtm14Plain_flip_true (by simpa [qtm14Unstep] using h))
        cases hb : qtm14Back p with
        | none =>
          simpa [qtm14Step, hb, Bool.not_false, Bool.not_true] using qtm14Plain_flip_true
            (by simpa [qtm14Unstep, hb] using h)
        | some q =>
          simp only [qtm14Unstep, hb] at h
          cases h
          simp [qtm14Step, hb, Bool.not_false, Bool.not_true]

theorem qtm14Step_flip {b b' : Bool} {s t : qtm14State}
    (h : qtm14Step (.run b s) = some (.run b' t)) :
    qtm14Step (.run (!b') t) = some (.run (!b) s) :=
  qtm14Unstep_flip (qtm14Step_unstep h)

inductive qtm14Path : qtm14Cfg → qtm14Cfg → Prop where
  | refl (c) : qtm14Path c c
  | step {a b c} : qtm14Step a = some b → qtm14Path b c → qtm14Path a c

theorem qtm14Path_trans {a b c : qtm14Cfg} (h : qtm14Path a b) (h' : qtm14Path b c) :
    qtm14Path a c := by
  revert h'
  induction h with
  | refl => intro h'; exact h'
  | step hs _ ih => intro h'; exact .step hs (ih h')

theorem qtm14Path_ticks {a b : qtm14Cfg} (h : qtm14Path a b) :
    ∃ n, qtm14Ticks n a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by simp [qtm14Ticks, hs, hn]⟩

inductive qtm14Walk : Bool → qtm14State → Bool → qtm14State → Prop where
  | refl (b s) : qtm14Walk b s b s
  | step {b₀ b₁ b₂ s₀ s₁ s₂} :
      qtm14Step (.run b₀ s₀) = some (.run b₁ s₁) →
      qtm14Walk b₁ s₁ b₂ s₂ → qtm14Walk b₀ s₀ b₂ s₂

theorem qtm14Walk_trans {a b c : Bool} {s t u : qtm14State}
    (h : qtm14Walk a s b t) (h' : qtm14Walk b t c u) : qtm14Walk a s c u := by
  revert h'
  induction h with
  | refl => intro h'; exact h'
  | step hs _ ih => intro h'; exact .step hs (ih h')

theorem qtm14Walk_path {a b : Bool} {s t : qtm14State}
    (h : qtm14Walk a s b t) : qtm14Path (.run a s) (.run b t) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step hs ih

theorem qtm14Walk_flip {a b : Bool} {s t : qtm14State}
    (h : qtm14Walk a s b t) : qtm14Walk (!b) t (!a) s := by
  induction h with
  | refl => exact .refl _ _
  | step hs _ ih =>
    exact qtm14Walk_trans ih (.step (qtm14Step_flip hs) (.refl _ _))

end Gat
end TreeCalculus
