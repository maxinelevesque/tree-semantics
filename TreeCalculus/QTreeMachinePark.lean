/-
# Parking chains which preserve advancing partial steps

**qtm14ParkNext**, **qtm14ParkPrev** attach M parking states to every
terminal state and use a pairing of missing domain/image states at reentry.
**qtm14Park_leftInverse**, **qtm14Park_rightInverse** prove explicit inverse
laws. **qtm14Park_agrees** preserves every original successful step, while
**qtm14NoReentry** keeps a parked branch outside running states for T<M.

Not proved here. This core construction takes the complement pairing as
data; the finite bridge must construct it from finiteness and the actual
partial inverse. No unbounded halting-probability claim is made.
-/
import TreeCalculus.QTreeMachineBound

namespace TreeCalculus
namespace Gat

abbrev qtm14Terminal {X : Type} (f : qtcPartial X) := {x : X // f.forward x = none}

abbrev qtm14Initial {X : Type} (f : qtcPartial X) := {x : X // f.backward x = none}

structure qtm14ComplementPair {X : Type} (f : qtcPartial X) where
  toInitial : qtm14Terminal f → qtm14Initial f
  toTerminal : qtm14Initial f → qtm14Terminal f
  left_inv : ∀ x, toTerminal (toInitial x) = x
  right_inv : ∀ x, toInitial (toTerminal x) = x

inductive qtm14Parked {X : Type} (f : qtcPartial X) (M : Nat) where
  | run : X → qtm14Parked f M
  | park : qtm14Terminal f → Fin M → qtm14Parked f M

def qtm14ParkNext {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) : qtm14Parked f M → qtm14Parked f M
  | .run x => match h : f.forward x with
      | some y => .run y
      | none => .park ⟨x, h⟩ ⟨0, hM⟩
  | .park x j =>
      if h : j.val + 1 < M then .park x ⟨j.val + 1, h⟩ else .run (g.toInitial x).val

def qtm14ParkPrev {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) : qtm14Parked f M → qtm14Parked f M
  | .run y => match h : f.backward y with
      | some x => .run x
      | none => .park (g.toTerminal ⟨y, h⟩) (⟨M - 1, by omega⟩ : Fin M)
  | .park x j =>
      if h : j.val = 0 then .run x.val else .park x ⟨j.val - 1, by have := j.isLt; omega⟩

theorem qtm14ParkNext_run_some {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) {x y : X} (h : f.forward x = some y) :
    qtm14ParkNext f g M hM (.run x) = .run y := by
  change (match he : f.forward x with
    | some y' => qtm14Parked.run y'
    | none => .park ⟨x, he⟩ ⟨0, hM⟩) = .run y
  split
  · rename_i y' hy
    have he : y' = y := Option.some.inj (hy.symm.trans h)
    cases he
    rfl
  · rename_i hn
    cases hn.symm.trans h

theorem qtm14ParkNext_run_none {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (x : qtm14Terminal f) :
    qtm14ParkNext f g M hM (.run x.val) = .park x ⟨0, hM⟩ := by
  change (match he : f.forward x.val with
    | some y' => qtm14Parked.run y'
    | none => .park ⟨x.val, he⟩ ⟨0, hM⟩) = .park x ⟨0, hM⟩
  split
  · rename_i y hy
    cases hy.symm.trans x.property
  · rfl

theorem qtm14ParkPrev_run_some {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) {x y : X} (h : f.backward y = some x) :
    qtm14ParkPrev f g M hM (.run y) = .run x := by
  change (match he : f.backward y with
    | some x' => qtm14Parked.run x'
    | none => .park (g.toTerminal ⟨y, he⟩) (⟨M - 1, by omega⟩ : Fin M)) = .run x
  split
  · rename_i x' hx
    have he : x' = x := Option.some.inj (hx.symm.trans h)
    cases he
    rfl
  · rename_i hn
    cases hn.symm.trans h

theorem qtm14ParkPrev_run_none {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (y : qtm14Initial f) :
    qtm14ParkPrev f g M hM (.run y.val) =
      .park (g.toTerminal y) (⟨M - 1, by omega⟩ : Fin M) := by
  change (match he : f.backward y.val with
    | some x' => qtm14Parked.run x'
    | none => .park (g.toTerminal ⟨y.val, he⟩) (⟨M - 1, by omega⟩ : Fin M)) =
      .park (g.toTerminal y) (⟨M - 1, by omega⟩ : Fin M)
  split
  · rename_i x hx
    cases hx.symm.trans y.property
  · rfl

theorem qtm14Park_leftInverse {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (s : qtm14Parked f M) :
    qtm14ParkPrev f g M hM (qtm14ParkNext f g M hM s) = s := by
  cases s with
  | run x =>
    cases hs : f.forward x with
    | some y =>
      rw [qtm14ParkNext_run_some f g M hM hs,
        qtm14ParkPrev_run_some f g M hM (f.forward_back hs)]
    | none =>
      rw [qtm14ParkNext_run_none f g M hM ⟨x, hs⟩]
      rfl
  | park x j =>
    by_cases hj : j.val + 1 < M
    · have hn : j.val + 1 ≠ 0 := by omega
      simp [qtm14ParkNext, hj, qtm14ParkPrev]
    · have he : M - 1 = j.val := by have := j.isLt; omega
      rw [qtm14ParkNext, dite_eq_right hj, qtm14ParkPrev_run_none f g M hM (g.toInitial x)]
      simp only [g.left_inv]
      congr 1
      exact Fin.ext he

theorem qtm14Park_rightInverse {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (s : qtm14Parked f M) :
    qtm14ParkNext f g M hM (qtm14ParkPrev f g M hM s) = s := by
  cases s with
  | run y =>
    cases hs : f.backward y with
    | some x =>
      rw [qtm14ParkPrev_run_some f g M hM hs,
        qtm14ParkNext_run_some f g M hM (f.backward_forward hs)]
    | none =>
      have hn : ¬ (M - 1) + 1 < M := by omega
      rw [qtm14ParkPrev_run_none f g M hM ⟨y, hs⟩]
      simp only [qtm14ParkNext, dite_eq_right hn, g.right_inv]
  | park x j =>
    by_cases hz : j.val = 0
    · have hj : j = ⟨0, hM⟩ := Fin.ext hz
      subst j
      change qtm14ParkNext f g M hM (.run x.val) = .park x ⟨0, hM⟩
      exact qtm14ParkNext_run_none f g M hM x
    · have hj : j.val - 1 + 1 < M := by have := j.isLt; omega
      have he : j.val - 1 + 1 = j.val := by omega
      simp [qtm14ParkPrev, hz, qtm14ParkNext, he]

theorem qtm14Park_agrees {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) {x y : X} (h : f.forward x = some y) :
    qtm14ParkNext f g M hM (.run x) = .run y := by
  exact qtm14ParkNext_run_some f g M hM h

def qtm14Iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | t + 1, x => f (qtm14Iter f t x)

theorem qtm14Park_ticks {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (x : qtm14Terminal f) (j : Fin M) :
    ∀ T (h : j.val + T < M),
      qtm14Iter (qtm14ParkNext f g M hM) T (.park x j) =
        .park x ⟨j.val + T, h⟩ := by
  intro T
  induction T with
  | zero => intro h; rfl
  | succ T ih =>
    intro h
    have ht : j.val + T < M := by omega
    rw [qtm14Iter, ih ht]
    have hs : j.val + T + 1 < M := by omega
    change (if h' : j.val + T + 1 < M then
      qtm14Parked.park x ⟨j.val + T + 1, h'⟩ else .run (g.toInitial x).val) = _
    rw [dite_eq_left hs]
    rfl

theorem qtm14NoReentry {X : Type} (f : qtcPartial X) (g : qtm14ComplementPair f)
    (M : Nat) (hM : 0 < M) (x : qtm14Terminal f) (T : Nat) (hT : T < M) (y : X) :
    qtm14Iter (qtm14ParkNext f g M hM) T (.park x ⟨0, hM⟩) ≠ .run y := by
  rw [qtm14Park_ticks f g M hM x ⟨0, hM⟩ T (by simpa using hT)]
  intro h
  cases h

end Gat
end TreeCalculus
