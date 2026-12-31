/-
# A constructive reversible clock with an explicit complement pairing

The partial clock has exactly one terminal and one initial state. Its
complement pairing is the executable last-to-zero map, requiring no choice
or assumed pairing. Closing this edge gives explicit next/previous inverse
functions. Delays advance this same clock while acting identically on data;
they do not freeze a terminal projection. The source-derived horizon stays
strictly below the clock period. The complete register is clock plus qubit.

Not proved here. This is a new compiled clock architecture, not a proof that
round-14 interpreter ticks implement padded arms. No generic computable
complement algorithm for arbitrary partial injections is claimed.
-/
import TreeCalculus.QTreeSync15Source

namespace TreeCalculus
namespace Gat

def qtc15Next (T : Nat) (j : Fin (T + 1)) : Fin (T + 1) :=
  if h : j.val < T then ⟨j.val + 1, by omega⟩ else ⟨0, by omega⟩

def qtc15Prev (T : Nat) (j : Fin (T + 1)) : Fin (T + 1) :=
  if h : j.val = 0 then ⟨T, by omega⟩ else ⟨j.val - 1, by have := j.isLt; omega⟩

theorem qtc15Prev_next (T : Nat) (j : Fin (T + 1)) :
    qtc15Prev T (qtc15Next T j) = j := by
  apply Fin.ext
  by_cases h : j.val < T
  · simp [qtc15Next, h, qtc15Prev]
  · have hj : j.val = T := by have := j.isLt; omega
    simp [qtc15Next, qtc15Prev, hj]

theorem qtc15Next_prev (T : Nat) (j : Fin (T + 1)) :
    qtc15Next T (qtc15Prev T j) = j := by
  apply Fin.ext
  by_cases h : j.val = 0
  · simp [qtc15Prev, h, qtc15Next]
  · have hj : j.val - 1 < T := by have := j.isLt; omega
    have he : j.val - 1 + 1 = j.val := by omega
    simp [qtc15Prev, h, qtc15Next, hj, he]

def qtc15ClockPartial (T : Nat) : qtcPartial (Fin (T + 1)) where
  forward := fun j => if j.val < T then some (qtc15Next T j) else none
  backward := fun j => if j.val = 0 then none else some (qtc15Prev T j)
  forward_back := by
    intro x y h
    split at h
    · rename_i hx
      cases h
      have hn : (qtc15Next T x).val ≠ 0 := by simp [qtc15Next, hx]
      simp [hn, qtc15Prev_next]
    · cases h
  backward_forward := by
    intro x y h
    split at h
    · cases h
    · rename_i hy
      cases h
      have hx : (qtc15Prev T y).val < T := by
        simp only [qtc15Prev, dite_eq_right hy]
        have := y.isLt
        omega
      simp [hx, qtc15Next_prev]

theorem qtc15Terminal_val (T : Nat) (x : qtm14Terminal (qtc15ClockPartial T)) :
    x.val.val = T := by
  have hx := x.property
  change (if x.val.val < T then some (qtc15Next T x.val) else none) = none at hx
  have := x.val.isLt
  split at hx <;> simp_all <;> omega

theorem qtc15Initial_val (T : Nat) (x : qtm14Initial (qtc15ClockPartial T)) :
    x.val.val = 0 := by
  have hx := x.property
  change (if x.val.val = 0 then none else some (qtc15Prev T x.val)) = none at hx
  split at hx <;> simp_all

def qtc15Complement (T : Nat) : qtm14ComplementPair (qtc15ClockPartial T) where
  toInitial := fun _ => ⟨⟨0, by omega⟩, by simp [qtc15ClockPartial]⟩
  toTerminal := fun _ => ⟨⟨T, by omega⟩, by simp [qtc15ClockPartial]⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply Fin.ext
    exact (qtc15Terminal_val T x).symm
  right_inv := by
    intro x
    apply Subtype.ext
    apply Fin.ext
    exact (qtc15Initial_val T x).symm

theorem qtc15Next_before (T t : Nat) (h : t < T) :
    qtc15Next T ⟨t, by omega⟩ = ⟨t + 1, by omega⟩ := by
  simp [qtc15Next, h]

theorem qtc15Clock_run (T t : Nat) (h : t ≤ T) :
    qtm14Iter (qtc15Next T) t ⟨0, by omega⟩ = ⟨t, by omega⟩ := by
  revert h
  induction t with
  | zero => intro h; rfl
  | succ t ih =>
    intro h
    rw [qtm14Iter, ih (by omega)]
    exact qtc15Next_before T t (by omega)

theorem qtc15Clock_noWrap (T t : Nat) (h : 0 < t) (ht : t ≤ T) :
    qtm14Iter (qtc15Next T) t ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
  rw [qtc15Clock_run T t ht]
  intro he
  have ht0 : t = 0 := congrArg Fin.val he
  omega

abbrev qtc15Register (p : qtc15Source) := Fin (qtc15Time p + 1) × Bool

/-- Number of basis states, not number of qubits or tree nodes. -/
def qtc15Dimension (p : qtc15Source) : Nat := 2 * (qtc15Time p + 1)

def qtc15Unary : Nat → Tree
  | 0 => .leaf
  | n + 1 => .stem (qtc15Unary n)

def qtc15RegisterCode (p : qtc15Source) (s : qtc15Register p) : Tree :=
  .fork (qtc15Unary s.1.val) (if s.2 then .stem .leaf else .leaf)

theorem qtc15Unary_size (n : Nat) : (qtc15Unary n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qtc15Unary, Tree.size, ih]

theorem qtc15Unary_injective {m n : Nat} (h : qtc15Unary m = qtc15Unary n) : m = n := by
  have he := congrArg Tree.size h
  simp only [qtc15Unary_size] at he
  omega

theorem qtc15RegisterCode_injective (p : qtc15Source) {s t : qtc15Register p}
    (h : qtc15RegisterCode p s = qtc15RegisterCode p t) : s = t := by
  rcases s with ⟨j, b⟩
  rcases t with ⟨k, c⟩
  simp only [qtc15RegisterCode, Tree.fork.injEq] at h
  have hj : j = k := Fin.ext (qtc15Unary_injective h.1)
  have hb : b = c := by cases b <;> cases c <;> simp_all
  cases hj
  cases hb
  rfl

theorem qtc15Register_bound (p : qtc15Source) (s : qtc15Register p) :
    (qtc15RegisterCode p s).size ≤ qtc15Time p + 4 := by
  have := s.1.isLt
  cases hb : s.2 <;> simp [qtc15RegisterCode, hb, Tree.size, qtc15Unary_size] <;> omega

theorem qtc15Horizon (p : qtc15Source) : qtc15Time p < qtc15Time p + 1 := by omega

end Gat
end TreeCalculus
