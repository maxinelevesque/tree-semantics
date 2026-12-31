/-
# A computable finite source for coherent unequal-arm synchronization

The source has the CHKS root (and inverse), sequential composition, and a
coherent conditional whose arms are finite sign-phase words. A false phase
is an explicit identity instruction; a true phase multiplies by -1. Arms
preserve the control bit. The compiler pairs their instructions and emits
identity instructions after the shorter arm finishes. It never records an
arm-dependent completion time. Costs below count emitted clock transitions,
not transitions of the round-14 tree interpreter.

Not proved here. This module supplies syntax and structural bounds, not
amplitudes. General tree programs, contractions, eval and loops are outside
this fragment. The Mathlib companion supplies its independent denotation.
-/
import TreeCalculus.QTreeMachinePark

namespace TreeCalculus
namespace Gat

inductive qtc15Gate where
  | root : Bool → qtc15Gate
  | sign : Bool → Bool → qtc15Gate
  deriving DecidableEq, Repr

inductive qtc15Source where
  | skip : qtc15Source
  | root : Bool → qtc15Source
  | branch : List Bool → List Bool → qtc15Source
  | seq : qtc15Source → qtc15Source → qtc15Source
  deriving DecidableEq, Repr

def qtc15Pad : List Bool → List Bool → List qtc15Gate
  | [], [] => []
  | a :: as, [] => .sign a false :: qtc15Pad as []
  | [], b :: bs => .sign false b :: qtc15Pad [] bs
  | a :: as, b :: bs => .sign a b :: qtc15Pad as bs
termination_by as bs => as.length + bs.length
decreasing_by all_goals simp_all only [List.length_cons, List.length_nil] <;> omega

def qtc15Compile : qtc15Source → List qtc15Gate
  | .skip => []
  | .root b => [.root b]
  | .branch as bs => qtc15Pad as bs
  | .seq p q => qtc15Compile p ++ qtc15Compile q

def qtc15Time : qtc15Source → Nat
  | .skip => 0
  | .root _ => 1
  | .branch as bs => max as.length bs.length
  | .seq p q => qtc15Time p + qtc15Time q

/-- Source size includes phase instructions and syntax constructors. -/
def qtc15Size : qtc15Source → Nat
  | .skip => 1
  | .root _ => 1
  | .branch as bs => as.length + bs.length + 1
  | .seq p q => qtc15Size p + qtc15Size q + 1

theorem qtc15Pad_length (as bs : List Bool) :
    (qtc15Pad as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [qtc15Pad]
    | cons b bs ih => simp [qtc15Pad, ih]
  | cons a as ih =>
    cases bs with
    | nil => simp [qtc15Pad, ih]
    | cons b bs => simp [qtc15Pad, ih, Nat.succ_max_succ]

theorem qtc15Compile_length (p : qtc15Source) :
    (qtc15Compile p).length = qtc15Time p := by
  induction p with
  | skip => rfl
  | root b => rfl
  | branch as bs => exact qtc15Pad_length as bs
  | seq p q ihp ihq => simp [qtc15Compile, qtc15Time, ihp, ihq]

theorem qtc15Time_le_size (p : qtc15Source) : qtc15Time p ≤ qtc15Size p := by
  induction p with
  | skip => decide
  | root b => exact Nat.le_refl _
  | branch as bs => simp only [qtc15Time, qtc15Size]; omega
  | seq p q ihp ihq => simp only [qtc15Time, qtc15Size]; omega

def qtc15DelayFalse (as bs : List Bool) : Nat := max as.length bs.length - as.length

def qtc15DelayTrue (as bs : List Bool) : Nat := max as.length bs.length - bs.length

theorem qtc15Delay_exact (as bs : List Bool) :
    as.length + qtc15DelayFalse as bs = max as.length bs.length ∧
      bs.length + qtc15DelayTrue as bs = max as.length bs.length := by
  simp only [qtc15DelayFalse, qtc15DelayTrue]
  omega

def qtc15Example : qtc15Source :=
  .seq (.root false) (.seq (.branch [] [true, false]) (.root true))

theorem qtc15Example_compile : qtc15Compile qtc15Example =
    [.root false, .sign false true, .sign false false, .root true] := by
  simp [qtc15Compile, qtc15Example, qtc15Pad]

theorem qtc15Example_times :
    qtc15Time qtc15Example = 4 ∧
      qtc15DelayFalse [] [true, false] = 2 ∧
      qtc15DelayTrue [] [true, false] = 0 := by decide

theorem qtc15ZeroDelay (as : List Bool) :
    qtc15DelayFalse as as = 0 ∧ qtc15DelayTrue as as = 0 := by
  simp [qtc15DelayFalse, qtc15DelayTrue]

end Gat
end TreeCalculus
