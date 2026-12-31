/-
# Recursive finite-register sources and constructive controlled schedules

An n-bit source has independent syntax for roots, scalar signs, sequence and
conditionals. A conditional removes its selector from the register available
to either arm. Thus nested arms can mix data but cannot modify any enclosing
selector. Outside a conditional the head root can mix that selector again.
The compiler recursively pairs instructions and pads with actual identities.

Not proved here. This is a fixed-width, loop-free unitary lane. It neither
accepts arbitrary guarded tree arms nor implements qtm14 interpreter steps.
The schedule is external classical code; its serialized size is charged
separately from the evolving clock/data register in the companion modules.
-/
import TreeCalculus.QTreeSync15Clock

namespace TreeCalculus
namespace Gat

/-- Right-nested logical bits. The zero-width register has one basis state. -/
@[reducible] def qspBits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × qspBits n

inductive qspGate : Nat → Type where
  | idle {n : Nat} : qspGate n
  | sign {n : Nat} : Bool → qspGate n
  | root {n : Nat} : Bool → qspGate (n + 1)
  | mux {n : Nat} : qspGate n → qspGate n → qspGate (n + 1)
  deriving Repr

inductive qspSource : Nat → Type where
  | skip {n : Nat} : qspSource n
  | sign {n : Nat} : Bool → qspSource n
  | root {n : Nat} : Bool → qspSource (n + 1)
  | seq {n : Nat} : qspSource n → qspSource n → qspSource n
  | branch {n : Nat} : qspSource n → qspSource n → qspSource (n + 1)
  deriving Repr

def qspPad {n : Nat} : List (qspGate n) → List (qspGate n) → List (qspGate (n + 1))
  | [], [] => []
  | a :: as, [] => .mux a .idle :: qspPad as []
  | [], b :: bs => .mux .idle b :: qspPad [] bs
  | a :: as, b :: bs => .mux a b :: qspPad as bs
termination_by as bs => as.length + bs.length
decreasing_by all_goals simp_all only [List.length_cons, List.length_nil] <;> omega

def qspCompile {n : Nat} : qspSource n → List (qspGate n)
  | .skip => []
  | .sign b => [.sign b]
  | .root b => [.root b]
  | .seq p q => qspCompile p ++ qspCompile q
  | .branch p q => qspPad (qspCompile p) (qspCompile q)

def qspTime {n : Nat} : qspSource n → Nat
  | .skip => 0
  | .sign _ | .root _ => 1
  | .seq p q => qspTime p + qspTime q
  | .branch p q => max (qspTime p) (qspTime q)

def qspSize {n : Nat} : qspSource n → Nat
  | .skip | .sign _ | .root _ => 1
  | .seq p q | .branch p q => qspSize p + qspSize q + 1

theorem qspPad_length {n : Nat} (as bs : List (qspGate n)) :
    (qspPad as bs).length = max as.length bs.length := by
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => simp [qspPad]
    | cons b bs ih => simp [qspPad, ih]
  | cons a as ih =>
    cases bs with
    | nil => simp [qspPad, ih]
    | cons b bs => simp [qspPad, ih, Nat.succ_max_succ]

theorem qspCompile_length {n : Nat} (p : qspSource n) :
    (qspCompile p).length = qspTime p := by
  induction p with
  | skip => rfl
  | sign b => rfl
  | root b => rfl
  | seq p q ihp ihq => simp [qspCompile, qspTime, ihp, ihq]
  | branch p q ihp ihq => simp [qspCompile, qspTime, qspPad_length, ihp, ihq]

theorem qspTime_le_size {n : Nat} (p : qspSource n) : qspTime p ≤ qspSize p := by
  induction p with
  | skip => simp [qspTime, qspSize]
  | sign b => exact Nat.le_refl _
  | root b => exact Nat.le_refl _
  | seq p q ihp ihq => simp only [qspTime, qspSize]; omega
  | branch p q ihp ihq => simp only [qspTime, qspSize]; omega

def qspReverse {n : Nat} : qspSource n → qspSource n
  | .skip => .skip
  | .sign b => .sign b
  | .root b => .root (!b)
  | .seq p q => .seq (qspReverse q) (qspReverse p)
  | .branch p q => .branch (qspReverse p) (qspReverse q)

theorem qspReverse_reverse {n : Nat} (p : qspSource n) : qspReverse (qspReverse p) = p := by
  induction p with
  | skip => rfl
  | sign b => rfl
  | root b => simp [qspReverse]
  | seq p q ihp ihq => simp [qspReverse, ihp, ihq]
  | branch p q ihp ihq => simp [qspReverse, ihp, ihq]

theorem qspReverse_time {n : Nat} (p : qspSource n) : qspTime (qspReverse p) = qspTime p := by
  induction p with
  | skip => rfl
  | sign b => rfl
  | root b => rfl
  | seq p q ihp ihq => simp [qspReverse, qspTime, ihp, ihq, Nat.add_comm]
  | branch p q ihp ihq => simp [qspReverse, qspTime, ihp, ihq]

def qspDelay {n : Nat} (p q : qspSource n) : Nat × Nat :=
  (max (qspTime p) (qspTime q) - qspTime p,
    max (qspTime p) (qspTime q) - qspTime q)

theorem qspDelay_exact {n : Nat} (p q : qspSource n) :
    qspTime p + (qspDelay p q).1 = qspTime (.branch p q) ∧
      qspTime q + (qspDelay p q).2 = qspTime (.branch p q) := by
  simp only [qspDelay, qspTime]
  omega

theorem qspDelay_equal {n : Nat} (p q : qspSource n) (h : qspTime p = qspTime q) :
    qspDelay p q = (0, 0) := by simp [qspDelay, h]

/-- A data operation with a genuine inner conditional, of arm times zero and two. -/
def qspData : qspSource 1 :=
  .seq (.root false) (.seq (.branch .skip (.seq (.sign true) (.sign false))) (.root true))

/-- The outer selector controls qspData, then recombines. Both bits are active. -/
def qspExample : qspSource 2 :=
  .seq (.root false) (.seq (.branch .skip qspData) (.root true))

theorem qspExample_times :
    qspTime qspData = 4 ∧ qspTime qspExample = 6 ∧
      qspDelay (.skip : qspSource 1) qspData = (4, 0) ∧
      qspDelay (.skip : qspSource 0) (.seq (.sign true) (.sign false)) = (2, 0) := by
  decide

end Gat
end TreeCalculus
