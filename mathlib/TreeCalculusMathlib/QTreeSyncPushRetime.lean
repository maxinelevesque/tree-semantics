/-
# Constructive retiming of actual signed tree source programs

Retiming traverses the existing qto14 syntax. At each tri it recursively
retimes and pads ALL three arms with executable global identities to the
same computed odd time. It preserves the actual global tree denotation,
including every contraction and malformed-input behavior. The clock proof
uses actual qtm14Clock constructors, not the schedule's time definition.

Not proved here. This computes interpreter times, not complete-register
space bounds. The Machine companion retains the old success projection
and existence-selected register bounds explicitly. No full-state machine
cleanup, eval/loops, or unbounded completion is obtained here.
-/
import TreeCalculusMathlib.QTreeSyncPushMachineClock
import TreeCalculusMathlib.QTreeMachineContext

namespace TreeCalculus
namespace Gat

mutual
def qspRetimeProg : qto14Prog → qto14Prog
  | .mk b body => .mk b (qspRetimeBody body)
def qspRetimeBody : qto14Body → qto14Body
  | .stem => .stem
  | .push u => .push u
  | .root => .root
  | .phase => .phase
  | .rot p => .rot (qspRetimeProg p)
  | .seq p q => .seq (qspRetimeProg p) (qspRetimeProg q)
  | .tri a b c =>
    let T := qspCommonTime (qspRetimeTicks a) (qspRetimeTicks b) (qspRetimeTicks c)
    .tri (qspPadTo (qspRetimeProg a) (qspRetimeTicks a) T)
      (qspPadTo (qspRetimeProg b) (qspRetimeTicks b) T)
      (qspPadTo (qspRetimeProg c) (qspRetimeTicks c) T)
def qspRetimeTicks : qto14Prog → Nat
  | .mk b body => if b then qspRetimeBodyTicks body + 2 else qspRetimeBodyTicks body
def qspRetimeBodyTicks : qto14Body → Nat
  | .stem | .push _ | .root | .phase => 1
  | .rot p => qspRetimeTicks p + 2
  | .seq p q => qspRetimeTicks p + qspRetimeTicks q + 3
  | .tri a b c => qspCommonTime (qspRetimeTicks a) (qspRetimeTicks b) (qspRetimeTicks c) + 2
end

mutual
theorem qspRetime_clock (p : qto14Prog) : qtm14Clock (qspRetimeProg p) (qspRetimeTicks p) := by
  cases p with
  | mk b body =>
    cases b
    · exact .forward (qspRetime_body_clock body)
    · exact .backward (qspRetime_body_clock body)
theorem qspRetime_body_clock (body : qto14Body) :
    qtm14BodyClock (qspRetimeBody body) (qspRetimeBodyTicks body) := by
  cases body with
  | stem => exact .stem
  | push u => exact .push u
  | root => exact .root
  | phase => exact .phase
  | rot p => exact .rot (qspRetime_clock p)
  | seq p q => exact .seq (qspRetime_clock p) (qspRetime_clock q)
  | tri a b c =>
    let T := qspCommonTime (qspRetimeTicks a) (qspRetimeTicks b) (qspRetimeTicks c)
    have ha := qspRetime_clock a
    have hb := qspRetime_clock b
    have hc := qspRetime_clock c
    have ho : T % 2 = 1 := qspCommonTime_odd _ _ _
      (qspMachineClock_odd ha) (qspMachineClock_odd hb) (qspMachineClock_odd hc)
    have hg := qspCommonTime_gaps (qspRetimeTicks a) (qspRetimeTicks b) (qspRetimeTicks c)
    exact .tri
      (qspPadTo_clock _ _ T ha hg.1 (by rw [qspMachineClock_odd ha, ho]))
      (qspPadTo_clock _ _ T hb hg.2.1 (by rw [qspMachineClock_odd hb, ho]))
      (qspPadTo_clock _ _ T hc hg.2.2 (by rw [qspMachineClock_odd hc, ho]))
end

mutual
theorem qspRetime_denote (p : qto14Prog) : qto14Denote (qspRetimeProg p) = qto14Denote p := by
  cases p with
  | mk b body =>
    cases b <;> simp [qspRetimeProg, qto14Denote, qspRetime_body_denote body]
theorem qspRetime_body_denote (body : qto14Body) :
    qto14BodyDenote (qspRetimeBody body) = qto14BodyDenote body := by
  cases body with
  | stem => rfl
  | push u => rfl
  | root => rfl
  | phase => rfl
  | rot p => simp [qspRetimeBody, qto14BodyDenote, qspRetime_denote p]
  | seq p q => simp [qspRetimeBody, qto14BodyDenote, qspRetime_denote p, qspRetime_denote q]
  | tri a b c =>
    simp [qspRetimeBody, qto14BodyDenote, qspPadTo_denote,
      qspRetime_denote a, qspRetime_denote b, qspRetime_denote c]
end

def qspMachineProgram {n : Nat} (p : qspSource n) : qtm14TimedProg :=
  ⟨qspRetimeProg (qspTreeSource p), qspRetimeTicks (qspTreeSource p),
    qspRetime_clock (qspTreeSource p)⟩

def qspMachineObservation {n : Nat} (p : qspSource n) : Nat := (qspMachineProgram p).ticks + 2

theorem qspMachineProgram_denote {n : Nat} (p : qspSource n) :
    qto14Denote (qspMachineProgram p).prog = qto14Denote (qspTreeSource p) :=
  qspRetime_denote (qspTreeSource p)

theorem qspMachineExample_times :
    (qspMachineProgram qspExample).ticks = 225 ∧ qspMachineObservation qspExample = 227 := by
  constructor <;> rfl

end Gat
end TreeCalculus
