/-
# Computed encodings and external schedule storage

All logical bits use the existing equal-size FLL/SSL convention. Clock and
data codes are injective and have a source-derived node bound. External
classical schedule storage is computed and bounded separately.

Not proved here. Node/strand bounds do not price qtm14 stacks, physical
allocation, or hardware synthesis. The external schedule is not silently
included in the smaller evolving-register bound.
-/
import TreeCalculus.QTreeSyncPushSource
import TreeCalculus.QTreeEnc

namespace TreeCalculus
namespace Gat

def qspBit : Bool → Tree
  | false => .fork .leaf .leaf
  | true => .stem (.stem .leaf)

def qspEncode : (n : Nat) → qspBits n → Tree → Tree
  | 0, _, r => r
  | n + 1, (b, x), r => .fork (qspBit b) (qspEncode n x r)

theorem qspBit_injective {a b : Bool} (h : qspBit a = qspBit b) : a = b := by
  cases a <;> cases b <;> simp_all [qspBit]

theorem qspEncode_injective (n : Nat) (r : Tree) {x y : qspBits n}
    (h : qspEncode n x r = qspEncode n y r) : x = y := by
  induction n with
  | zero => cases x; cases y; rfl
  | succ n ih =>
    rcases x with ⟨a, x⟩
    rcases y with ⟨b, y⟩
    have he := Tree.fork.inj h
    have hab := qspBit_injective he.1
    have hxy := ih he.2
    cases hab
    cases hxy
    rfl

theorem qspEncode_size (n : Nat) (x : qspBits n) (r : Tree) :
    (qspEncode n x r).size = 4 * n + r.size := by
  induction n with
  | zero => simp [qspEncode]
  | succ n ih =>
    rcases x with ⟨b, x⟩
    cases b <;> simp [qspEncode, qspBit, Tree.size, ih, Nat.mul_succ] <;> omega

abbrev qspRegister {n : Nat} (p : qspSource n) := Fin (qspTime p + 1) × qspBits n

def qspRegisterCode {n : Nat} (p : qspSource n) (s : qspRegister p) : Tree :=
  .fork (qtc15Unary s.1.val) (qspEncode n s.2 .leaf)

theorem qspRegisterCode_injective {n : Nat} (p : qspSource n) {s t : qspRegister p}
    (h : qspRegisterCode p s = qspRegisterCode p t) : s = t := by
  rcases s with ⟨j, x⟩
  rcases t with ⟨k, y⟩
  have he := Tree.fork.inj h
  have hj : j = k := Fin.ext (qtc15Unary_injective he.1)
  have hx := qspEncode_injective n .leaf he.2
  cases hj
  cases hx
  rfl

theorem qspRegister_bound {n : Nat} (p : qspSource n) (s : qspRegister p) :
    (qspRegisterCode p s).size ≤ qspTime p + 4 * n + 3 := by
  have := s.1.isLt
  simp only [qspRegisterCode, Tree.size, qtc15Unary_size, qspEncode_size]
  omega

def qspGateCode {n : Nat} : qspGate n → Tree
  | .idle => .leaf
  | .sign b => .stem (qspBit b)
  | .root b => .fork (.stem .leaf) (qspBit b)
  | .mux a b => .fork (.stem (.stem .leaf)) (.fork (qspGateCode a) (qspGateCode b))

def qspGateBound : Nat → Nat
  | 0 => 6
  | n + 1 => 2 * qspGateBound n + 5

theorem qspGateBound_ge (n : Nat) : 6 ≤ qspGateBound n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [qspGateBound]; omega

theorem qspGateCode_bound {n : Nat} (g : qspGate n) :
    (qspGateCode g).size ≤ qspGateBound n := by
  induction g with
  | @idle n => simpa [qspGateCode, Tree.size] using (Nat.le_trans (by decide : 1 ≤ 6) (qspGateBound_ge n))
  | @sign n b =>
    have h := qspGateBound_ge n
    cases b <;> simp [qspGateCode, qspBit, Tree.size] <;> omega
  | @root n b =>
    have h := qspGateBound_ge (n + 1)
    cases b <;> simp [qspGateCode, qspBit, Tree.size] <;> omega
  | mux a b iha ihb => simp only [qspGateCode, Tree.size, qspGateBound]; omega

theorem qspGateBound_closed (n : Nat) : qspGateBound n + 5 = 11 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp only [qspGateBound, Nat.pow_succ]; omega

def qspScheduleCode {n : Nat} : List (qspGate n) → Tree
  | [] => .leaf
  | g :: gs => .fork (qspGateCode g) (qspScheduleCode gs)

theorem qspScheduleCode_bound {n : Nat} (gs : List (qspGate n)) :
    (qspScheduleCode gs).size ≤ gs.length * (qspGateBound n + 1) + 1 := by
  induction gs with
  | nil => simp [qspScheduleCode, Tree.size]
  | cons g gs ih =>
    have hg := qspGateCode_bound g
    simp only [qspScheduleCode, Tree.size, List.length_cons, Nat.succ_mul]
    omega

theorem qspCompiled_storage {n : Nat} (p : qspSource n) :
    (qspScheduleCode (qspCompile p)).size ≤ qspTime p * (qspGateBound n + 1) + 1 := by
  simpa only [qspCompile_length] using qspScheduleCode_bound (qspCompile p)

/-- This cost model counts a clocked scheduled instruction or a clock-only inverse
transition as one. A nested mux has a separate external code bound above;
its cost is not asserted to be one primitive circuit gate. -/
def qspCleanTicks {n : Nat} (p : qspSource n) : Nat := qspTime p + qspTime p

theorem qspCleanTicks_exact {n : Nat} (p : qspSource n) :
    qspCleanTicks p = 2 * qspTime p := by simp [qspCleanTicks, Nat.two_mul]

end Gat
end TreeCalculus
