/-
# Independent finite two-stack word machines

The cell alphabet is Boolean; an empty stack is a separately observable blank.
Each finite table entry can pop either top cell, prefix fixed words, and change
finite control. State zero is explicitly done and absorbing. Missing table
entries enter that state. This standard two-stack presentation keeps cell
movement separate from its subsequent checked compilation.

**`rpc14MachineIter_done`** states that a done configuration remains unchanged
for every further number of steps. **`rpc14MachineIter_add`** composes step
counts. **`rpc14MachineStack_length`** bounds the length increase of each local
update by its fixed prefix length, without copying the retained stack.

The safe/normal compilation follows the affine safe-recursion discipline of
Bellantoni--Cook [prior-cost: Rec], Leivant [Rec] and Hofmann LFPL [Mem], with
the read levels recorded in round12-lit.md section I. No novelty is claimed.

Not proved here. This independent model alone is not a checked interpreter,
a checked machine compiler, or a Bellantoni--Cook equivalence theorem.
-/
import TreeCalculus.ReflPolyComp

namespace TreeCalculus
namespace Tree

structure Rpc14WordMachineInstr where
  next : Nat
  popLeft : Bool
  pushLeft : List Bool
  popRight : Bool
  pushRight : List Bool
  deriving DecidableEq, Repr

/-- A finite table. Rows are active states, columns are the nine pairs of
empty/false/true top observations. Absent rows or columns halt. -/
structure Rpc14WordMachine where
  table : List (List (Option Rpc14WordMachineInstr))
  start : Nat
  outputLeft : Bool
  deriving DecidableEq, Repr

structure Rpc14WordMachineCfg where
  pc : Nat
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def rpc14MachineTag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def rpc14MachineLookup (M : Rpc14WordMachine) (q : Nat)
    (l r : Option Bool) : Option Rpc14WordMachineInstr :=
  ((M.table[q]?).getD [])[3 * rpc14MachineTag l + rpc14MachineTag r]?.join

def rpc14MachineStack (pop : Bool) (push w : List Bool) : List Bool :=
  push ++ (if pop then w.tail else w)

def rpc14MachineAct (a : Rpc14WordMachineInstr) (c : Rpc14WordMachineCfg) :
    Rpc14WordMachineCfg :=
  ⟨a.next + 1, rpc14MachineStack a.popLeft a.pushLeft c.left,
    rpc14MachineStack a.popRight a.pushRight c.right⟩

def rpc14MachineStep (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg) :
    Rpc14WordMachineCfg :=
  match c.pc with
  | 0 => c
  | q + 1 =>
    match rpc14MachineLookup M q c.left.head? c.right.head? with
    | none => ⟨0, c.left, c.right⟩
    | some a => rpc14MachineAct a c

def rpc14MachineInit (M : Rpc14WordMachine) (w : List Bool) : Rpc14WordMachineCfg :=
  ⟨M.start + 1, [], w⟩

def rpc14MachineIter (M : Rpc14WordMachine) : Nat → Rpc14WordMachineCfg → Rpc14WordMachineCfg
  | 0, c => c
  | n + 1, c => rpc14MachineStep M (rpc14MachineIter M n c)

def rpc14MachineOutput (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg) : List Bool :=
  if M.outputLeft then c.left else c.right

def rpc14MachineResult (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg) : Option (List Bool) :=
  if c.pc = 0 then some (rpc14MachineOutput M c) else none

def rpc14MachineEncode (c : Rpc14WordMachineCfg) : Tree :=
  fork (num c.pc) (fork (rpcEncode c.left leaf) (rpcEncode c.right leaf))

def rpc14MachineClock (C d : Nat) (w : List Bool) : Nat := C * (w.length + 1) ^ d

def rpc14MachineHalts (M : Rpc14WordMachine) (C d : Nat) : Prop :=
  ∀ w, ∃ t, t ≤ rpc14MachineClock C d w ∧
    (rpc14MachineIter M t (rpc14MachineInit M w)).pc = 0

theorem rpc14MachineStack_length (pop : Bool) (push w : List Bool) :
    (rpc14MachineStack pop push w).length ≤ push.length + w.length := by
  cases pop <;> cases w <;> simp [rpc14MachineStack]

theorem rpc14MachineStep_done (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg)
    (h : c.pc = 0) : rpc14MachineStep M c = c := by
  simp [rpc14MachineStep, h]

theorem rpc14MachineIter_done (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg)
    (h : c.pc = 0) (n : Nat) : rpc14MachineIter M n c = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rpc14MachineIter, ih, rpc14MachineStep_done M c h]

theorem rpc14MachineIter_add (M : Rpc14WordMachine) (a b : Nat) (c : Rpc14WordMachineCfg) :
    rpc14MachineIter M (a + b) c = rpc14MachineIter M b (rpc14MachineIter M a c) := by
  induction b with
  | zero => simp [rpc14MachineIter]
  | succ b ih => simp [rpc14MachineIter, ih]

theorem rpc14MachineIter_succ_left (M : Rpc14WordMachine) (n : Nat) (c : Rpc14WordMachineCfg) :
    rpc14MachineIter M (n+1) c = rpc14MachineIter M n (rpc14MachineStep M c) := by
  rw [show n+1 = 1+n by omega, rpc14MachineIter_add]
  rfl

/-- An explicit polynomial halting bound suffices; no least-time oracle enters
the independent word result. -/
theorem rpc14MachineClock_done (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w : List Bool) :
    (rpc14MachineIter M (rpc14MachineClock C d w) (rpc14MachineInit M w)).pc = 0 := by
  obtain ⟨t, ht, hd⟩ := h w
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
  rw [hk, rpc14MachineIter_add, rpc14MachineIter_done M _ hd]
  exact hd

/-- Independent halting word semantics, with no polynomial clock or compiler. -/
def rpc14MachineWordEval (M : Rpc14WordMachine) (w v : List Bool) : Prop :=
  ∃ t, (rpc14MachineIter M t (rpc14MachineInit M w)).pc = 0 ∧
    rpc14MachineOutput M (rpc14MachineIter M t (rpc14MachineInit M w)) = v

theorem rpc14MachineIter_done_of_le (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg)
    (a b : Nat) (hab : a ≤ b) (ha : (rpc14MachineIter M a c).pc = 0) :
    rpc14MachineIter M b c = rpc14MachineIter M a c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [rpc14MachineIter_add, rpc14MachineIter_done M _ ha]

theorem rpc14MachineIter_halting_unique (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg)
    (a b : Nat) (ha : (rpc14MachineIter M a c).pc = 0) (hb : (rpc14MachineIter M b c).pc = 0) :
    rpc14MachineIter M a c = rpc14MachineIter M b c := by
  rcases Nat.le_total a b with hab | hba
  · exact (rpc14MachineIter_done_of_le M c a b hab ha).symm
  · exact rpc14MachineIter_done_of_le M c b a hba hb

theorem rpc14MachineWordEval_det (M : Rpc14WordMachine) (w a b : List Bool)
    (ha : rpc14MachineWordEval M w a) (hb : rpc14MachineWordEval M w b) : a = b := by
  obtain ⟨ta, hta, hva⟩ := ha
  obtain ⟨tb, htb, hvb⟩ := hb
  have hc := rpc14MachineIter_halting_unique M (rpc14MachineInit M w) ta tb hta htb
  rw [hc] at hva
  exact hva.symm.trans hvb

end Tree
end TreeCalculus
