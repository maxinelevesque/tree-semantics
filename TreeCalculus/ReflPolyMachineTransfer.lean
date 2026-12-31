/-
# Checked local stack transfers

**`rpc14MachineTransfer_an`** states that every generated finite stack update
is accepted by the actual `rptAn`, with safe coefficient exactly one.
**`rpc14MachineTransfer_run`** states that its generated plain definition
computes the independent stack operation on every pair of words, including
empty-stack pops. The retained tails occur once in the generated body.

Not proved here. Local transfers alone do not provide table dispatch, clock
generation, machine iteration, or a completeness theorem.
-/
import TreeCalculus.ReflPolyMachine

namespace TreeCalculus
namespace Tree

def rpc14MachineAn (sigs : List RptSig) (Γ : List RptK) (e : FO) (cs : List Nat) : Prop :=
  ∃ st sz, rptAn sigs Γ e = some (st, sz, cs)

def rpc14MachineNumFO : Nat → FO
  | 0 => .leaf
  | n + 1 => .stem (rpc14MachineNumFO n)

def rpc14MachinePrefix : List Bool → FO → FO
  | [], e => e
  | false :: w, e => .stem (rpc14MachinePrefix w e)
  | true :: w, e => .fork .leaf (rpc14MachinePrefix w e)

def rpc14MachineDrop (pop : Bool) (i : Nat) : FO :=
  if pop then .case (.var i) .leaf (.var 0) (.var 0) else .var i

def rpc14MachineUpdateFO (pop : Bool) (push : List Bool) (i : Nat) : FO :=
  rpc14MachinePrefix push (rpc14MachineDrop pop i)

def rpc14MachineTransferPC : Option Rpc14WordMachineInstr → Nat
  | none => 0
  | some a => a.next + 1

def rpc14MachineTransferLeft (a : Option Rpc14WordMachineInstr) : FO :=
  match a with
  | none => .var 1
  | some a => rpc14MachineUpdateFO a.popLeft a.pushLeft 1

def rpc14MachineTransferRight (a : Option Rpc14WordMachineInstr) : FO :=
  match a with
  | none => .var 0
  | some a => rpc14MachineUpdateFO a.popRight a.pushRight 0

/-- Environments after the two splits are `[right,left,pair,state,cfg,n,arg]`.
The parent values are discarded; only the two stack fields are retained. -/
def rpc14MachineTransferFO (a : Option Rpc14WordMachineInstr) : FO :=
  .case (.var 0) .leaf .leaf
    (.case (.var 0) .leaf .leaf
      (.fork (rpc14MachineNumFO (rpc14MachineTransferPC a))
        (.fork (rpc14MachineTransferLeft a) (rpc14MachineTransferRight a))))

def rpc14MachineTransferValue (a : Option Rpc14WordMachineInstr) (c : Rpc14WordMachineCfg) :
    Rpc14WordMachineCfg :=
  match a with
  | none => ⟨0, c.left, c.right⟩
  | some a => rpc14MachineAct a c

theorem rpc14MachineUnit_nonzero (i : Nat) : rptZero (rptUnit i) = false := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [rptUnit, rptZero] using ih

theorem rpc14MachineSmul_one (cs : List Nat) : rptVSmul 1 cs = cs := by
  simp [rptVSmul]

theorem rpc14MachineNum_an (sigs : List RptSig) (Γ : List RptK) (n : Nat) :
    rpc14MachineAn sigs Γ (rpc14MachineNumFO n) [] := by
  induction n with
  | zero => exact ⟨_, _, rfl⟩
  | succ n ih =>
    obtain ⟨st, sz, h⟩ := ih
    simp [rpc14MachineAn, rpc14MachineNumFO, rptAn, h]

theorem rpc14MachinePrefix_an (sigs : List RptSig) (Γ : List RptK)
    (w : List Bool) (e : FO) (cs : List Nat) (h : rpc14MachineAn sigs Γ e cs) :
    rpc14MachineAn sigs Γ (rpc14MachinePrefix w e) cs := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    obtain ⟨st, sz, he⟩ := ih
    cases b <;> simp [rpc14MachineAn, rpc14MachinePrefix, rptAn, he, rptVAdd]

theorem rpc14MachineDrop_an (sigs : List RptSig) (Γ : List RptK)
    (pop : Bool) (i : Nat) (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (rpc14MachineDrop pop i) (rptUnit i) := by
  cases pop with
  | false => simp [rpc14MachineAn, rpc14MachineDrop, rptAn, hi]
  | true =>
    simp [rpc14MachineAn, rpc14MachineDrop, rptAn, hi, rpc14MachineUnit_nonzero,
      rptUnit, rptM, rptSplit, rptVMax, rptVAdd, rpc14MachineSmul_one]

theorem rpc14MachineUpdate_an (sigs : List RptSig) (Γ : List RptK)
    (pop : Bool) (push : List Bool) (i : Nat) (hi : Γ[i]? = some .sf) :
    rpc14MachineAn sigs Γ (rpc14MachineUpdateFO pop push i) (rptUnit i) :=
  rpc14MachinePrefix_an sigs Γ push _ _ (rpc14MachineDrop_an sigs Γ pop i hi)

theorem rpc14MachineTransfer_an (sigs : List RptSig) : ∀ a,
    rpc14MachineAn sigs [.sf, .nrm, .no] (rpc14MachineTransferFO a) [1] := by
  intro a
  have hl : rpc14MachineAn sigs [.sf, .sf, .sf, .sf, .sf, .nrm, .no]
      (rpc14MachineTransferLeft a) [0, 1] := by
    cases a with
    | none => exact ⟨_, _, rfl⟩
    | some a => exact rpc14MachineUpdate_an _ _ _ _ 1 rfl
  have hr : rpc14MachineAn sigs [.sf, .sf, .sf, .sf, .sf, .nrm, .no]
      (rpc14MachineTransferRight a) [1] := by
    cases a with
    | none => exact ⟨_, _, rfl⟩
    | some a => exact rpc14MachineUpdate_an _ _ _ _ 0 rfl
  obtain ⟨sl, zl, hl⟩ := hl
  obtain ⟨sr, zr, hr⟩ := hr
  obtain ⟨sn, zn, hn⟩ := rpc14MachineNum_an sigs
    [.sf, .sf, .sf, .sf, .sf, .nrm, .no] (rpc14MachineTransferPC a)
  simp [rpc14MachineAn, rpc14MachineTransferFO, rptAn, hl, hr, hn, rptUnit, rptZero,
    rptM, rptSplit, rptVAdd, rptVMax, rptVSmul, rptMulC]

theorem rpc14MachineTransfer_defSig (sigs : List RptSig) (a : Option Rpc14WordMachineInstr) :
    ∃ σ, rptDefSig sigs (.plain (rpc14MachineTransferFO a)) = some σ ∧ σ.c = 1 := by
  obtain ⟨st, sz, h⟩ := rpc14MachineTransfer_an sigs a
  simp [rptDefSig, h, rptSplit]

theorem rpc14MachineNum_run (P : List FO) (env : List Tree) (n : Nat) :
    Run P env (rpc14MachineNumFO n) (num n) := by
  induction n with
  | zero => exact .leaf
  | succ n ih => exact .stem ih

theorem rpc14MachinePrefix_run (P : List FO) (env : List Tree) (w : List Bool)
    (e : FO) (t : Tree) (h : Run P env e t) :
    Run P env (rpc14MachinePrefix w e) (rpcEncode w t) := by
  induction w with
  | nil => exact h
  | cons b w ih =>
    cases b with
    | false => exact .stem ih
    | true => exact .fork .leaf ih

theorem rpc14MachineDrop_run (P : List FO) (env : List Tree) (pop : Bool)
    (i : Nat) (w : List Bool) (hi : env[i]? = some (rpcEncode w leaf)) :
    Run P env (rpc14MachineDrop pop i) (rpcEncode (if pop then w.tail else w) leaf) := by
  cases pop with
  | false => exact .var hi
  | true =>
    cases w with
    | nil => exact .caseLeaf (.var hi) .leaf
    | cons b w =>
      cases b with
      | false => exact .caseStem (.var hi) (.var rfl)
      | true => exact .caseFork (.var hi) (.var rfl)

theorem rpc14MachineUpdate_run (P : List FO) (env : List Tree) (pop : Bool)
    (push : List Bool) (i : Nat) (w : List Bool)
    (hi : env[i]? = some (rpcEncode w leaf)) :
    Run P env (rpc14MachineUpdateFO pop push i)
      (rpcEncode (rpc14MachineStack pop push w) leaf) := by
  rw [rpc14MachineStack, rpcEncode_append]
  exact rpc14MachinePrefix_run _ _ _ _ _ (rpc14MachineDrop_run P env pop i w hi)

theorem rpc14MachineTransfer_run (P : List FO) (a : Option Rpc14WordMachineInstr)
    (f : Nat) (n : Tree) (c : Rpc14WordMachineCfg) :
    Run P [fork n (rpc14MachineEncode c)]
      ((RptDef.plain (rpc14MachineTransferFO a)).body f)
      (rpc14MachineEncode (rpc14MachineTransferValue a c)) := by
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  cases a with
  | none => exact .fork (rpc14MachineNum_run _ _ _) (.fork (.var rfl) (.var rfl))
  | some a =>
    exact .fork (rpc14MachineNum_run _ _ _)
      (.fork (rpc14MachineUpdate_run _ _ _ _ 1 c.left rfl)
        (rpc14MachineUpdate_run _ _ _ _ 0 c.right rfl))

end Tree
end TreeCalculus
