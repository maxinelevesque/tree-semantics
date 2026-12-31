/-
# Operational correctness of generated polynomial clocks

**`rpc14MachineClock_spec`** proves actual FO execution of the generated clock:
on unary normal input `n` and arbitrary safe tail `s`, its entry returns
`rptStems (C*(n+1)^d) s`. The proof follows the generated calls and fold; it
does not provide the desired clock as an unchecked evaluator argument.

Not proved here. Word-length conversion, clocked machine iteration and final
word-output correctness are separate compiler obligations.
-/
import TreeCalculus.ReflPolyMachineClock

namespace TreeCalculus
namespace Tree

def rpc14MachineUnarySpec (P : List FO) (f : Nat) (F : Nat → Nat) : Prop :=
  ∀ n s, Run P [fork (num n) s] (.call f (.var 0)) (rptStems (F n) s)

theorem rpc14MachineApply_run {P : List FO} {f : Nat} {a r : Tree}
    (h : Run P [a] (.call f (.var 0)) r) {env : List Tree} {e : FO}
    (ha : Run P env e a) : Run P env (.call f e) r := by
  cases h with
  | call hx hf hb =>
    cases hx with
    | var hv =>
      cases hv
      exact .call ha hf hb

theorem rpc14MachineUnary_prefix {defs : List RptDef} (more : List RptDef)
    {f : Nat} {F : Nat → Nat} (h : rpc14MachineUnarySpec (rptProg defs) f F) :
    rpc14MachineUnarySpec (rptProg (defs ++ more)) f F := by
  intro n s
  exact rpc14MachineRun_prefix more (h n s)

theorem rpc14MachineReplicate_encode (C : Nat) (s : Tree) :
    rpcEncode (List.replicate C false) s = rptStems C s := by
  induction C with
  | zero => rfl
  | succ C ih => simp [List.replicate_succ, rpcEncode, rptStems, ih]

theorem rpc14MachineClockG_run (P : List FO) (f g : Nat) (F : Nat → Nat)
    (hf : rpc14MachineUnarySpec P f F) (x : Tree) (p : Nat) (s : Tree) :
    Run P [fork (fork x (num p)) s] ((RptDef.plain (rpc14MachineClockGFO f)).body g)
      (rptStems (F p) s) := by
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  exact rpc14MachineApply_run (hf p s) (.fork (.var rfl) (.var rfl))

theorem rpc14MachineClockFold_run (P : List FO) (f g prev : Nat) (F : Nat → Nat)
    (hf : P[f]? = some (rptFoldBody f g g g .keep .keep .keep))
    (hg : P[g]? = some ((RptDef.plain (rpc14MachineClockGFO prev)).body g))
    (hp : rpc14MachineUnarySpec P prev F) : ∀ n p s,
    Run P [fork (fork (num n) (num p)) s] (rptFoldBody f g g g .keep .keep .keep)
      (rptStems ((n+1) * F p) s) := by
  intro n
  induction n with
  | zero =>
    intro p s
    have hr : Run P [fork (fork (num 0) (num p)) s]
        (rptFoldBody f g g g .keep .keep .keep) (rptStems (F p) s) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseLeaf (.var rfl)
      exact .call (.fork (.var rfl) (.var rfl)) hg (rpc14MachineClockG_run P prev g F hp leaf p s)
    simpa using hr
  | succ n ih =>
    intro p s
    have hr : Run P [fork (fork (num (n+1)) (num p)) s]
        (rptFoldBody f g g g .keep .keep .keep)
        (rptStems (F p) (rptStems ((n+1) * F p) s)) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseStem (.var rfl)
      exact .call
        (.fork (.var rfl)
          (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf (ih p s))) hg
        (rpc14MachineClockG_run P prev g F hp (num (n+1)) p (rptStems ((n+1) * F p) s))
    simpa only [rptStems_add, Nat.succ_mul] using hr

theorem rpc14MachineClockMore_spec (defs : List RptDef) (F : Nat → Nat)
    (hp : rpc14MachineUnarySpec (rptProg defs) (defs.length-1) F) :
    rpc14MachineUnarySpec (rptProg (rpc14MachineClockMore defs))
      ((rpc14MachineClockMore defs).length-1) (fun n => (n+1) * F n) := by
  let G := RptDef.plain (rpc14MachineClockGFO (defs.length-1))
  let T := RptDef.fold defs.length defs.length defs.length .keep .keep .keep
  let W := RptDef.plain (rpc14MachineClockWrapFO (defs.length+1))
  let Dg := defs ++ [G]
  let Dt := Dg ++ [T]
  let Dw := Dt ++ [W]
  have hD : rpc14MachineClockMore defs = Dw := rfl
  have hp' : rpc14MachineUnarySpec (rptProg Dw) (defs.length-1) F :=
    rpc14MachineUnary_prefix [W] (rpc14MachineUnary_prefix [T] (rpc14MachineUnary_prefix [G] hp))
  have hg : (rptProg Dw)[defs.length]? = some (G.body defs.length) :=
    rpc14MachineProg_prefix [W] (rpc14MachineProg_prefix [T] (rpc14MachineProg_last defs G))
  have ht : (rptProg Dw)[defs.length+1]? = some (T.body (defs.length+1)) := by
    have hh := rpc14MachineProg_prefix [W] (rpc14MachineProg_last Dg T)
    simpa [Dw, Dt, Dg] using hh
  have hw : (rptProg Dw)[defs.length+2]? = some (W.body (defs.length+2)) := by
    have hh := rpc14MachineProg_last Dt W
    simpa [Dw, Dt, Dg, Nat.add_assoc] using hh
  have hi : (rpc14MachineClockMore defs).length-1 = defs.length+2 := by
    simp [rpc14MachineClockMore]
  rw [hi, hD]
  intro n s
  apply Run.call (.var rfl) hw
  apply Run.caseFork (.var rfl)
  exact .call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) ht
    (rpc14MachineClockFold_run (rptProg Dw) (defs.length+1) defs.length (defs.length-1) F ht hg hp' n n s)

theorem rpc14MachineClock_spec (base : List RptDef) (C d : Nat) :
    rpc14MachineUnarySpec (rptProg (rpc14MachineClockDefs base C d))
      (rpc14MachineClockEntry base C d) (fun n => C * (n+1)^d) := by
  induction d with
  | zero =>
    intro n s
    have hi : rpc14MachineClockEntry base C 0 = base.length := by
      simp [rpc14MachineClockEntry, rpc14MachineClockDefs]
    rw [hi]
    apply Run.call (.var rfl) (rpc14MachineProg_last base (.plain (rpc14MachineClockBaseFO C)))
    apply Run.caseFork (.var rfl)
    simpa [rpc14MachineClockBaseFO, rpc14MachineReplicate_encode] using
      rpc14MachinePrefix_run _ _ (List.replicate C false) (.var 0) s (.var rfl)
  | succ d ih =>
    have hh := rpc14MachineClockMore_spec (rpc14MachineClockDefs base C d)
      (fun n => C * (n+1)^d) ih
    intro n s
    simpa [rpc14MachineClockDefs, rpc14MachineClockEntry, Nat.pow_succ,
      Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh n s

end Tree
end TreeCalculus
