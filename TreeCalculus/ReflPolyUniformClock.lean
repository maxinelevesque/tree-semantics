/-
# Fixed-per-degree clocks with a charged variable coefficient

**`rpu14Clock_checked`** constructs one accepted program for each degree;
the coefficient remains unary normal-input data. **`rpu14Clock_spec`**
executes that program and returns exactly the unary clock
`C * |fork x (num C)|^d`, with every clock-construction call and fold
inside the checked program.

Not proved here. Clock construction alone does not validate a descriptor or
derive an intermediate-copy majorant for its all-rule interpretation.
-/
import TreeCalculus.ReflPolyUniformMachineProg

namespace TreeCalculus
namespace Tree

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def rpu14ClockBaseFO : FO :=
  .case (.var 1) (.var 0) (.var 1)
    (.call 12 (.fork (.fork (.var 0) .leaf) (.var 2)))

def rpu14ClockBaseDefs : List RptDef := rpu14FullDefs++
  [.plain (.var 0),.plain (.stem (.var 0)),
   .fold 10 11 11 .keep .keep .keep,.plain rpu14ClockBaseFO]

def rpu14ClockDefs : Nat → List RptDef
  | 0 => rpu14ClockBaseDefs
  | d+1 => rpc14MachineClockMore (rpu14ClockDefs d)

def rpu14ClockEntry (d : Nat) : Nat := (rpu14ClockDefs d).length-1

theorem rpu14ClockBase_checked :
    rpc14MachineChecked rpu14ClockBaseDefs ∧
      rpc14MachineKnown (rpc14MachineSigs rpu14ClockBaseDefs) 13 := by
  constructor
  · unfold rpc14MachineChecked
    decide +kernel
  · refine ⟨((rpc14MachineSigs rpu14ClockBaseDefs)[13]?).getD ⟨.c 0,.c 0,0⟩,?_,?_⟩
    · decide +kernel
    · decide +kernel

theorem rpu14Clock_checked (d : Nat) : rpc14MachineChecked (rpu14ClockDefs d) ∧
    rpc14MachineKnown (rpc14MachineSigs (rpu14ClockDefs d)) (rpu14ClockEntry d) := by
  induction d with
  | zero => exact rpu14ClockBase_checked
  | succ d ih => exact rpc14MachineClockMore_checked _ ih.1 ih.2

def rpu14UnarySpec (P : List FO) (f : Nat) (F : Tree → Nat) : Prop :=
  ∀ n s, Run P [fork n s] (.call f (.var 0)) (rptStems (F n) s)

theorem rpu14ClockFold_run (P : List FO) (f g prev : Nat) (F : Tree → Nat)
    (hf : P[f]?=some (rptFoldBody f g g g .keep .keep .keep))
    (hg : P[g]?=some ((RptDef.plain (rpc14MachineClockGFO prev)).body g))
    (hp : rpu14UnarySpec P prev F) : ∀ t p s,
    Run P [fork (fork t p) s] (rptFoldBody f g g g .keep .keep .keep)
      (rptStems (t.size*F p) s) := by
  intro t
  induction t with
  | leaf =>
    intro p s
    have hprev := hp p s
    have hr : Run P [fork (fork leaf p) s]
        ((RptDef.plain (rpc14MachineClockGFO prev)).body g) (rptStems (F p) s) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      exact rpc14MachineApply_run hprev (.fork (.var rfl) (.var rfl))
    simpa only [size,Nat.one_mul] using
      (show Run P [fork (fork leaf p) s] (rptFoldBody f g g g .keep .keep .keep)
        (rptStems (F p) s) from
        .caseFork (.var rfl) (.caseFork (.var rfl) (.caseLeaf (.var rfl)
          (.call (.fork (.var rfl) (.var rfl)) hg hr))))
  | stem t ih =>
    intro p s
    have hprev := hp p (rptStems (t.size*F p) s)
    have hr : Run P [fork (fork (stem t) p) (rptStems (t.size*F p) s)]
        ((RptDef.plain (rpc14MachineClockGFO prev)).body g)
        (rptStems (F p) (rptStems (t.size*F p) s)) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      exact rpc14MachineApply_run hprev (.fork (.var rfl) (.var rfl))
    have he : Run P [fork (fork (stem t) p) s]
        (rptFoldBody f g g g .keep .keep .keep)
        (rptStems (F p) (rptStems (t.size*F p) s)) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseStem (.var rfl)
      exact .call (.fork (.var rfl)
        (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf (ih p s))) hg hr
    simpa only [rptStems_add,size,Nat.add_mul,Nat.one_mul] using he
  | fork u v ihu ihv =>
    intro p s
    have hu := ihu p s
    have hv := ihv p (rptStems (u.size*F p) s)
    have hprev := hp p (rptStems (v.size*F p) (rptStems (u.size*F p) s))
    have hr : Run P [fork (fork (fork u v) p)
        (rptStems (v.size*F p) (rptStems (u.size*F p) s))]
        ((RptDef.plain (rpc14MachineClockGFO prev)).body g)
        (rptStems (F p) (rptStems (v.size*F p) (rptStems (u.size*F p) s))) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      exact rpc14MachineApply_run hprev (.fork (.var rfl) (.var rfl))
    have he : Run P [fork (fork (fork u v) p) s]
        (rptFoldBody f g g g .keep .keep .keep)
        (rptStems (F p) (rptStems (v.size*F p) (rptStems (u.size*F p) s))) := by
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      apply Run.caseFork (.var rfl)
      exact .call (.fork (.var rfl)
        (.call (.fork (.fork (.var rfl) (.var rfl))
          (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf hu)) hf hv)) hg hr
    simpa only [rptStems_add,size,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using he

theorem rpu14ClockMore_spec (defs : List RptDef) (F : Tree → Nat)
    (hp : rpu14UnarySpec (rptProg defs) (defs.length-1) F) :
    rpu14UnarySpec (rptProg (rpc14MachineClockMore defs))
      ((rpc14MachineClockMore defs).length-1) (fun n => n.size*F n) := by
  let G := RptDef.plain (rpc14MachineClockGFO (defs.length-1))
  let T := RptDef.fold defs.length defs.length defs.length .keep .keep .keep
  let W := RptDef.plain (rpc14MachineClockWrapFO (defs.length+1))
  let Dg := defs++[G]
  let Dt := Dg++[T]
  let Dw := Dt++[W]
  have hp' : rpu14UnarySpec (rptProg Dw) (defs.length-1) F := by
    intro n s
    exact rpc14MachineRun_prefix [W] (rpc14MachineRun_prefix [T]
      (rpc14MachineRun_prefix [G] (hp n s)))
  have hg : (rptProg Dw)[defs.length]?=some (G.body defs.length) :=
    rpc14MachineProg_prefix [W] (rpc14MachineProg_prefix [T] (rpc14MachineProg_last defs G))
  have ht : (rptProg Dw)[defs.length+1]?=some (T.body (defs.length+1)) := by
    simpa [Dw,Dt,Dg] using rpc14MachineProg_prefix [W] (rpc14MachineProg_last Dg T)
  have hw : (rptProg Dw)[defs.length+2]?=some (W.body (defs.length+2)) := by
    simpa [Dw,Dt,Dg,Nat.add_assoc] using rpc14MachineProg_last Dt W
  have hi : (rpc14MachineClockMore defs).length-1=defs.length+2 := by simp [rpc14MachineClockMore]
  rw [hi]
  change rpu14UnarySpec (rptProg Dw) (defs.length+2) _
  intro n s
  apply Run.call (.var rfl) hw
  apply Run.caseFork (.var rfl)
  exact .call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) ht
    (rpu14ClockFold_run (rptProg Dw) (defs.length+1) defs.length (defs.length-1) F ht hg hp' n n s)

def rpu14ClockCount : Tree → Nat
  | leaf => 0
  | stem t => rpu14ClockCount t+1
  | fork u v => rpu14ClockCount u+rpu14ClockCount v+1

def rpu14ClockCoefficient : Tree → Nat
  | fork _ C => rpu14ClockCount C
  | _ => 0

theorem rpu14ClockCount_num (n : Nat) : rpu14ClockCount (num n)=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num,rpu14ClockCount,ih]

theorem rpu14ClockBase_run (n s : Tree) :
    Run (rptProg rpu14ClockBaseDefs) [fork n s]
      ((RptDef.plain rpu14ClockBaseFO).body 13)
      (rptStems (rpu14ClockCoefficient n) s) := by
  have hfold : ∀ t p s,
      Run (rptProg rpu14ClockBaseDefs) [fork (fork t p) s]
        (rptFoldBody 12 10 11 11 .keep .keep .keep) (rptStems (rpu14ClockCount t) s) := by
    intro t
    induction t with
    | leaf =>
      intro p s
      have hid : Run (rptProg rpu14ClockBaseDefs) [fork (fork leaf p) s]
          ((RptDef.plain (.var 0)).body 10) s := by repeat rpt_step
      repeat rpt_step
    | stem t ih =>
      intro p s
      have hrec := ih p s
      have hinc : Run (rptProg rpu14ClockBaseDefs) [fork (fork (stem t) p)
          (rptStems (rpu14ClockCount t) s)]
          ((RptDef.plain (.stem (.var 0))).body 11)
          (rptStems (rpu14ClockCount (stem t)) s) := by repeat rpt_step
      repeat rpt_step
    | fork u v ihu ihv =>
      intro p s
      have hu := ihu p s
      have hv := ihv p (rptStems (rpu14ClockCount u) s)
      have hinc : Run (rptProg rpu14ClockBaseDefs) [fork (fork (fork u v) p)
          (rptStems (rpu14ClockCount v) (rptStems (rpu14ClockCount u) s))]
          ((RptDef.plain (.stem (.var 0))).body 11)
          (stem (rptStems (rpu14ClockCount v) (rptStems (rpu14ClockCount u) s))) := by repeat rpt_step
      have he : Run (rptProg rpu14ClockBaseDefs) [fork (fork (fork u v) p) s]
          (rptFoldBody 12 10 11 11 .keep .keep .keep)
          (stem (rptStems (rpu14ClockCount v) (rptStems (rpu14ClockCount u) s))) := by
        repeat rpt_step
      simpa only [rpu14ClockCount,rptStems,rptStems_add] using he
  cases n with
  | leaf => repeat rpt_step
  | stem t => repeat rpt_step
  | fork x C =>
    have hf := hfold C leaf s
    repeat rpt_step

theorem rpu14Clock_unary_spec (d : Nat) :
    rpu14UnarySpec (rptProg (rpu14ClockDefs d)) (rpu14ClockEntry d)
      (fun n => rpu14ClockCoefficient n*n.size^d) := by
  induction d with
  | zero =>
    intro n s
    change Run (rptProg rpu14ClockBaseDefs) [fork n s] (.call 13 (.var 0)) _
    simpa only [Nat.pow_zero,Nat.mul_one] using
      (show Run (rptProg rpu14ClockBaseDefs) [fork n s]
        (.call 13 (.var 0)) (rptStems (rpu14ClockCoefficient n) s) from
        .call (.var rfl) rfl (rpu14ClockBase_run n s))
  | succ d ih =>
    have hh := rpu14ClockMore_spec (rpu14ClockDefs d)
      (fun n => rpu14ClockCoefficient n*n.size^d) ih
    intro n s
    simpa only [rpu14ClockDefs,rpu14ClockEntry,Nat.pow_succ,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hh n s

/-- Operational clock correctness on every literal coefficient input. -/
theorem rpu14Clock_spec (d : Nat) (x : Tree) (C : Nat) (s : Tree) :
    Run (rptProg (rpu14ClockDefs d)) [fork (fork x (num C)) s]
      (.call (rpu14ClockEntry d) (.var 0))
      (rptStems (C*(fork x (num C)).size^d) s) := by
  simpa only [rpu14ClockCoefficient,rpu14ClockCount_num] using
    rpu14Clock_unary_spec d (fork x (num C)) s

end Tree
end TreeCalculus
