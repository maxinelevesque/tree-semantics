/-
# Checked clocked machine iteration

**`rpc14MachineIter_checked`** assembles the generated table step, word-length
normalizer, polynomial clock and a checked unary fold. **`rpc14MachineIter_run`**
proves that this fold performs exactly the supplied number of independent
machine steps. Done configurations remain unchanged by the independent step.

Not proved here. The final entry still needs to generate its own clock from
the input word and extract the independent output word.
-/
import TreeCalculus.ReflPolyMachineWord

namespace TreeCalculus
namespace Tree

def rpc14MachineRunBase (M : Rpc14WordMachine) : List RptDef :=
  rpc14MachineLengthDefs (rpc14MachineStepDefs M)

def rpc14MachineRunClock (M : Rpc14WordMachine) (C d : Nat) : List RptDef :=
  rpc14MachineClockDefs (rpc14MachineRunBase M) C d

def rpc14MachineIterDefs (M : Rpc14WordMachine) (C d : Nat) : List RptDef :=
  rpc14MachineRunClock M C d ++
    [.fold (rpc14MachineStepDefs M).length (rpc14MachineActions M).length
      (rpc14MachineStepDefs M).length .keep .keep .keep]

def rpc14MachineIterEntry (M : Rpc14WordMachine) (C d : Nat) : Nat :=
  (rpc14MachineRunClock M C d).length

theorem rpc14MachineRunBase_checked (M : Rpc14WordMachine) :
    rpc14MachineChecked (rpc14MachineRunBase M) :=
  (rpc14MachineLength_checked _ (rpc14MachineStep_checked M).1).1

theorem rpc14MachineRunClock_checked (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineChecked (rpc14MachineRunClock M C d) :=
  (rpc14MachineClock_checked _ (rpc14MachineRunBase_checked M) C d).1

theorem rpc14MachineRunClock_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineStepDefs M) (rpc14MachineRunClock M C d) :=
  rpc14MachineExtends_trans (rpc14MachineLength_extends _) (rpc14MachineClock_extends _ C d)

theorem rpc14MachineIter_checked (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineChecked (rpc14MachineIterDefs M C d) ∧
      rpc14MachineKnown (rpc14MachineSigs (rpc14MachineIterDefs M C d))
        (rpc14MachineIterEntry M C d) := by
  have hstep : rpc14MachineKnown (rpc14MachineSigs (rpc14MachineRunClock M C d))
      (rpc14MachineActions M).length :=
    rpc14MachineKnown_extends (rpc14MachineRunClock_extends M C d)
      (rpc14MachineStep_checked M).1 (rpc14MachineRunClock_checked M C d) (rpc14MachineStep_checked M).2
  have hid : rpc14MachineKnown (rpc14MachineSigs (rpc14MachineRunClock M C d))
      (rpc14MachineStepDefs M).length :=
    rpc14MachineKnown_extends (rpc14MachineClock_extends _ C d)
      (rpc14MachineRunBase_checked M) (rpc14MachineRunClock_checked M C d)
      (rpc14MachineLength_id_known _ (rpc14MachineStep_checked M).1)
  exact rpc14MachineChecked_fold (rpc14MachineRunClock_checked M C d)
    _ _ _ hid hstep hid

theorem rpc14MachineIter_run (P : List FO) (M : Rpc14WordMachine) (f i step : Nat)
    (hf : P[f]? = some (rptFoldBody f i step i .keep .keep .keep))
    (hi : P[i]? = some ((RptDef.plain (.var 0)).body i))
    (hs : ∀ n c, Run P [fork n (rpc14MachineEncode c)] (.call step (.var 0))
      (rpc14MachineEncode (rpc14MachineStep M c))) :
    ∀ n p c, Run P [fork (fork (num n) p) (rpc14MachineEncode c)]
      (rptFoldBody f i step i .keep .keep .keep) (rpc14MachineEncode (rpc14MachineIter M n c)) := by
  intro n
  induction n with
  | zero =>
    intro p c
    apply Run.caseFork (.var rfl)
    apply Run.caseFork (.var rfl)
    apply Run.caseLeaf (.var rfl)
    exact .call (.fork (.var rfl) (.var rfl)) hi (rpc14MachineId_run P i _ _)
  | succ n ih =>
    intro p c
    apply Run.caseFork (.var rfl)
    apply Run.caseFork (.var rfl)
    apply Run.caseStem (.var rfl)
    exact rpc14MachineApply_run (hs (fork (num (n+1)) p) (rpc14MachineIter M n c))
      (.fork (.var rfl) (.call (.fork (.fork (.var rfl) (.var rfl)) (.var rfl)) hf (ih p c)))

end Tree
end TreeCalculus
