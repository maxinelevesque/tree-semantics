/-
# Complete execution of the generated clocked word-machine program

**`rpc14MachineEntry_correct`** states exact arbitrary-word agreement between
the compiled tree and the independent table machine after its internally
generated polynomial clock. **`rpc14MachineEntry_cost`** extracts a polynomial
bound for actual `EvalC` rule steps of the whole program, including length,
clock, table dispatch, iteration and output extraction.
**`rpc14MachineClocked_complete`** additionally uses the independent polynomial
halting bound to certify that the returned word is a genuine halting result.

Not proved here. This is completeness for the explicitly declared finite
two-stack word-machine model, not a separately formalized equivalence with
Bellantoni--Cook safe recursion or a universal code-taking interpreter.
-/
import TreeCalculus.ReflPolyMachineEntry

namespace TreeCalculus
namespace Tree

def rpc14MachineWordValue (M : Rpc14WordMachine) (C d : Nat) (w : List Bool) : List Bool :=
  rpc14MachineOutput M (rpc14MachineIter M (rpc14MachineClock C d w) (rpc14MachineInit M w))

theorem rpc14MachineEntry_clock_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineRunClock M C d) (rpc14MachineEntryDefs M C d) :=
  rpc14MachineExtends_trans (rpc14MachineIter_extends M C d) (rpc14MachineEntry_extends M C d)

theorem rpc14MachineEntry_base_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineRunBase M) (rpc14MachineEntryDefs M C d) :=
  rpc14MachineExtends_trans (rpc14MachineClock_extends _ C d) (rpc14MachineEntry_clock_extends M C d)

theorem rpc14MachineEntry_step_extends (M : Rpc14WordMachine) (C d : Nat) :
    rpc14MachineExtends (rpc14MachineStepDefs M) (rpc14MachineEntryDefs M C d) :=
  rpc14MachineExtends_trans (rpc14MachineLength_extends _) (rpc14MachineEntry_base_extends M C d)

theorem rpc14MachineOutput_run (P : List FO) (env : List Tree) (e : FO)
    (M : Rpc14WordMachine) (c : Rpc14WordMachineCfg)
    (he : Run P env e (rpc14MachineEncode c)) :
    Run P env (rpc14MachineOutputFO M.outputLeft e) (rpcEncode (rpc14MachineOutput M c) leaf) := by
  cases h : M.outputLeft <;> simp [rpc14MachineOutput, h] <;>
    exact .caseFork he (.caseFork (.var rfl) (.var rfl))

theorem rpc14MachineConfig_run (M : Rpc14WordMachine) (C d : Nat) (w : List Bool) (s : Tree) :
    Run (rptProg (rpc14MachineEntryDefs M C d))
      [s, rpcEncode w leaf, fork (rpcEncode w leaf) s]
      (rpc14MachineConfigFO M (rpc14MachineLengthEntry (rpc14MachineStepDefs M))
        (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) (rpc14MachineIterEntry M C d))
      (rpc14MachineEncode (rpc14MachineIter M (rpc14MachineClock C d w) (rpc14MachineInit M w))) := by
  let P := rptProg (rpc14MachineEntryDefs M C d)
  let env := [s, rpcEncode w leaf, fork (rpcEncode w leaf) s]
  let len := rpc14MachineLengthEntry (rpc14MachineStepDefs M)
  let clock := rpc14MachineClockEntry (rpc14MachineRunBase M) C d
  let iter := rpc14MachineIterEntry M C d
  have hl : Run P env (.call len (.fork (.fork (.var 1) .leaf) .leaf)) (num w.length) := by
    have hh := rpc14MachineRun_extends (rpc14MachineEntry_base_extends M C d)
      (rpc14MachineLength_spec (rpc14MachineStepDefs M) w leaf leaf)
    have ha : Run P env (.fork (.fork (.var 1) .leaf) .leaf)
        (fork (fork (rpcEncode w leaf) leaf) leaf) := .fork (.fork (.var rfl) .leaf) .leaf
    simpa only [rptStems_num] using rpc14MachineApply_run hh ha
  have hc : Run P env (.call clock (.fork
      (.call len (.fork (.fork (.var 1) .leaf) .leaf)) .leaf))
      (num (rpc14MachineClock C d w)) := by
    have hh := rpc14MachineRun_extends (rpc14MachineEntry_clock_extends M C d)
      (rpc14MachineClock_spec (rpc14MachineRunBase M) C d w.length leaf)
    simpa only [rptStems_num, rpc14MachineClock] using
      rpc14MachineApply_run hh (.fork hl .leaf)
  have hinit : Run P env (.fork (rpc14MachineNumFO (M.start+1)) (.fork .leaf (.var 1)))
      (rpc14MachineEncode (rpc14MachineInit M w)) :=
    .fork (rpc14MachineNum_run _ _ _) (.fork .leaf (.var rfl))
  have hid : P[(rpc14MachineStepDefs M).length]? =
      some ((RptDef.plain (.var 0)).body (rpc14MachineStepDefs M).length) :=
    rpc14MachineProg_extends (rpc14MachineEntry_base_extends M C d)
      (rpc14MachineLength_lookups (rpc14MachineStepDefs M)).1
  have hit : P[iter]? = some (rptFoldBody iter (rpc14MachineStepDefs M).length
      (rpc14MachineActions M).length (rpc14MachineStepDefs M).length .keep .keep .keep) :=
    rpc14MachineProg_extends (rpc14MachineEntry_extends M C d)
      (rpc14MachineProg_last (rpc14MachineRunClock M C d)
        (.fold (rpc14MachineStepDefs M).length (rpc14MachineActions M).length
          (rpc14MachineStepDefs M).length .keep .keep .keep))
  have hstep : ∀ n c, Run P [fork n (rpc14MachineEncode c)]
      (.call (rpc14MachineActions M).length (.var 0))
      (rpc14MachineEncode (rpc14MachineStep M c)) := by
    intro n c
    exact rpc14MachineRun_extends (rpc14MachineEntry_step_extends M C d) (rpc14MachineStep_call M n c)
  exact .call (.fork (.fork hc .leaf) hinit) hit
    (rpc14MachineIter_run P M iter _ _ hit hid hstep (rpc14MachineClock C d w) leaf (rpc14MachineInit M w))

theorem rpc14MachineEntry_run (M : Rpc14WordMachine) (C d : Nat) (w : List Bool) (s : Tree) :
    Run (rptProg (rpc14MachineEntryDefs M C d)) [fork (rpcEncode w leaf) s]
      ((RptDef.plain (rpc14MachineEntryFO M (rpc14MachineLengthEntry (rpc14MachineStepDefs M))
        (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) (rpc14MachineIterEntry M C d))).body
          (rpc14MachineEntryIndex M C d))
      (rpcEncode (rpc14MachineWordValue M C d w) leaf) := by
  apply Run.caseFork (.var rfl)
  exact rpc14MachineOutput_run _ _ _ M _ (rpc14MachineConfig_run M C d w s)

theorem rpc14MachineEntry_correct (M : Rpc14WordMachine) (C d : Nat) (w : List Bool) (s : Tree) :
    Eval (rpc14MachineTree M C d) (fork (rpcEncode w leaf) s)
      (rpcEncode (rpc14MachineWordValue M C d w) leaf) := by
  have hd : (rpc14MachineEntryDefs M C d)[rpc14MachineEntryIndex M C d]? =
      some (.plain (rpc14MachineEntryFO M (rpc14MachineLengthEntry (rpc14MachineStepDefs M))
        (rpc14MachineClockEntry (rpc14MachineRunBase M) C d) (rpc14MachineIterEntry M C d))) := by
    unfold rpc14MachineEntryDefs rpc14MachineEntryIndex
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  exact (rpt_eval_iff (rpc14MachineEntry_checked M C d) hd _ _).1 (rpc14MachineEntry_run M C d w s)

def rpc14MachineEntrySig (M : Rpc14WordMachine) (C d : Nat) : RptSig :=
  ((rpc14MachineSigs (rpc14MachineEntryDefs M C d))[rpc14MachineEntryIndex M C d]?).getD
    ⟨.c 0, .c 0, 0⟩

theorem rpc14MachineEntry_sig (M : Rpc14WordMachine) (C d : Nat) :
    (rpc14MachineSigs (rpc14MachineEntryDefs M C d))[rpc14MachineEntryIndex M C d]? =
      some (rpc14MachineEntrySig M C d) := by
  have hi : rpc14MachineEntryIndex M C d < (rpc14MachineSigs (rpc14MachineEntryDefs M C d)).length := by
    rw [rpc14MachineSigs_length (rpc14MachineEntry_checked M C d)]
    simp [rpc14MachineEntryDefs, rpc14MachineEntryIndex]
  have hs := List.getElem?_eq_getElem hi
  simp only [rpc14MachineEntrySig, hs, Option.getD_some]

def rpc14MachineCostCoef (M : Rpc14WordMachine) (C d : Nat) : Nat :=
  rptW (rptProg (rpc14MachineEntryDefs M C d)) * (rpc14MachineEntrySig M C d).st.coef

def rpc14MachineCostDegree (M : Rpc14WordMachine) (C d : Nat) : Nat :=
  (rpc14MachineEntrySig M C d).st.deg

theorem rpc14MachineEntry_cost (M : Rpc14WordMachine) (C d : Nat) (w : List Bool) (s : Tree) :
    ∃ m, EvalC (rpc14MachineTree M C d) (fork (rpcEncode w leaf) s)
      (rpcEncode (rpc14MachineWordValue M C d w) leaf) m ∧
      m ≤ rpc14MachineCostCoef M C d * (2*w.length+2) ^ rpc14MachineCostDegree M C d + 18 := by
  obtain ⟨r, m, he, hm⟩ := rpt_poly_deg (rpc14MachineEntry_checked M C d)
    (rpc14MachineEntry_sig M C d) (rpcEncode w leaf) s
  have hr := he.eval.det (rpc14MachineEntry_correct M C d w s)
  subst r
  refine ⟨m, he, Nat.le_trans hm ?_⟩
  have hs := rpc_encode_size w leaf
  have hb : size (rpcEncode w leaf) + 1 ≤ 2*w.length+2 := by simp only [size] at hs; omega
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) 18

theorem rpc14MachineClocked_complete (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w : List Bool) :
    rpc14MachineResult M (rpc14MachineIter M (rpc14MachineClock C d w) (rpc14MachineInit M w)) =
        some (rpc14MachineWordValue M C d w) ∧
      ∃ m, EvalC (rpc14MachineTree M C d) (fork (rpcEncode w leaf) leaf)
        (rpcEncode (rpc14MachineWordValue M C d w) leaf) m ∧
        m ≤ rpc14MachineCostCoef M C d * (2*w.length+2) ^ rpc14MachineCostDegree M C d + 18 := by
  exact ⟨by simp [rpc14MachineResult, rpc14MachineClock_done M C d h w, rpc14MachineWordValue],
    rpc14MachineEntry_cost M C d w leaf⟩

theorem rpc14MachineWordValue_eval (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w : List Bool) :
    rpc14MachineWordEval M w (rpc14MachineWordValue M C d w) :=
  ⟨rpc14MachineClock C d w, rpc14MachineClock_done M C d h w, rfl⟩

/-- The output is the independently defined halting word function, not a
new function defined by the compiler's own clock. -/
theorem rpc14MachineClocked_spec (M : Rpc14WordMachine) (C d : Nat)
    (h : rpc14MachineHalts M C d) (w v : List Bool) (hv : rpc14MachineWordEval M w v) :
    ∃ m, EvalC (rpc14MachineTree M C d) (fork (rpcEncode w leaf) leaf) (rpcEncode v leaf) m ∧
      m ≤ rpc14MachineCostCoef M C d * (2*w.length+2) ^ rpc14MachineCostDegree M C d + 18 := by
  have he := rpc14MachineWordEval_det M w _ _ (rpc14MachineWordValue_eval M C d h w) hv
  rw [← he]
  exact rpc14MachineEntry_cost M C d w leaf

theorem rpc14MachineEntry_eval_iff (M : Rpc14WordMachine) (C d : Nat)
    (w : List Bool) (s r : Tree) :
    Eval (rpc14MachineTree M C d) (fork (rpcEncode w leaf) s) r ↔
      r = rpcEncode (rpc14MachineWordValue M C d w) leaf := by
  constructor
  · intro h
    exact h.det (rpc14MachineEntry_correct M C d w s)
  · rintro rfl
    exact rpc14MachineEntry_correct M C d w s

end Tree
end TreeCalculus
