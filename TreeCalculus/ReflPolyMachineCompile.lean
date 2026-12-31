/-
# Generated finite machine steps

**`rpc14MachineStep_correct`** states that the generated, unconditionally
checked finite table program computes exactly one independent machine step on
every configuration. **`rpc14MachineStep_cost`** bounds its actual tree-rule
cost by a constant depending only on the finite table. The generated evaluator
contains ordinary FO shape tests and calls to its generated cell transfers.

Not proved here. The one-step compiler still needs a generated polynomial
clock, checked iteration and final word-output extraction for completeness.
-/
import TreeCalculus.ReflPolyMachineTable
import TreeCalculus.ReflPolyMachineDispatchRun

namespace TreeCalculus
namespace Tree

theorem rpc14MachineTag_lt (o : Option Bool) : rpc14MachineTag o < 3 := by
  cases o with
  | none => decide
  | some b => cases b <;> decide

theorem rpc14MachineIndex_lt (l r : Option Bool) :
    3 * rpc14MachineTag l + rpc14MachineTag r < 9 := by
  have := rpc14MachineTag_lt l
  have := rpc14MachineTag_lt r
  omega

theorem rpc14MachineRefs_pick (M : Rpc14WordMachine) (q : Nat) (c : Rpc14WordMachineCfg) :
    rpc14MachineRefPick (rpc14MachineRefs M) q c =
      if q < M.table.length then
        1 + q * 9 + (3 * rpc14MachineTag c.left.head? + rpc14MachineTag c.right.head?) else 0 := by
  have hk := rpc14MachineIndex_lt c.left.head? c.right.head?
  by_cases hq : q < M.table.length <;>
    simp [rpc14MachineRefPick, rpc14MachineRefs, hq, hk]

theorem rpc14MachineActions_pick (M : Rpc14WordMachine) (q : Nat) (c : Rpc14WordMachineCfg) :
    (rpc14MachineActions M)[rpc14MachineRefPick (rpc14MachineRefs M) q c]? =
      some (rpc14MachineLookup M q c.left.head? c.right.head?) := by
  rw [rpc14MachineRefs_pick]
  by_cases hq : q < M.table.length
  · simp only [hq, ite_true]
    have he : 1 + q * 9 + (3 * rpc14MachineTag c.left.head? + rpc14MachineTag c.right.head?) =
        (q * 9 + (3 * rpc14MachineTag c.left.head? + rpc14MachineTag c.right.head?)) + 1 := by omega
    rw [he]
    simpa [rpc14MachineActions, rpc14MachineLookup] using
      rpc14MachineCells_get M.table q _ hq (rpc14MachineIndex_lt _ _)
  · simp [hq, rpc14MachineActions, rpc14MachineLookup]

theorem rpc14MachineKnown_lt (sigs : List RptSig) (i : Nat)
    (h : rpc14MachineKnown sigs i) : i < sigs.length := by
  obtain ⟨σ, hσ, _⟩ := h
  apply Nat.lt_of_not_le
  intro hi
  rw [List.getElem?_eq_none hi] at hσ
  cases hσ

def rpc14MachineStepProg (M : Rpc14WordMachine) : List FO := rptProg (rpc14MachineStepDefs M)

theorem rpc14MachineTransfer_spec (M : Rpc14WordMachine) (i : Nat)
    (a : Option Rpc14WordMachineInstr) (hi : (rpc14MachineActions M)[i]? = some a)
    (c : Rpc14WordMachineCfg) :
    rpc14MachineCallSpec (rpc14MachineStepProg M) i c (rpc14MachineTransferValue a c) := by
  have hb : i < (rpc14MachineActions M).length := by
    apply Nat.lt_of_not_le
    intro hn
    rw [List.getElem?_eq_none hn] at hi
    cases hi
  have hd : (rpc14MachineStepDefs M)[i]? = some (.plain (rpc14MachineTransferFO a)) := by
    unfold rpc14MachineStepDefs
    rw [List.getElem?_append_left (by simpa [rpc14MachineTransfersDefs] using hb)]
    simp [rpc14MachineTransfersDefs, hi]
  exact ⟨_, rptProg_get hd, rpc14MachineTransfer_run _ a i leaf c⟩

theorem rpc14MachineTransfer_spec_get (M : Rpc14WordMachine) (i : Nat)
    (hi : i < (rpc14MachineActions M).length) (c : Rpc14WordMachineCfg) :
    rpc14MachineCallSpec (rpc14MachineStepProg M) i c
      (rpc14MachineTransferValue (((rpc14MachineActions M)[i]?).getD none) c) := by
  have ha : (rpc14MachineActions M)[i]? = some ((rpc14MachineActions M)[i]) := by simp [hi]
  simpa [ha] using rpc14MachineTransfer_spec M i _ ha c

theorem rpc14MachineStep_run (M : Rpc14WordMachine) (n : Tree)
    (c : Rpc14WordMachineCfg) (f : Nat) :
    Run (rpc14MachineStepProg M) [fork n (rpc14MachineEncode c)]
      ((RptDef.plain (rpc14MachineStepFO (rpc14MachineRefs M))).body f)
      (rpc14MachineEncode (rpc14MachineStep M c)) := by
  let S : Nat → Rpc14WordMachineCfg := fun i =>
    rpc14MachineTransferValue (((rpc14MachineActions M)[i]?).getD none) c
  have h0 : rpc14MachineCallSpec (rpc14MachineStepProg M) 0 c (S 0) :=
    rpc14MachineTransfer_spec_get M 0 (by simp [rpc14MachineActions]) c
  have hr : ∀ row ∈ rpc14MachineRefs M, ∀ k : Nat,
      rpc14MachineCallSpec (rpc14MachineStepProg M) (row[k]?.getD 0) c (S (row[k]?.getD 0)) := by
    intro row hrow k
    apply rpc14MachineTransfer_spec_get
    have hb := rpc14MachineKnown_lt _ _ (rpc14MachineRefs_known M row hrow k)
    have hl := (rpc14MachineTransfers_check (rpc14MachineActions M)).2.1
    omega
  apply Run.caseFork (.var rfl)
  apply Run.caseFork (.var rfl)
  cases hp : c.pc with
  | zero =>
    rw [rpc14MachineStep_done M c hp]
    apply Run.caseLeaf (.var (by simp [rpc14MachineEncode, hp, num]))
    exact .var rfl
  | succ q =>
    have hs := rpc14MachineSelect_run (rpc14MachineStepProg M) (rpc14MachineRefs M) c S h0 hr
      [num q, fork (rpcEncode c.left leaf) (rpcEncode c.right leaf), num c.pc,
        rpc14MachineEncode c, n, fork n (rpc14MachineEncode c)] 3 q rfl rfl
    have hc := rpc14MachineActions_pick M q c
    simp only [S, hc, Option.getD_some] at hs
    have he : rpc14MachineStep M c =
        rpc14MachineTransferValue (rpc14MachineLookup M q c.left.head? c.right.head?) c := by
      cases ha : rpc14MachineLookup M q c.left.head? c.right.head? <;>
        simp [rpc14MachineStep, hp, rpc14MachineTransferValue, ha]
    rw [he]
    apply Run.caseStem (u := num q) (.var (by simp [rpc14MachineEncode, hp, num]))
    simpa only [hp] using hs

def rpc14MachineStepTree (M : Rpc14WordMachine) : Tree :=
  fxEntry (rpc14MachineStepProg M) (rpc14MachineActions M).length

theorem rpc14MachineStep_correct (M : Rpc14WordMachine) (n : Tree) (c : Rpc14WordMachineCfg) :
    Eval (rpc14MachineStepTree M) (fork n (rpc14MachineEncode c))
      (rpc14MachineEncode (rpc14MachineStep M c)) := by
  have hd : (rpc14MachineStepDefs M)[(rpc14MachineActions M).length]? =
      some (.plain (rpc14MachineStepFO (rpc14MachineRefs M))) := by
    unfold rpc14MachineStepDefs
    rw [List.getElem?_append_right (by simp [rpc14MachineTransfersDefs])]
    simp [rpc14MachineTransfersDefs]
  exact (rpt_eval_iff (rpc14MachineStep_checked M).1 hd _ _).1
    (rpc14MachineStep_run M n c _)

theorem rpc14MachineStep_call (M : Rpc14WordMachine) (n : Tree) (c : Rpc14WordMachineCfg) :
    Run (rpc14MachineStepProg M) [fork n (rpc14MachineEncode c)]
      (.call (rpc14MachineActions M).length (.var 0))
      (rpc14MachineEncode (rpc14MachineStep M c)) := by
  have hd : (rpc14MachineStepDefs M)[(rpc14MachineActions M).length]? =
      some (.plain (rpc14MachineStepFO (rpc14MachineRefs M))) := by
    unfold rpc14MachineStepDefs
    rw [List.getElem?_append_right (by simp [rpc14MachineTransfersDefs])]
    simp [rpc14MachineTransfersDefs]
  exact .call (.var rfl) (rptProg_get hd) (rpc14MachineStep_run M n c _)

theorem rpc14MachineStep_cost (M : Rpc14WordMachine) : ∃ K : Nat, ∀ c,
    ∃ m, EvalC (rpc14MachineStepTree M) (fork leaf (rpc14MachineEncode c))
      (rpc14MachineEncode (rpc14MachineStep M c)) m ∧ m ≤ K := by
  obtain ⟨σ, hσ, _⟩ := (rpc14MachineStep_checked M).2
  refine ⟨rptW (rpc14MachineStepProg M) * σ.st.ev 1 + 18, fun c => ?_⟩
  obtain ⟨r, m, he, hm, _⟩ := rpt_poly_time (rpc14MachineStep_checked M).1 hσ leaf (rpc14MachineEncode c)
  have hr := he.eval.det (rpc14MachineStep_correct M leaf c)
  subst r
  exact ⟨m, he, hm⟩

theorem rpc14MachineStep_growth (M : Rpc14WordMachine) : ∃ K : Nat, ∀ c,
    size (rpc14MachineEncode (rpc14MachineStep M c)) ≤ size (rpc14MachineEncode c) + K := by
  obtain ⟨σ, hσ, hc⟩ := (rpc14MachineStep_checked M).2
  refine ⟨σ.sz.ev 1, fun c => ?_⟩
  obtain ⟨r, m, he, _, hs⟩ := rpt_poly_time (rpc14MachineStep_checked M).1 hσ leaf (rpc14MachineEncode c)
  have hr := he.eval.det (rpc14MachineStep_correct M leaf c)
  subst r
  simp only [hc, Nat.one_mul, size] at hs
  omega

end Tree
end TreeCalculus
