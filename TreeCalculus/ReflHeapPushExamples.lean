/-
# Concrete recursive executions with sharing and held results

The S example actually executes its left branch, right branch and final
application. Left and right results alias, yet both pointer occurrences are
retained in the explicit S continuation. Child paths use proved primitive
machine simulations, not an assumed evaluator-cost record. The original
charged evaluator's full final state is independently computed and related
to exactly the same ordered store/memo/counter representation.

Not proved here: generic recursive simulation/resource extraction, the full
fixed-program separating family, source conversion, or paid wire I/O.
All concrete input layouts are supplied, with construction costs still open.
-/
import TreeCalculus.ReflHeapPushRecursive

namespace TreeCalculus
namespace Tree

def rhpSExampleStart : r15HeapMachine :=
  { store := [.fork 1 0, .stem 0, .leaf] }

def rhpSExampleLeft : r15HeapInternResult :=
  ⟨1, rhpSExampleStart.store, 26, 0⟩

def rhpSExampleOne : r15HeapMachine :=
  rhpConstructorPost rhpSExampleStart 0 0 rhpSExampleLeft

def rhpSExampleApply : r15HeapInternResult :=
  ⟨3, [.fork 0 1, .fork 1 0, .stem 0, .leaf], 47, 1⟩

def rhpSExampleTwo : r15HeapMachine :=
  rhpConstructorPost rhpSExampleOne 1 1 rhpSExampleApply

def rhpSExampleFinal : r15HeapMachine := rhpKPost rhpSExampleTwo 2 0 3

theorem rhpSExample_input_model : r15HeapModel rhpSExampleStart [] := by
  have o0 : r15HeapOK [] := True.intro
  have c1 := r15HeapCanonical_fresh (c := .leaf) o0 r15Heap_empty_canonical (by rfl)
  have o1 : r15HeapOK [.leaf] := ⟨o0, rfl⟩
  have c2 := r15HeapCanonical_fresh (c := .stem 0) o1 c1 (by rfl)
  have o2 : r15HeapOK [.stem 0, .leaf] := ⟨o1, rfl⟩
  have c3 := r15HeapCanonical_fresh (c := .fork 1 0) o2 c2 (by rfl)
  exact ⟨⟨o2, rfl⟩, c3, rfl, MemoOK.nil⟩

/-- The full S branch, including both recursive branches, a real repeated
key hit, a final leaf/stem application and parent dispatch recording. -/
theorem rhpSExample_runs :
    rhpRRuns ⟨rhpRuntimeOf rhpSExampleStart, .start (rhpCallOf 2 .app 2 0), []⟩
      ⟨rhpRuntimeOf rhpSExampleFinal, .done (rhpUnaryOf 3), []⟩ 20000 := by
  let S := rhpSExampleStart
  let S1 := rhpSExampleOne
  let S2 := rhpSExampleTwo
  let f := rhpCallOf 2 .app 2 0
  let D := rhpRuntimeOf S
  let D1 := rhpRuntimeOf S1
  let D2 := rhpRuntimeOf S2
  have hp := rhpRFork_prefix_runs S 1 .app 2 0 1 0 (.stem 0) .leaf
    (by rfl) (by rfl) (by rfl) (by rfl) (Or.inl rfl) []
  have h0 : (rhpRControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.stem 0)))) []) (.head f (rhpUnaryOf 0)), []⟩).map
      (fun q => (q.1.val, q.2)) =
      some (16, ⟨D, .start (rhpCallOf 1 .branch 0 0), [.sLeft f (rhpUnaryOf 0)]⟩) := rfl
  have hLeftE := rhpConstructor_miss_runs S 0 .branch 0 0 .leaf .leaf rhpSExampleLeft
    (Or.inl rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have hLeft := rhpRCall_terminal hLeftE [.sLeft f (rhpUnaryOf 0)]
  have h1 : (rhpRControl ⟨D1, .returning (rhpUnaryOf 1), [.sLeft f (rhpUnaryOf 0)]⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D1, .primitive (.read D1.store D1.capacity (rhpUnaryOf 1) [])
          (.sInspect f (rhpUnaryOf 0) (rhpUnaryOf 1)), []⟩) := rfl
  have hRead : (r15HeapRead S1.store 1).1 = some (.stem 0) := rfl
  have hInspect := rhpRRuns_primitive
    (by simpa only [hRead, Option.map_some] using rhpRead_runs S1.store 1 [])
    D1 (.sInspect f (rhpUnaryOf 0) (rhpUnaryOf 1)) []
  have h2 : (rhpRControl
      ⟨D1, .primitive (.ret (.read (some (rhpCellOf (.stem 0)))) [])
        (.sInspect f (rhpUnaryOf 0) (rhpUnaryOf 1)), []⟩).map (fun q => (q.1.val, q.2)) =
      some (16, ⟨D1, .start (rhpCallOf 1 .branch 0 0), [.sRight f (rhpUnaryOf 1)]⟩) := rfl
  have hRightE := rhpConstructor_hit_runs S1 0 .branch 0 0 1 .leaf .leaf
    (Or.inl rfl) (by rfl) (by rfl) (by rfl)
  have hRight := rhpRCall_terminal hRightE [.sRight f (rhpUnaryOf 1)]
  have h3 : (rhpRControl ⟨D1, .returning (rhpUnaryOf 1), [.sRight f (rhpUnaryOf 1)]⟩).map
      (fun q => (q.1.val, q.2)) =
      some (16, ⟨D1, .start (rhpCallOf 1 .app 1 1), [.sApply f (rhpUnaryOf 1) (rhpUnaryOf 1)]⟩) := rfl
  have hApplyE := rhpConstructor_miss_runs S1 0 .app 1 1 (.stem 0) (.stem 0) rhpSExampleApply
    (Or.inr ⟨0, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
  have hApply := rhpRCall_terminal hApplyE [.sApply f (rhpUnaryOf 1) (rhpUnaryOf 1)]
  have h4 : (rhpRControl ⟨D2, .returning (rhpUnaryOf 3), [.sApply f (rhpUnaryOf 1) (rhpUnaryOf 1)]⟩).map
      (fun q => (q.1.val, q.2)) = some (0, ⟨D2, .record f (rhpUnaryOf 3), []⟩) := rfl
  have hRecord := rhpRRecord_runs D2 2 .app 2 0 3 []
  have h5 : (rhpRControl ⟨rhpRuntimeOf rhpSExampleFinal, .returning (rhpUnaryOf 3), []⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨rhpRuntimeOf rhpSExampleFinal, .done (rhpUnaryOf 3), []⟩) := rfl
  have h := rhpRRuns_trans hp (rhpRRuns_control h0)
  have h := rhpRRuns_trans h hLeft
  have h := rhpRRuns_trans h (rhpRRuns_control h1)
  have h := rhpRRuns_trans h hInspect
  have h := rhpRRuns_trans h (rhpRRuns_control h2)
  have h := rhpRRuns_trans h hRight
  have h := rhpRRuns_trans h (rhpRRuns_control h3)
  have h := rhpRRuns_trans h hApply
  have h := rhpRRuns_trans h (rhpRRuns_control h4)
  have h := rhpRRuns_trans h hRecord
  have h := rhpRRuns_trans h (rhpRRuns_control h5)
  exact rhpRRuns_mono h (by decide)

theorem rhpSExample_original :
    ∃ T, r15HeapEval 2 .app 2 0 rhpSExampleStart = some (3, T) ∧
      rhpRuntimeOf T = rhpRuntimeOf rhpSExampleFinal ∧
      r15HeapExpand T.store 3 = some (.fork .leaf (.stem .leaf)) ∧
      T.dispatches = 1 ∧ T.store = [.fork 0 1, .fork 1 0, .stem 0, .leaf] ∧
      T.memo = [(⟨2, 0⟩, 3), (⟨1, 1⟩, 3), (⟨0, 0⟩, 1)] := by
  -- Compute only the observable fields. Recover the actual state, including
  -- its ghost trace, by splitting the same evaluator call.
  have check : (r15HeapEval 2 .app 2 0 rhpSExampleStart).map
      (fun p => (p.1, p.2.store, p.2.memo, p.2.dispatches)) =
      some (3, rhpSExampleFinal.store, rhpSExampleFinal.memo, 1) := by decide +kernel
  cases h : r15HeapEval 2 .app 2 0 rhpSExampleStart with
  | none => rw [h] at check; cases check
  | some p =>
    obtain ⟨r, T⟩ := p
    rw [h, Option.map_some] at check
    obtain ⟨hr, hrest⟩ := Prod.mk.inj (Option.some.inj check)
    obtain ⟨hs, hm, hd⟩ := (show T.store = rhpSExampleFinal.store ∧
        T.memo = rhpSExampleFinal.memo ∧ T.dispatches = 1 from by
      simpa only [Prod.mk.injEq] using hrest)
    change r = 3 at hr
    subst r
    refine ⟨T, rfl, ?_, ?_, hd, hs, hm⟩
    · unfold rhpRuntimeOf
      rw [hs, hm, hd]
      rfl
    · rw [hs]
      rfl

/-- Same actual final state, explicit recursive execution, output value and
paid transition/allocation bound. 20000 is a loose finite bound obtained by
composing the microstep lemmas, not a global extracted polynomial claim. -/
theorem rhpSExample_adequate :
    ∃ T steps allocated,
      r15HeapEval 2 .app 2 0 rhpSExampleStart = some (3, T) ∧
      rhpRExec ⟨rhpRuntimeOf rhpSExampleStart, .start (rhpCallOf 2 .app 2 0), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf 3), []⟩ ∧
      r15HeapExpand T.store 3 = some (.fork .leaf (.stem .leaf)) ∧
      T.store = [.fork 0 1, .fork 1 0, .stem 0, .leaf] ∧
      T.memo = [(⟨2, 0⟩, 3), (⟨1, 1⟩, 3), (⟨0, 0⟩, 1)] ∧
      T.dispatches = 1 ∧ steps ≤ 20000 ∧ allocated ≤ 320000 := by
  obtain ⟨T, hT, hrep, hv, hD, hH, hM⟩ := rhpSExample_original
  have hr := rhpSExample_runs
  rw [← hrep] at hr
  obtain ⟨steps, allocated, hpath, hsteps⟩ := hr
  have halloc := rhpRExec_allocation hpath
  exact ⟨T, steps, allocated, hT, hpath, hv, hH, hM, hD, hsteps, by omega⟩

theorem rhpSExample_semantics :
    ∃ M, EvalMS .app [] (.fork (.stem .leaf) .leaf) .leaf
      (.fork .leaf (.stem .leaf)) 1 M := by
  obtain ⟨T, hT, hrep, hv, hD, hH, hM⟩ := rhpSExample_original
  have hf : r15HeapExpand rhpSExampleStart.store 2 = some (.fork (.stem .leaf) .leaf) := rfl
  have hx : r15HeapExpand rhpSExampleStart.store 0 = some .leaf := rfl
  obtain ⟨v, n, M, he, hvalue, hm, hc, ho, hcan, hext⟩ :=
    r15HeapRun_refines rhpSExample_input_model hf hx hT
  have ev : v = .fork .leaf (.stem .leaf) := Option.some.inj (hvalue.symm.trans hv)
  have hn : n = 1 := by
    change T.dispatches = 0 + n at hc
    rw [hD] at hc
    omega
  subst v
  subst n
  exact ⟨M, he⟩

def rhpTExampleStart : r15HeapMachine :=
  { store := [.fork 1 0, .fork 0 0, .leaf] }

def rhpTExampleLeft : r15HeapInternResult :=
  ⟨3, [.stem 0, .fork 1 0, .fork 0 0, .leaf], 38, 1⟩

def rhpTExampleOne : r15HeapMachine :=
  rhpConstructorPost rhpTExampleStart 0 0 rhpTExampleLeft

def rhpTExampleRight : r15HeapInternResult :=
  ⟨1, rhpTExampleOne.store, 42, 0⟩

def rhpTExampleTwo : r15HeapMachine :=
  rhpConstructorPost rhpTExampleOne 3 0 rhpTExampleRight

def rhpTExampleFinal : r15HeapMachine := rhpKPost rhpTExampleTwo 2 1 1

theorem rhpTExample_input_model : r15HeapModel rhpTExampleStart [] := by
  have o0 : r15HeapOK [] := True.intro
  have c1 := r15HeapCanonical_fresh (c := .leaf) o0 r15Heap_empty_canonical (by rfl)
  have o1 : r15HeapOK [.leaf] := ⟨o0, rfl⟩
  have c2 := r15HeapCanonical_fresh (c := .fork 0 0) o1 c1 (by rfl)
  have o2 : r15HeapOK [.fork 0 0, .leaf] := ⟨o1, rfl⟩
  have c3 := r15HeapCanonical_fresh (c := .fork 1 0) o2 c2 (by rfl)
  exact ⟨⟨o2, rfl⟩, c3, rfl, MemoOK.nil⟩

/-- Fork-argument T triage performs two genuine recursive calls. Its first
result remains in the `tRight` continuation during the second call. -/
theorem rhpTExample_runs :
    rhpRRuns ⟨rhpRuntimeOf rhpTExampleStart, .start (rhpCallOf 2 .app 2 1), []⟩
      ⟨rhpRuntimeOf rhpTExampleFinal, .done (rhpUnaryOf 1), []⟩ 20000 := by
  let S := rhpTExampleStart
  let S1 := rhpTExampleOne
  let S2 := rhpTExampleTwo
  let f := rhpCallOf 2 .app 2 1
  let D := rhpRuntimeOf S
  let D1 := rhpRuntimeOf S1
  let D2 := rhpRuntimeOf S2
  have hp := rhpRFork_prefix_runs S 1 .app 2 1 1 0 (.fork 0 0) (.fork 0 0)
    (by rfl) (by rfl) (by rfl) (by rfl) (Or.inl rfl) []
  have h0 : (rhpRControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork 0 0)))) []) (.head f (rhpUnaryOf 0)), []⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf 1) [])
          (.triage f (rhpUnaryOf 0) (rhpUnaryOf 0) (rhpUnaryOf 0)), []⟩) := rfl
  have hRead : (r15HeapRead S.store 1).1 = some (.fork 0 0) := rfl
  have hArg := rhpRRuns_primitive
    (by simpa only [hRead, Option.map_some] using rhpRead_runs S.store 1 [])
    D (.triage f (rhpUnaryOf 0) (rhpUnaryOf 0) (rhpUnaryOf 0)) []
  have h1 : (rhpRControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork 0 0)))) [])
        (.triage f (rhpUnaryOf 0) (rhpUnaryOf 0) (rhpUnaryOf 0)), []⟩).map
      (fun q => (q.1.val, q.2)) =
      some (16, ⟨D, .start (rhpCallOf 1 .app 0 0), [.tLeft f (rhpUnaryOf 0)]⟩) := rfl
  have hLeftE := rhpConstructor_miss_runs S 0 .app 0 0 .leaf .leaf rhpTExampleLeft
    (Or.inl rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have hLeft := rhpRCall_terminal hLeftE [.tLeft f (rhpUnaryOf 0)]
  have h2 : (rhpRControl ⟨D1, .returning (rhpUnaryOf 3), [.tLeft f (rhpUnaryOf 0)]⟩).map
      (fun q => (q.1.val, q.2)) =
      some (16, ⟨D1, .start (rhpCallOf 1 .app 3 0), [.tRight f (rhpUnaryOf 3)]⟩) := rfl
  have hRightE := rhpConstructor_miss_runs S1 0 .app 3 0 (.stem 0) .leaf rhpTExampleRight
    (Or.inr ⟨0, rfl⟩) (by rfl) (by rfl) (by rfl) (by rfl)
  have hRight := rhpRCall_terminal hRightE [.tRight f (rhpUnaryOf 3)]
  have h3 : (rhpRControl ⟨D2, .returning (rhpUnaryOf 1), [.tRight f (rhpUnaryOf 3)]⟩).map
      (fun q => (q.1.val, q.2)) = some (0, ⟨D2, .record f (rhpUnaryOf 1), []⟩) := rfl
  have hRecord := rhpRRecord_runs D2 2 .app 2 1 1 []
  have h4 : (rhpRControl ⟨rhpRuntimeOf rhpTExampleFinal, .returning (rhpUnaryOf 1), []⟩).map
      (fun q => (q.1.val, q.2)) = some (0,
        ⟨rhpRuntimeOf rhpTExampleFinal, .done (rhpUnaryOf 1), []⟩) := rfl
  have h := rhpRRuns_trans hp (rhpRRuns_control h0)
  have h := rhpRRuns_trans h hArg
  have h := rhpRRuns_trans h (rhpRRuns_control h1)
  have h := rhpRRuns_trans h hLeft
  have h := rhpRRuns_trans h (rhpRRuns_control h2)
  have h := rhpRRuns_trans h hRight
  have h := rhpRRuns_trans h (rhpRRuns_control h3)
  have h := rhpRRuns_trans h hRecord
  have h := rhpRRuns_trans h (rhpRRuns_control h4)
  exact rhpRRuns_mono h (by decide)

theorem rhpTExample_original :
    ∃ T, r15HeapEval 2 .app 2 1 rhpTExampleStart = some (1, T) ∧
      rhpRuntimeOf T = rhpRuntimeOf rhpTExampleFinal ∧
      r15HeapExpand T.store 1 = some (.fork .leaf .leaf) ∧
      T.dispatches = 1 ∧ T.store = [.stem 0, .fork 1 0, .fork 0 0, .leaf] ∧
      T.memo = [(⟨2, 1⟩, 1), (⟨3, 0⟩, 1), (⟨0, 0⟩, 3)] := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rhpTExample_adequate :
    ∃ T steps allocated,
      r15HeapEval 2 .app 2 1 rhpTExampleStart = some (1, T) ∧
      rhpRExec ⟨rhpRuntimeOf rhpTExampleStart, .start (rhpCallOf 2 .app 2 1), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf 1), []⟩ ∧
      r15HeapExpand T.store 1 = some (.fork .leaf .leaf) ∧
      T.store = [.stem 0, .fork 1 0, .fork 0 0, .leaf] ∧
      T.memo = [(⟨2, 1⟩, 1), (⟨3, 0⟩, 1), (⟨0, 0⟩, 3)] ∧
      T.dispatches = 1 ∧ steps ≤ 20000 ∧ allocated ≤ 320000 := by
  obtain ⟨T, hT, hrep, hv, hD, hH, hM⟩ := rhpTExample_original
  have hr := rhpTExample_runs
  rw [← hrep] at hr
  obtain ⟨steps, allocated, hpath, hsteps⟩ := hr
  have halloc := rhpRExec_allocation hpath
  exact ⟨T, steps, allocated, hT, hpath, hv, hH, hM, hD, hsteps, by omega⟩

theorem rhpTExample_semantics :
    ∃ M, EvalMS .app [] (.fork (.fork .leaf .leaf) .leaf) (.fork .leaf .leaf)
      (.fork .leaf .leaf) 1 M := by
  obtain ⟨T, hT, hrep, hv, hD, hH, hM⟩ := rhpTExample_original
  have hf : r15HeapExpand rhpTExampleStart.store 2 = some (.fork (.fork .leaf .leaf) .leaf) := rfl
  have hx : r15HeapExpand rhpTExampleStart.store 1 = some (.fork .leaf .leaf) := rfl
  obtain ⟨v, n, M, he, hvalue, hm, hc, ho, hcan, hext⟩ :=
    r15HeapRun_refines rhpTExample_input_model hf hx hT
  have ev : v = .fork .leaf .leaf := Option.some.inj (hvalue.symm.trans hv)
  have hn : n = 1 := by
    change T.dispatches = 0 + n at hc
    rw [hD] at hc
    omega
  subst v
  subst n
  exact ⟨M, he⟩

end Tree
end TreeCalculus
