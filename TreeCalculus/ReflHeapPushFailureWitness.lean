/-
# A recursive failure after real heap and memo growth

This T-fork request first evaluates a terminal child, allocates a fresh fork
and records its memo row. The second child enters S, whose smaller-fuel child
exhausts. The explicit failed endpoint retains the grown heap, the first row,
and BOTH pending S/T continuation records. Three recursive frame allocations
give a positive lower bound on spent allocation, alongside the upper bound
and chronological peak obtained from this same path.

Not proved here: polynomial arbitrary-program failure time or physical host
runtime.
-/
import TreeCalculus.ReflHeapPushFailureExact

namespace TreeCalculus
namespace Tree

def rhpFailureGrowsStart : r15HeapMachine :=
  { store := [.fork 2 3, .stem 1, .fork 1 0, .stem 0, .leaf] }

theorem rhpFailureGrowsStart_model : r15HeapModel rhpFailureGrowsStart [] := by
  have h0 : r15HeapOK [] := True.intro
  have c1 := r15HeapCanonical_fresh (c := .leaf) h0 r15Heap_empty_canonical (by rfl)
  have h1 : r15HeapOK [.leaf] := ⟨h0, rfl⟩
  have c2 := r15HeapCanonical_fresh (c := .stem 0) h1 c1 (by rfl)
  have h2 : r15HeapOK [.stem 0, .leaf] := ⟨h1, rfl⟩
  have c3 := r15HeapCanonical_fresh (c := .fork 1 0) h2 c2 (by rfl)
  have h3 : r15HeapOK [.fork 1 0, .stem 0, .leaf] := ⟨h2, rfl⟩
  have c4 := r15HeapCanonical_fresh (c := .stem 1) h3 c3 (by rfl)
  have h4 : r15HeapOK [.stem 1, .fork 1 0, .stem 0, .leaf] := ⟨h3, rfl⟩
  have c5 := r15HeapCanonical_fresh (c := .fork 2 3) h4 c4 (by rfl)
  exact ⟨⟨h4, rfl⟩, c5, rfl, MemoOK.nil⟩

def rhpFailureGrowsParent : rhpCall := rhpCallOf 2 .app 4 2

def rhpFailureGrowsSecond : rhpCall := rhpCallOf 1 .app 5 0

def rhpFailureGrowsStack : rhpRStack :=
  [.sLeft rhpFailureGrowsSecond (rhpUnaryOf 1),
    .tRight rhpFailureGrowsParent (rhpUnaryOf 5)]

/-- Seal the concrete child evaluation before composing the machine paths. -/
theorem rhpFailure_first_child :
    let S := rhpFailureGrowsStart
    ∃ B, r15HeapEval 1 .app 3 1 S = some (5, B) ∧
      B.store = .fork 1 1 :: S.store ∧ B.memo = [(⟨3, 1⟩, 5)] ∧ B.dispatches = 0 := by
  intro S
  let B := ((r15HeapEval 1 .app 3 1 S).getD (0, S)).2
  exact ⟨B, rfl, rfl, rfl, rfl⟩

/-- This is not a zero-fuel-at-entry or malformed-root witness. The original
request fails only AFTER a completed child has grown heap and ordered memo.
Every prefix scan, allocation, recursive enter and failed control is real. -/
theorem rhpFailure_after_growth :
    ∃ B steps allocated, ∃ es : r15HeapTrace,
      r15HeapEval 2 .app 4 2 rhpFailureGrowsStart = none ∧
      r15HeapEval 1 .app 3 1 rhpFailureGrowsStart = some (5, B) ∧
      B.store = .fork 1 1 :: rhpFailureGrowsStart.store ∧
      B.memo = [(⟨3, 1⟩, 5)] ∧ B.dispatches = 0 ∧
      rhpRExec
        ⟨rhpRuntimeOf rhpFailureGrowsStart, .start rhpFailureGrowsParent, []⟩ steps allocated
        ⟨rhpRuntimeOf B, .failed, rhpFailureGrowsStack⟩ ∧
      rhpRRunFor steps
        ⟨rhpRuntimeOf rhpFailureGrowsStart, .start rhpFailureGrowsParent, []⟩ =
        (allocated, ⟨rhpRuntimeOf B, .failed, rhpFailureGrowsStack⟩) ∧
      48 ≤ allocated ∧ allocated ≤ 16 * steps ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint rhpFailureGrowsStart 2 4 2) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint rhpFailureGrowsStart 2 4 2) es =
        rhpRInitialFootprint rhpFailureGrowsStart 2 4 2 + allocated := by
  let S := rhpFailureGrowsStart
  let f := rhpFailureGrowsParent
  let g := rhpFailureGrowsSecond
  let D := rhpRuntimeOf S
  obtain ⟨B, hfirst, hH, hM, hD⟩ := rhpFailure_first_child
  have hprefix := rhpRPath_ofRuns
    (rhpRFork_prefix_runs S 1 .app 4 2 2 3 (.fork 1 0) (.fork 1 0)
      rfl rfl rfl rfl (Or.inl rfl) [])
  let resume := rhpRResume.triage f (rhpUnaryOf 3) (rhpUnaryOf 1) (rhpUnaryOf 0)
  have h0 : (rhpRControl
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork 1 0)))) [])
        (.head f (rhpUnaryOf 3)), []⟩).map (fun q => (q.1.val, q.2)) =
      some (0, ⟨D, .primitive (.read D.store D.capacity (rhpUnaryOf 2) []) resume, []⟩) := rfl
  have read := rhpRead_runs S.store 2 []
  rw [show (r15HeapRead S.store 2).1 = some (.fork 1 0) from rfl, Option.map_some] at read
  have harg := rhpRPath_ofRuns (rhpRRuns_primitive read D resume [])
  obtain ⟨tp, ap, hp⟩ := rhpRPath_trans (rhpRPath_trans hprefix (rhpRPath_control h0)) harg
  have henterFirst : rhpRStep
      ⟨D, .primitive (.ret (.read (some (rhpCellOf (.fork 1 0)))) []) resume, []⟩ 16
      ⟨D, .start (rhpCallOf 1 .app 3 1), [.tLeft f (rhpUnaryOf 0)]⟩ := .control (by rfl)
  obtain ⟨tf, af, hf⟩ := rhpFull_simulates 1 .app S B 3 1 5 hfirst [.tLeft f (rhpUnaryOf 0)]
  have henterSecond : rhpRStep
      ⟨rhpRuntimeOf B, .returning (rhpUnaryOf 5), [.tLeft f (rhpUnaryOf 0)]⟩ 16
      ⟨rhpRuntimeOf B, .start g, [.tRight f (rhpUnaryOf 5)]⟩ := .control (by rfl)
  have ha : r15HeapLookup B.store 5 = some (.fork 1 1) := by rw [hH]; rfl
  have hb : r15HeapLookup B.store 0 = some .leaf := by rw [hH]; rfl
  have hu : r15HeapLookup B.store 1 = some (.stem 0) := by rw [hH]; rfl
  have hm : (r15HeapMemoRead B.memo ⟨5, 0⟩).1 = none := by rw [hM]; rfl
  obtain ⟨tg, ag, hg, _⟩ := rhpRFork_prefix_runs B 0 .app 5 0 1 1 (.stem 0) .leaf
    ha hb hu hm (Or.inl rfl) [.tRight f (rhpUnaryOf 5)]
  have henterFail : rhpRStep
      ⟨rhpRuntimeOf B, .primitive (.ret (.read (some (rhpCellOf (.stem 0)))) [])
        (.head g (rhpUnaryOf 1)), [.tRight f (rhpUnaryOf 5)]⟩ 16
      ⟨rhpRuntimeOf B, .start (rhpCallOf 0 .branch 0 0), rhpFailureGrowsStack⟩ :=
    .control (by rfl)
  have hz := rhpFull_zero (rhpRuntimeOf B) .branch 0 0 rhpFailureGrowsStack
  have hwhole := rhpRExec_trans hp (rhpRExec_trans (rhpRExec_one henterFirst)
    (rhpRExec_trans hf (rhpRExec_trans (rhpRExec_one henterSecond)
      (rhpRExec_trans hg (rhpRExec_trans (rhpRExec_one henterFail) hz)))))
  let steps := tp + 1 + tf + 1 + tg + 1 + 3
  let allocated := ap + 16 + af + 16 + ag + 16
  have hpath : rhpRExec ⟨D, .start f, []⟩ steps allocated
      ⟨rhpRuntimeOf B, .failed, rhpFailureGrowsStack⟩ := by
    simpa only [D, f, rhpFailureGrowsParent, S, steps, allocated, Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hwhole
  have hNone := (rhpFull_none_iff S 2 .app 4 2).2
    ⟨rhpRuntimeOf B, rhpFailureGrowsStack, steps, allocated, hpath⟩
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpRExec_chronological hpath
  obtain ⟨hv, hfinal, hpeak⟩ := hflow (rhpRInitialFootprint S 2 4 2)
  exact ⟨B, steps, allocated, es, hNone, hfirst, hH, hM, hD, hpath,
    rhpRExec_runFor hpath, by dsimp only [allocated]; omega,
    rhpRExec_allocation hpath, hn, hsum, hv, hpeak⟩

end Tree
end TreeCalculus
