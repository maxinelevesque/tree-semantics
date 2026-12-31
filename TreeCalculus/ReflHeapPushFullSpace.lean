/-
# Source-derived termination and chronological recursive machine resources

Fuel n+1 comes from the actual EvalMS derivation's dispatch count, using the
accepted source completeness theorem and the independently proved recursive
machine simulation. No desired machine endpoint or cost is a premise.
Every chronological event is derived from the same elementary execution.

Failure evidence covers every finite machine prefix and explicit exhausted/
bad-function requests. It does not yet classify every source Option.none.

Not proved here: a polynomial bound on the full recursive transition total,
external layout/fuel construction, paid graph I/O, physical host runtime,
or the complete operational fixed-program exponential/polynomial separation.
-/
import TreeCalculus.ReflHeapPushFull

namespace TreeCalculus
namespace Tree

def rhpRInitialFootprint (S : r15HeapMachine) (fuel a b : Nat) : Nat :=
  rhpInitialFootprint S fuel a b + 64

/-- The no-reclamation trace is generated from the actual step labels,
including steps on failed paths; it is not a supplied successful-run field. -/
theorem rhpRExec_chronological {c d : rhpRCfg} {steps allocated : Nat}
    (h : rhpRExec c steps allocated d) :
    ∃ es : r15HeapTrace, es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.steps es = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      (∀ e ∈ es, e.released = 0 ∧ e.retained = e.allocated ∧ e.workspace = 0) ∧
      ∀ initial, r15HeapTrace_valid initial es ∧
        r15HeapTrace_final initial es = initial + allocated ∧
        r15HeapTrace_peak initial es = initial + allocated := by
  induction h with
  | refl c =>
    exact ⟨[], rfl, rfl, rfl, by simp, fun _ => ⟨True.intro, rfl, rfl⟩⟩
  | @cons c d e t a b hs ht ih =>
    obtain ⟨es, hn, hsteps, halloc, hfields, hflow⟩ := ih
    refine ⟨rhpBumpEvent a :: es, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hn]
    · simp only [r15HeapTrace_sum, rhpBumpEvent, hsteps]; omega
    · simp only [r15HeapTrace_sum, rhpBumpEvent, halloc]
    · intro event he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨rfl, rfl, rfl⟩
      · exact hfields event he
    · intro initial
      obtain ⟨hv, hf, hp⟩ := hflow (initial + a)
      constructor
      · simpa only [r15HeapTrace_valid, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero] using And.intro (Nat.zero_le (initial + a)) hv
      constructor
      · simpa only [r15HeapTrace_final, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_assoc] using hf
      · simp only [r15HeapTrace_peak, rhpBumpEvent, r15HeapEvent_next,
          Nat.sub_zero, Nat.add_zero, hp]
        have hm : initial + a ≤ initial + a + b := by omega
        simpa only [Nat.add_assoc] using Nat.max_eq_right hm

theorem rhpFull_success_done {fuel : Nat} {p : Pos} {S T : r15HeapMachine}
    {a b r : Nat} (h : r15HeapEval fuel p a b S = some (r, T)) :
    ∃ steps allocated,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) := by
  obtain ⟨t, alloc, ht⟩ := rhpFull_simulates fuel p S T a b r h []
  have hc : rhpRStep ⟨rhpRuntimeOf T, .returning (rhpUnaryOf r), []⟩ 0
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ := .control (by rfl)
  have hp := rhpRExec_trans ht (rhpRExec_one hc)
  have hp' : rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf fuel p a b), []⟩ (t + 1) alloc
      ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ := by simpa only [Nat.add_zero] using hp
  exact ⟨t + 1, alloc, hp', rhpRExec_runFor hp'⟩

/-- Inductive terminating source evaluation on canonical heaps and authentic
ordered memos yields an actual executable recursive machine run. The entire
final heap/memo/counter representation is retained by using the same T.
Allocation and peak are consequences of this path, not adequacy assumptions. -/
theorem rhpFull_realizes {p : Pos} {M N : Memo} {f z v : Tree} {n : Nat}
    (he : EvalMS p M f z v n N) (S : r15HeapMachine) (a b : Nat)
    (hS : r15HeapModel S M) (hf : r15HeapExpand S.store a = some f)
    (hz : r15HeapExpand S.store b = some z) :
    ∃ r T steps allocated es,
      r15HeapRun (n + 1) p S a b r T ∧ r15HeapModel T N ∧
      r15HeapExpand T.store r = some v ∧ r15HeapExtends S.store T.store ∧
      T.dispatches = S.dispatches + n ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (n + 1) p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩ ∧
      rhpRRunFor steps ⟨rhpRuntimeOf S, .start (rhpCallOf (n + 1) p a b), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf r), []⟩) ∧
      allocated ≤ 16 * steps ∧ es.length = steps ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S (n + 1) a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S (n + 1) a b) es =
        rhpRInitialFootprint S (n + 1) a b + allocated ∧
      rhpRInitialFootprint S (n + 1) a b + allocated ≤
        rhpRInitialFootprint S (n + 1) a b + 16 * steps := by
  obtain ⟨r, T, hrun, hmodel, hvalue, hext, hcounter⟩ :=
    r15HeapEvalMS_realize he S a b hS hf hz
  obtain ⟨steps, allocated, hpath, hexecutable⟩ := rhpFull_success_done hrun
  obtain ⟨es, hn, hsteps, halloc, hfields, hflow⟩ := rhpRExec_chronological hpath
  obtain ⟨hvalid, hfinal, hpeak⟩ := hflow (rhpRInitialFootprint S (n + 1) a b)
  have ha := rhpRExec_allocation hpath
  exact ⟨r, T, steps, allocated, es, hrun, hmodel, hvalue, hext, hcounter,
    hpath, hexecutable, ha, hn, halloc, hvalid, hpeak, Nat.add_le_add_left ha _⟩

/-- Exhaustion is executable with three spent control steps and no
allocation, rather than source failure erasing the implementation history. -/
theorem rhpFull_zero (D : rhpRuntime) (p : Pos) (a b : Nat) (k : rhpRStack) :
    rhpRExec ⟨D, .start (rhpCallOf 0 p a b), k⟩ 3 0 ⟨D, .failed, k⟩ := by
  let f := rhpCallOf 0 p a b
  have h0 : rhpRStep ⟨D, .start f, k⟩ 0 ⟨D, .terminal (.call f) f, k⟩ := .control (by rfl)
  have h1 : rhpRStep ⟨D, .terminal (.call f) f, k⟩ 0 ⟨D, .terminal .exhausted f, k⟩ :=
    .terminal (.control (a := 0) (by rfl))
  have h2 : rhpRStep ⟨D, .terminal .exhausted f, k⟩ 0 ⟨D, .failed, k⟩ := .control (by rfl)
  exact rhpRExec.cons h0 (rhpRExec.cons h1 (rhpRExec.cons h2 (rhpRExec.refl _)))

/-- A malformed function root pays the entire failed scan and frame setup.
This does not assert that all raw failures occur at the first read. -/
theorem rhpFull_bad_function (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (hbad : r15HeapLookup S.store a = none) (k : rhpRStack) :
    ∃ steps allocated,
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ steps allocated
        ⟨rhpRuntimeOf S, .failed, k⟩ ∧
      steps ≤ (r15HeapRead S.store a).2 + 4 ∧ 8 ≤ allocated ∧
      allocated ≤ 8 * (r15HeapRead S.store a).2 + 8 := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf (fuel + 1) p a b
  let held := rhpCallOf fuel p a b
  obtain ⟨t, alloc, ht, hb⟩ := rhpRead_runs S.store a []
  have hbad' : (r15HeapRead S.store a).1 = none := hbad
  have ht' : rhpExec (.read D.store D.capacity (rhpUnaryOf a) []) t alloc
      (.ret (.read none) []) := by simpa only [D, rhpRuntimeOf, hbad', Option.map_none] using ht
  have hread := rhpRExec_terminal (rhpEExec_primitive ht' D (.readFunction held)) f k
  have h0 : rhpRStep ⟨D, .start f, k⟩ 0 ⟨D, .terminal (.call f) f, k⟩ := .control (by rfl)
  have h1 : rhpRStep ⟨D, .terminal (.call f) f, k⟩ 8
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.readFunction held)) f, k⟩ := .terminal (.control (a := 8) (by rfl))
  have h2 : rhpRStep
      ⟨D, .terminal (.primitive (.ret (.read none) []) (.readFunction held)) f, k⟩ 0
      ⟨D, .terminal .invalid f, k⟩ := .terminal (.control (a := 0) (by rfl))
  have h3 : rhpRStep ⟨D, .terminal .invalid f, k⟩ 0 ⟨D, .failed, k⟩ := .control (by rfl)
  have hpath := rhpRExec_trans
    (rhpRExec_trans (rhpRExec_one h0) (rhpRExec_one h1))
    (rhpRExec_trans hread (rhpRExec_trans (rhpRExec_one h2) (rhpRExec_one h3)))
  have ha := Nat.le_trans (rhpExec_allocation ht) (Nat.mul_le_mul_left 8 hb)
  refine ⟨t + 4, 8 + alloc, ?_, by omega, by omega, by omega⟩
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add] using hpath

def rhpFullTStemStart : r15HeapMachine :=
  { store := [.stem 0, .fork 1 0, .fork 0 0, .leaf] }

theorem rhpFullTStem_model : r15HeapModel rhpFullTStemStart [] := by
  have h0 : r15HeapOK [] := True.intro
  have c1 := r15HeapCanonical_fresh (c := .leaf) h0 r15Heap_empty_canonical (by rfl)
  have h1 : r15HeapOK [.leaf] := ⟨h0, rfl⟩
  have c2 := r15HeapCanonical_fresh (c := .fork 0 0) h1 c1 (by rfl)
  have h2 : r15HeapOK [.fork 0 0, .leaf] := ⟨h1, rfl⟩
  have c3 := r15HeapCanonical_fresh (c := .fork 1 0) h2 c2 (by rfl)
  have h3 : r15HeapOK [.fork 1 0, .fork 0 0, .leaf] := ⟨h2, rfl⟩
  have c4 := r15HeapCanonical_fresh (c := .stem 0) h3 c3 (by rfl)
  exact ⟨⟨h3, rfl⟩, c4, rfl, MemoOK.nil⟩

/-- A nonvacuous recursive T-stem constructor, whose actual child executes
and records a terminal application before the parent records one dispatch.
The derived path is also an equation for the executable bounded runner. -/
theorem rhpFullTStem_witness :
    ∃ T steps allocated,
      r15HeapEval 2 .app 2 3 rhpFullTStemStart = some (3, T) ∧
      T.store = rhpFullTStemStart.store ∧
      T.memo = [(⟨2, 3⟩, 3), (⟨0, 0⟩, 3)] ∧ T.dispatches = 1 ∧
      rhpRExec ⟨rhpRuntimeOf rhpFullTStemStart, .start (rhpCallOf 2 .app 2 3), []⟩
        steps allocated ⟨rhpRuntimeOf T, .done (rhpUnaryOf 3), []⟩ ∧
      rhpRRunFor steps
        ⟨rhpRuntimeOf rhpFullTStemStart, .start (rhpCallOf 2 .app 2 3), []⟩ =
        (allocated, ⟨rhpRuntimeOf T, .done (rhpUnaryOf 3), []⟩) ∧ allocated ≤ 16 * steps := by
  have hs : ∃ T, r15HeapEval 2 .app 2 3 rhpFullTStemStart = some (3, T) ∧
      T.store = rhpFullTStemStart.store ∧
      T.memo = [(⟨2, 3⟩, 3), (⟨0, 0⟩, 3)] ∧ T.dispatches = 1 :=
    ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨T, hT, hH, hM, hD⟩ := hs
  obtain ⟨steps, allocated, hpath, hrun⟩ := rhpFull_success_done hT
  exact ⟨T, steps, allocated, hT, hH, hM, hD, hpath, hrun, rhpRExec_allocation hpath⟩

end Tree
end TreeCalculus
