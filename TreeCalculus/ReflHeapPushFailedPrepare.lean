/-
# Actual failed preparation paths beyond zero fuel/bad function

Invalid argument and invalid K-head reads are linked to the ORIGINAL source
None result and to complete elementary failed paths. All successful prefix
reads, scans, frame allocation and controls are retained. Heap/memo/counter
stay represented exactly; no source Option failure discards machine work.

Not proved here: classification/bounds for every arbitrary-program recursive
failure or host runtime.
-/
import TreeCalculus.ReflHeapPushFullSpace

namespace TreeCalculus
namespace Tree

theorem rhpOld_bad_argument (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (c : r15HeapCell) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = none) : r15HeapEval (fuel + 1) p a b S = none := by
  unfold r15HeapLookup at ha hb
  simp only [r15HeapEval, r15HeapPrepareM, r15HeapPushM, r15HeapReadM,
    r15HeapPay, r15HeapCharge, r15HeapFixture_bind_result, ha, hb,
    Option.bind_some, Option.bind_none]

theorem rhpOld_bad_K_head (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b u v : Nat)
    (arg : r15HeapCell) (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg) (hu : r15HeapLookup S.store u = none) :
    r15HeapEval (fuel + 1) p a b S = none := by
  unfold r15HeapLookup at ha hb hu
  simp only [r15HeapEval, r15HeapPrepareM, r15HeapKRootM, r15HeapPushM, r15HeapReadM,
    r15HeapPay, r15HeapCharge, r15HeapFixture_bind_result, ha, hb, hu,
    Option.bind_some, Option.bind_none]

/-- The bad second root is discovered only AFTER the first real scan and
allocated call frame. The same source None and actual failed path are joined. -/
theorem rhpFull_bad_argument (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (c : r15HeapCell) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = none) (k : rhpRStack) :
    ∃ steps allocated,
      r15HeapEval (fuel + 1) p a b S = none ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ steps allocated
        ⟨rhpRuntimeOf S, .failed, k⟩ ∧
      steps ≤ (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + 5 ∧
      8 ≤ allocated ∧
      allocated ≤ 8 * ((r15HeapRead S.store a).2 + (r15HeapRead S.store b).2) + 8 := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf (fuel + 1) p a b
  let held := rhpCallOf fuel p a b
  obtain ⟨ta, aa, hA, hAB⟩ := rhpRead_runs S.store a []
  obtain ⟨tb, ab, hB, hBB⟩ := rhpRead_runs S.store b []
  have ha' : (r15HeapRead S.store a).1 = some c := ha
  have hb' : (r15HeapRead S.store b).1 = none := hb
  have hA' : rhpExec (.read D.store D.capacity (rhpUnaryOf a) []) ta aa
      (.ret (.read (some (rhpCellOf c))) []) := by
    simpa only [D, rhpRuntimeOf, ha', Option.map_some] using hA
  have hB' : rhpExec (.read D.store D.capacity (rhpUnaryOf b) []) tb ab
      (.ret (.read none) []) := by simpa only [D, rhpRuntimeOf, hb', Option.map_none] using hB
  have eA := rhpRExec_terminal (rhpEExec_primitive hA' D (.readFunction held)) f k
  have eB := rhpRExec_terminal (rhpEExec_primitive hB' D (.readArgument held (rhpCellOf c))) f k
  have h0 : rhpRStep ⟨D, .start f, k⟩ 0 ⟨D, .terminal (.call f) f, k⟩ := .control (by rfl)
  have h1 : rhpRStep ⟨D, .terminal (.call f) f, k⟩ 8
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.readFunction held)) f, k⟩ := .terminal (.control (a := 8) (by rfl))
  have h2 : rhpRStep
      ⟨D, .terminal (.primitive (.ret (.read (some (rhpCellOf c))) []) (.readFunction held)) f, k⟩ 0
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument held (rhpCellOf c))) f, k⟩ := .terminal (.control (a := 0) (by rfl))
  have h3 : rhpRStep
      ⟨D, .terminal (.primitive (.ret (.read none) []) (.readArgument held (rhpCellOf c))) f, k⟩ 0
      ⟨D, .terminal .invalid f, k⟩ := .terminal (.control (a := 0) (by rfl))
  have h4 : rhpRStep ⟨D, .terminal .invalid f, k⟩ 0 ⟨D, .failed, k⟩ := .control (by rfl)
  have hp := rhpRExec.cons h0 (rhpRExec.cons h1
    (rhpRExec_trans eA (rhpRExec.cons h2
      (rhpRExec_trans eB (rhpRExec.cons h3 (rhpRExec.cons h4 (rhpRExec.refl _)))))))
  have hp' : rhpRExec ⟨D, .start f, k⟩ (ta + tb + 5) (8 + aa + ab) ⟨D, .failed, k⟩ := by
    simpa only [Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hp
  have hAA := Nat.le_trans (rhpExec_allocation hA) (Nat.mul_le_mul_left 8 hAB)
  have hBA := Nat.le_trans (rhpExec_allocation hB) (Nat.mul_le_mul_left 8 hBB)
  exact ⟨ta + tb + 5, 8 + aa + ab, rhpOld_bad_argument S fuel p a b c ha hb,
    hp', by omega, by omega, by omega⟩

/-- This path pays the three preparation reads plus the failed K-head scan.
It works on raw malformed heaps and either position, before any memo policy
or recursive dispatch can hide the malformed descriptor. -/
theorem rhpFull_bad_K_head (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b u v : Nat)
    (arg : r15HeapCell) (ha : r15HeapLookup S.store a = some (.fork u v))
    (hb : r15HeapLookup S.store b = some arg) (hu : r15HeapLookup S.store u = none)
    (k : rhpRStack) :
    ∃ steps allocated,
      r15HeapEval (fuel + 1) p a b S = none ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), k⟩ steps allocated
        ⟨rhpRuntimeOf S, .failed, k⟩ ∧
      steps ≤ 2 * (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 +
        (r15HeapRead S.store u).2 + 7 ∧
      8 ≤ allocated ∧ allocated ≤
        8 * (2 * (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 +
          (r15HeapRead S.store u).2) + 8 := by
  let D := rhpRuntimeOf S
  let f := rhpCallOf (fuel + 1) p a b
  let held := rhpCallOf fuel p a b
  let ca := rhpCellOf (.fork u v)
  let cb := rhpCellOf arg
  let inspect := rhpResume.inspect held ca cb
  let left := rhpResume.inspectLeft held ca cb (rhpUnaryOf v)
  obtain ⟨ta, aa, hA, hAB⟩ := rhpRead_runs S.store a []
  obtain ⟨tb, ab, hB, hBB⟩ := rhpRead_runs S.store b []
  obtain ⟨tu, au, hU, hUB⟩ := rhpRead_runs S.store u []
  have ha' : (r15HeapRead S.store a).1 = some (.fork u v) := ha
  have hb' : (r15HeapRead S.store b).1 = some arg := hb
  have hu' : (r15HeapRead S.store u).1 = none := hu
  have hA' : rhpExec (.read D.store D.capacity (rhpUnaryOf a) []) ta aa (.ret (.read (some ca)) []) := by
    simpa only [D, rhpRuntimeOf, ha', Option.map_some] using hA
  have hB' : rhpExec (.read D.store D.capacity (rhpUnaryOf b) []) tb ab (.ret (.read (some cb)) []) := by
    simpa only [D, rhpRuntimeOf, hb', Option.map_some] using hB
  have hU' : rhpExec (.read D.store D.capacity (rhpUnaryOf u) []) tu au (.ret (.read none) []) := by
    simpa only [D, rhpRuntimeOf, hu', Option.map_none] using hU
  have eA := rhpRExec_terminal (rhpEExec_primitive hA' D (.readFunction held)) f k
  have eB := rhpRExec_terminal (rhpEExec_primitive hB' D (.readArgument held ca)) f k
  have eK := rhpRExec_terminal (rhpEExec_primitive hA' D inspect) f k
  have eU := rhpRExec_terminal (rhpEExec_primitive hU' D left) f k
  have h0 : rhpRStep ⟨D, .start f, k⟩ 0 ⟨D, .terminal (.call f) f, k⟩ := .control (by rfl)
  have h1 : rhpRStep ⟨D, .terminal (.call f) f, k⟩ 8
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf a) [])
        (.readFunction held)) f, k⟩ := .terminal (.control (a := 8) (by rfl))
  have h2 : rhpRStep
      ⟨D, .terminal (.primitive (.ret (.read (some ca)) []) (.readFunction held)) f, k⟩ 0
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf b) [])
        (.readArgument held ca)) f, k⟩ := .terminal (.control (a := 0) (by rfl))
  have h3 : rhpRStep
      ⟨D, .terminal (.primitive (.ret (.read (some cb)) []) (.readArgument held ca)) f, k⟩ 0
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf a) []) inspect) f, k⟩ :=
    .terminal (.control (a := 0) (by rfl))
  have h4 : rhpRStep ⟨D, .terminal (.primitive (.ret (.read (some ca)) []) inspect) f, k⟩ 0
      ⟨D, .terminal (.primitive (.read D.store D.capacity (rhpUnaryOf u) []) left) f, k⟩ :=
    .terminal (.control (a := 0) (by rfl))
  have h5 : rhpRStep ⟨D, .terminal (.primitive (.ret (.read none) []) left) f, k⟩ 0
      ⟨D, .terminal .invalid f, k⟩ := .terminal (.control (a := 0) (by rfl))
  have h6 : rhpRStep ⟨D, .terminal .invalid f, k⟩ 0 ⟨D, .failed, k⟩ := .control (by rfl)
  have hp := rhpRExec.cons h0 (rhpRExec.cons h1 (rhpRExec_trans eA
    (rhpRExec.cons h2 (rhpRExec_trans eB (rhpRExec.cons h3
      (rhpRExec_trans eK (rhpRExec.cons h4 (rhpRExec_trans eU
        (rhpRExec.cons h5 (rhpRExec.cons h6 (rhpRExec.refl _)))))))))))
  have hp' : rhpRExec ⟨D, .start f, k⟩ (ta + tb + ta + tu + 7)
      (8 + aa + ab + aa + au) ⟨D, .failed, k⟩ := by
    simpa only [Nat.add_assoc, Nat.add_zero, Nat.zero_add] using hp
  have hAA := Nat.le_trans (rhpExec_allocation hA) (Nat.mul_le_mul_left 8 hAB)
  have hBA := Nat.le_trans (rhpExec_allocation hB) (Nat.mul_le_mul_left 8 hBB)
  have hUA := Nat.le_trans (rhpExec_allocation hU) (Nat.mul_le_mul_left 8 hUB)
  exact ⟨ta + tb + ta + tu + 7, 8 + aa + ab + aa + au,
    rhpOld_bad_K_head S fuel p a b u v arg ha hb hu, hp', by omega, by omega, by omega⟩

/-- Chronological failure accounting is derived from the same failed path;
no separately supplied failure resource annotation is used. -/
theorem rhpBadArgument_chronological (S : r15HeapMachine) (fuel : Nat) (p : Pos) (a b : Nat)
    (c : r15HeapCell) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = none) :
    ∃ steps allocated, ∃ es : r15HeapTrace,
      r15HeapEval (fuel + 1) p a b S = none ∧
      rhpRExec ⟨rhpRuntimeOf S, .start (rhpCallOf (fuel + 1) p a b), []⟩ steps allocated
        ⟨rhpRuntimeOf S, .failed, []⟩ ∧
      steps ≤ (r15HeapRead S.store a).2 + (r15HeapRead S.store b).2 + 5 ∧
      8 ≤ allocated ∧
      allocated ≤ 8 * ((r15HeapRead S.store a).2 + (r15HeapRead S.store b).2) + 8 ∧
      es.length = steps ∧ r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      r15HeapTrace_valid (rhpRInitialFootprint S (fuel + 1) a b) es ∧
      r15HeapTrace_peak (rhpRInitialFootprint S (fuel + 1) a b) es =
        rhpRInitialFootprint S (fuel + 1) a b + allocated := by
  obtain ⟨steps, allocated, hNone, hp, ht, hlow, hhigh⟩ := rhpFull_bad_argument S fuel p a b c ha hb []
  obtain ⟨es, hn, hsteps, hsum, hfields, hflow⟩ := rhpRExec_chronological hp
  obtain ⟨hv, hf, hpeak⟩ := hflow (rhpRInitialFootprint S (fuel + 1) a b)
  exact ⟨steps, allocated, es, hNone, hp, ht, hlow, hhigh, hn, hsum, hv, hpeak⟩

end Tree
end TreeCalculus
