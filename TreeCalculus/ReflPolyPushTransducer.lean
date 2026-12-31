/-
# Sequential binary transducers, compiled by an explicit two-stack simulation

The specification reads the input from left to right, changes finite control,
emits a word at each transition, and emits a final word at end of input. It
mentions neither source syntax nor a checker. The generated machine stores the
emitted prefix in reverse on its left stack. A separate final phase reverses
that stack, so the returned right stack has the specified output order.

`rppTrans_scan` is the state/output configuration invariant. `rppTrans_finish`
includes the final emission, reversal and halting transitions. All table rows
are generated, including the empty-stack observations.

The final theorems connect the same machine to the source and peak checks,
the compiled tree and the reflective evaluator. They make no PTIME characterization,
optimal evaluator-cost, certificate-production or physical-memory claim.
-/
import TreeCalculus.ReflPolyPushReflectCost

namespace TreeCalculus
namespace Tree

structure rppTransducer (n : Nat) where
  start : Fin n
  next : Fin n → Bool → Fin n
  emit : Fin n → Bool → List Bool
  final : Fin n → List Bool

/-- Independent sequential semantics, retaining the final control state. -/
def rppTransRun {n : Nat} (M : rppTransducer n) :
    Fin n → List Bool → Fin n × List Bool
  | q, [] => (q, [])
  | q, b :: w =>
      let r := rppTransRun M (M.next q b) w
      (r.1, M.emit q b ++ r.2)

def rppTransValue {n : Nat} (M : rppTransducer n) (w : List Bool) : List Bool :=
  let r := rppTransRun M M.start w
  r.2 ++ M.final r.1

def rppTransMass {n : Nat} (M : rppTransducer n) : Nat :=
  (List.ofFn (fun q : Fin n =>
    (M.emit q false).length + (M.emit q true).length + (M.final q).length)).sum

theorem rppMem_le_sum (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem rppTrans_lengths {n : Nat} (M : rppTransducer n) (q : Fin n) (b : Bool) :
    (M.emit q b).length ≤ rppTransMass M ∧ (M.final q).length ≤ rppTransMass M := by
  have h := rppMem_le_sum _ _ (List.mem_ofFn.2 ⟨q, rfl⟩ :
    (M.emit q false).length + (M.emit q true).length + (M.final q).length ∈
      List.ofFn (fun r : Fin n =>
        (M.emit r false).length + (M.emit r true).length + (M.final r).length))
  change _ ≤ rppTransMass M at h
  cases b <;> omega

theorem rppTrans_run_length {n : Nat} (M : rppTransducer n) :
    ∀ q w, (rppTransRun M q w).2.length ≤ rppTransMass M * w.length := by
  intro q w
  induction w generalizing q with
  | nil => simp [rppTransRun]
  | cons b w ih =>
    have he := (rppTrans_lengths M q b).1
    have hi := ih (M.next q b)
    simp only [rppTransRun, List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem rppTrans_value_length {n : Nat} (M : rppTransducer n) (w : List Bool) :
    (rppTransValue M w).length ≤ rppTransMass M * (w.length + 1) := by
  have hr := rppTrans_run_length M M.start w
  have hf := (rppTrans_lengths M (rppTransRun M M.start w).1 false).2
  simp only [rppTransValue, List.length_append, Nat.mul_succ]
  omega

/-- The final transition enters row n, which implements output reversal. -/
def rppTransRow {n : Nat} (M : rppTransducer n) (q : Fin n)
    (_l : Option Bool) : Option Bool → Option Rpc14WordMachineInstr
  | none => some ⟨n, false, (M.final q).reverse, false, []⟩
  | some b => some ⟨(M.next q b).val, false, (M.emit q b).reverse, true, []⟩

def rppTransReverseRow : Option Bool → Option Bool → Option Rpc14WordMachineInstr
  | none, _ => none
  | some b, _ => some ⟨0, true, [], false, [b]⟩

/-- Reversal's loop target is n, rather than a transducer control state. -/
def rppTransReverseAt (n : Nat) : Option Bool → Option Bool → Option Rpc14WordMachineInstr
  | none, _ => none
  | some b, _ => some ⟨n, true, [], false, [b]⟩

def rppTransRows {n : Nat} (M : rppTransducer n) :
    List (List (Option Rpc14WordMachineInstr)) :=
  List.ofFn (fun q : Fin n => rpc14MachineRow9 (rppTransRow M q))

def rppTransMachine {n : Nat} (M : rppTransducer n) : Rpc14WordMachine :=
  ⟨rppTransRows M ++ [rpc14MachineRow9 (rppTransReverseAt n)], M.start.val, false⟩

theorem rppTrans_lookup {n : Nat} (M : rppTransducer n) (q : Fin n)
    (l r : Option Bool) :
    rpc14MachineLookup (rppTransMachine M) q.val l r = rppTransRow M q l r := by
  have hq : q.val < (rppTransRows M).length := by simp [rppTransRows]
  have hg : (rppTransRows M)[q.val]? = some (rpc14MachineRow9 (rppTransRow M q)) := by
    simp [rppTransRows]
  unfold rpc14MachineLookup rppTransMachine
  rw [List.getElem?_append_left hq, hg]
  exact rpc14MachineRow9_lookup _ l r

theorem rppTrans_reverse_lookup {n : Nat} (M : rppTransducer n) (l r : Option Bool) :
    rpc14MachineLookup (rppTransMachine M) n l r = rppTransReverseAt n l r := by
  have hl : (rppTransRows M).length = n := by simp [rppTransRows]
  unfold rpc14MachineLookup rppTransMachine
  rw [List.getElem?_append_right (by omega)]
  simp only [hl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact rpc14MachineRow9_lookup _ l r

theorem rppTrans_step {n : Nat} (M : rppTransducer n) (q : Fin n)
    (b : Bool) (l w : List Bool) :
    rpc14MachineStep (rppTransMachine M) ⟨q.val + 1, l, b :: w⟩ =
      ⟨(M.next q b).val + 1, (M.emit q b).reverse ++ l, w⟩ := by
  simp [rpc14MachineStep, rppTrans_lookup, rppTransRow,
    rpc14MachineAct, rpc14MachineStack]

theorem rppTrans_terminal {n : Nat} (M : rppTransducer n) (q : Fin n) (l : List Bool) :
    rpc14MachineStep (rppTransMachine M) ⟨q.val + 1, l, []⟩ =
      ⟨n + 1, (M.final q).reverse ++ l, []⟩ := by
  simp [rpc14MachineStep, rppTrans_lookup, rppTransRow,
    rpc14MachineAct, rpc14MachineStack]

theorem rppTrans_scan {n : Nat} (M : rppTransducer n) : ∀ (w : List Bool) (q : Fin n) l,
    rpc14MachineIter (rppTransMachine M) w.length ⟨q.val + 1, l, w⟩ =
      ⟨(rppTransRun M q w).1.val + 1, (rppTransRun M q w).2.reverse ++ l, []⟩ := by
  intro w
  induction w with
  | nil => intro q l; simp [rpc14MachineIter, rppTransRun]
  | cons b w ih =>
    intro q l
    rw [List.length_cons, rpc14MachineIter_succ_left, rppTrans_step, ih]
    simp [rppTransRun, List.reverse_append, List.append_assoc]

theorem rppTrans_reverse_step {n : Nat} (M : rppTransducer n) (b : Bool) (l r : List Bool) :
    rpc14MachineStep (rppTransMachine M) ⟨n + 1, b :: l, r⟩ = ⟨n + 1, l, b :: r⟩ := by
  simp [rpc14MachineStep, rppTrans_reverse_lookup, rppTransReverseAt,
    rpc14MachineAct, rpc14MachineStack]

theorem rppTrans_reverse {n : Nat} (M : rppTransducer n) : ∀ l r,
    rpc14MachineIter (rppTransMachine M) l.length ⟨n + 1, l, r⟩ =
      ⟨n + 1, [], l.reverse ++ r⟩ := by
  intro l
  induction l with
  | nil => intro r; simp [rpc14MachineIter]
  | cons b l ih =>
    intro r
    rw [List.length_cons, rpc14MachineIter_succ_left, rppTrans_reverse_step, ih]
    simp [List.reverse_cons, List.append_assoc]

theorem rppTrans_halt {n : Nat} (M : rppTransducer n) (r : List Bool) :
    rpc14MachineStep (rppTransMachine M) ⟨n + 1, [], r⟩ = ⟨0, [], r⟩ := by
  simp [rpc14MachineStep, rppTrans_reverse_lookup, rppTransReverseAt]

def rppTransTicks {n : Nat} (M : rppTransducer n) (w : List Bool) : Nat :=
  w.length + 1 + (rppTransValue M w).length + 1

/-- Exact semantic cost: input scan, final output emission, reversal, halt. -/
theorem rppTrans_finish {n : Nat} (M : rppTransducer n) (w : List Bool) :
    rpc14MachineIter (rppTransMachine M) (rppTransTicks M w)
      (rpc14MachineInit (rppTransMachine M) w) = ⟨0, [], rppTransValue M w⟩ := by
  have hs := rppTrans_scan M w M.start []
  simp only [List.append_nil] at hs
  unfold rppTransTicks
  rw [rpc14MachineIter_add, rpc14MachineIter_add, rpc14MachineIter_add]
  change rpc14MachineIter (rppTransMachine M) 1
    (rpc14MachineIter (rppTransMachine M) (rppTransValue M w).length
      (rpc14MachineStep (rppTransMachine M)
        (rpc14MachineIter (rppTransMachine M) w.length ⟨M.start.val + 1, [], w⟩))) = _
  rw [hs, rppTrans_terminal]
  have hp : (M.final (rppTransRun M M.start w).1).reverse ++
      (rppTransRun M M.start w).2.reverse = (rppTransValue M w).reverse := by
    simp [rppTransValue, List.reverse_append]
  rw [hp, ←(show (rppTransValue M w).reverse.length = (rppTransValue M w).length from List.length_reverse), rppTrans_reverse]
  simp only [List.reverse_reverse, List.append_nil]
  exact rppTrans_halt M _

def rppTransClockCoef {n : Nat} (M : rppTransducer n) : Nat := rppTransMass M + 2

theorem rppTrans_ticks_bound {n : Nat} (M : rppTransducer n) (w : List Bool) :
    rppTransTicks M w ≤ rppTransClockCoef M * (w.length + 1) := by
  have h := rppTrans_value_length M w
  simp only [rppTransTicks, rppTransClockCoef, Nat.add_mul, Nat.mul_succ] at h ⊢
  omega

theorem rppTrans_machine_halts {n : Nat} (M : rppTransducer n) :
    rpc14MachineHalts (rppTransMachine M) (rppTransClockCoef M) 1 := by
  intro w
  refine ⟨rppTransTicks M w, ?_, ?_⟩
  · simpa only [rpc14MachineClock, Nat.pow_one] using rppTrans_ticks_bound M w
  · rw [rppTrans_finish]

theorem rppTrans_machine_eval {n : Nat} (M : rppTransducer n) (w : List Bool) :
    rpc14MachineWordEval (rppTransMachine M) w (rppTransValue M w) := by
  refine ⟨rppTransTicks M w, ?_, ?_⟩ <;> rw [rppTrans_finish]
  · rfl

/-- The same degree-one machine clock drives source checking, the separate
peak checker and certificate acceptance. The checked source grade can be
larger than the degree of the machine clock. -/
theorem rppTrans_checked {n : Nat} (M : rppTransducer n) (w : List Bool) :
    let T := rppTransMachine M
    let C := rppTransClockCoef M
    let ds := rpc14MachineEntryDefs T C 1
    rpc14MachineChecked ds ∧
      rpu14PeakCheck ds = some (r15GradeSharpPeaks ds) ∧
      (r15GradeSharpPeaks ds)[rpc14MachineEntryIndex T C 1]? = some (rppMachinePeak T C 1) ∧
      rpu14UAccept rpu14AllRules (rppMachineGrade T C 1)
        (rppMachineDescriptor T C 1 (rpcEncode w leaf)) = true :=
  ⟨rpc14MachineEntry_checked _ _ _, (rppMachine_peak _ _ _).1,
    (rppMachine_peak _ _ _).2, rppMachine_accept _ _ _ _⟩

/-- Both programs return the independent specification's word. The second
cost includes descriptor production and interpretation for a fixed M. -/
theorem rppTrans_executions {n : Nat} (M : rppTransducer n) (w : List Bool) (s : Tree) :
    let T := rppTransMachine M
    let C := rppTransClockCoef M
    let x := rpcEncode w leaf
    let y := rpcEncode (rppTransValue M w) leaf
    let g := rppMachineGrade T C 1
    ∃ m k, EvalC (rpc14MachineTree T C 1) (fork x leaf) y m ∧
      m ≤ rpc14MachineCostCoef T C 1 * (2*w.length+2) ^ rpc14MachineCostDegree T C 1 + 18 ∧
      EvalC (rppMachineReflectTree T C 1) (fork x s) y k ∧
      k ≤ 17 * rppMachineMass T C 1 + rpu14UC rpu14AllRules g *
        (rppMachineMass T C 1 + x.size + 1) ^ rpu14Uq rpu14AllRules g +
        rpu14UEntry rpu14AllRules g + 656 := by
  have hh := rppTrans_machine_halts M
  have hv := rppTrans_machine_eval M w
  obtain ⟨m, hm, bm⟩ := rpc14MachineClocked_spec _ _ _ hh _ _ hv
  obtain ⟨k, hk, bk⟩ := rppMachine_reflect_cost _ _ _ hh _ _ hv s
  exact ⟨m, k, hm, bm, hk, bk⟩

end Tree
end TreeCalculus
