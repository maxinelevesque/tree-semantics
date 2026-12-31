/-
# Chronological resident-word accounting for actual machine paths

The chosen persistent pointer machine never reclaims words. Each elementary
transition's explicit allocation label becomes one chronological event. This
proves peak and final storage on the SAME path as value correspondence,
including scratch copies, continuation allocations and failed paths. It does
not reinterpret old zero-allocation scan events as operational allocations.

Initial layout counts unary links, descriptor/list/row records, fuel, roots,
counter and fixed control storage. It is a conservative supplied-input layout;
constructing it from an external source is NOT charged by this module.

Not proved here: source/input conversion TIME, recursive S/T implementation,
wire emission/parser costs, full raw-input failure handling, physical Lean
runtime behavior, or complete fixed-program operational separation. The
chronological trace is a mathematical observation, not a retained runtime log.
-/
import TreeCalculus.ReflHeapPushEval
import TreeCalculus.ReflHeap15Flow

namespace TreeCalculus
namespace Tree

/-- The represented address is a pointer to an immutable unary chain. Nil is
an immediate/shared sentinel; each successor link uses two words. -/
def rhpCellFootprint : rhpCell → Nat
  | .leaf => 1
  | .stem a => 2 + 2 * a.length
  | .fork a b => 3 + 2 * a.length + 2 * b.length

def rhpStoreFootprint : rhpStore → Nat
  | [] => 0
  | c :: H => 2 + rhpCellFootprint c + rhpStoreFootprint H

def rhpMemoFootprint : rhpMemo → Nat
  | [] => 0
  | (k, r) :: M => 6 + 2 * k.fn.length + 2 * k.arg.length + 2 * r.length +
      rhpMemoFootprint M

/-- Fully unfolding initial sharing overcounts resident data, so this is a
valid explicit input layout even when equal unary subwords are kept apart. -/
def rhpRuntimeFootprint (D : rhpRuntime) : Nat :=
  4 + rhpStoreFootprint D.store + rhpMemoFootprint D.memo +
    2 * D.capacity.length + 2 * D.dispatches.length

def rhpInitialFootprint (S : r15HeapMachine) (fuel a b : Nat) : Nat :=
  rhpRuntimeFootprint (rhpRuntimeOf S) + 2 * fuel + 2 * a + 2 * b + 40

theorem rhpCellFootprint_bound (c : r15HeapCell) :
    2 + rhpCellFootprint (rhpCellOf c) ≤ 4 * r15HeapCell_words c := by
  cases c <;> simp only [rhpCellOf, rhpCellFootprint, rhpUnaryOf_length, r15HeapCell_words] <;>
    omega

theorem rhpStoreFootprint_bound (H : r15HeapStore) :
    rhpStoreFootprint (rhpStoreOf H) ≤ 4 * r15HeapStore_words H := by
  induction H with
  | nil => simp [rhpStoreOf, rhpStoreFootprint, r15HeapStore_words]
  | cons c H ih =>
    have hc := rhpCellFootprint_bound c
    simp only [rhpStoreOf, List.map_cons, rhpStoreFootprint,
      r15HeapStore_words, Nat.mul_add] at ih ⊢
    omega

theorem rhpMemoFootprint_bound (M : r15HeapMemo) :
    rhpMemoFootprint (rhpMemoOf M) ≤ 2 * r15HeapMemo_words M := by
  induction M with
  | nil => simp [rhpMemoOf, rhpMemoFootprint, r15HeapMemo_words]
  | cons row M ih =>
    obtain ⟨k, r⟩ := row
    simp only [rhpMemoOf, List.map_cons, rhpMemoFootprint, rhpKeyOf,
      rhpUnaryOf_length, r15HeapMemo_words, r15HeapKey_words, Nat.mul_add] at ih ⊢
    omega

theorem rhpInitialFootprint_bound (S : r15HeapMachine) (fuel a b : Nat) :
    rhpInitialFootprint S fuel a b ≤
      4 * r15HeapStore_words S.store + 2 * r15HeapMemo_words S.memo +
        2 * S.store.length + 2 * S.dispatches + 2 * fuel + 2 * a + 2 * b + 44 := by
  have hH := rhpStoreFootprint_bound S.store
  have hM := rhpMemoFootprint_bound S.memo
  simp only [rhpInitialFootprint, rhpRuntimeFootprint, rhpRuntimeOf, rhpUnaryOf_length]
  omega

def rhpBumpEvent (words : Nat) : r15HeapEvent :=
  { steps := 1, allocated := words, retained := words }

/-- This trace is derived from all actual transitions, rather than supplied
as a successful-operation annotation. It includes terminal failure paths. -/
theorem rhpEExec_chronological {c d : rhpECfg} {steps allocated : Nat}
    (h : rhpEExec c steps allocated d) :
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

/-- Same original evaluator run, same machine execution, and the peak of
its actual chronological allocation trace. Initial fuel/roots/counter are
explicitly included; external layout-construction time remains separate. -/
theorem rhpConstructor_miss_resources (S : r15HeapMachine) (fuel : Nat) (p : Pos)
    (a b : Nat) (c d : r15HeapCell) (q : r15HeapInternResult)
    (ht : rhpTerminal c) (ha : r15HeapLookup S.store a = some c)
    (hb : r15HeapLookup S.store b = some d)
    (hm : (r15HeapMemoRead S.memo ⟨a, b⟩).1 = none)
    (hi : r15HeapIntern S.store (rhpResultCell c b) = some q) :
    ∃ T steps allocated es,
      r15HeapEval (fuel + 1) p a b S = some (q.root, T) ∧
      rhpEExec ⟨rhpRuntimeOf S, .call (rhpCallOf (fuel + 1) p a b)⟩ steps allocated
        ⟨rhpRuntimeOf T, .done (rhpUnaryOf q.root)⟩ ∧
      es.length = steps ∧ steps ≤ rhpConstructorBudget S a b c q ∧
      r15HeapTrace_sum r15HeapEvent.allocated es = allocated ∧
      allocated ≤ 8 * rhpConstructorBudget S a b c q ∧
      r15HeapTrace_valid (rhpInitialFootprint S (fuel + 1) a b) es ∧
      r15HeapTrace_peak (rhpInitialFootprint S (fuel + 1) a b) es ≤
        rhpInitialFootprint S (fuel + 1) a b + 8 * rhpConstructorBudget S a b c q ∧
      T.store = q.store ∧ T.memo = (⟨a, b⟩, q.root) :: S.memo ∧
      T.dispatches = S.dispatches := by
  let initial := rhpInitialFootprint S (fuel + 1) a b
  obtain ⟨T, steps, allocated, hT, hpath, hsteps, halloc, hpeak, hH, hM, hD⟩ :=
    rhpConstructor_miss_adequate S fuel p a b c d q ht ha hb hm hi initial
  obtain ⟨es, hn, hs, hA, hfields, hflow⟩ := rhpEExec_chronological hpath
  obtain ⟨hv, hf, hp⟩ := hflow initial
  exact ⟨T, steps, allocated, es, hT, hpath, hn, hsteps, hA, halloc, hv,
    (by rw [hp]; exact hpeak), hH, hM, hD⟩

end Tree
end TreeCalculus
