/-
# Paid conversion workspace and trace-derived storage bounds

The conversion entry reserves a workspace arena for the whole recursive
conversion. It therefore retains the first fork result while converting the
second input subtree. The source tree is read, not inserted into a heap cell.
The arena is released only after conversion returns. Trace lists are ghost
instrumentation and are not represented runtime storage.

Not proved here. The total evaluator time polynomial and the connection of
all recursive calls to its primitive charges still require a cost induction.
The generic trace bound below follows actual retained/allocated/workspace
events; it is not an arbitrary addition of unrelated phase peaks.
-/
import TreeCalculus.ReflHeap15Complete

namespace TreeCalculus
namespace Tree

/-- A conservative recursive stack layout: three control slots per node and
a unary root retained while the second branch executes. `capacity` bounds
the encoded root width throughout conversion. -/
def r15HeapEncodeWorkspace (capacity : Nat) : Tree → Nat
  | .leaf => 1
  | .stem t => 3 + r15HeapEncodeWorkspace capacity t
  | .fork t u => capacity + 3 + max (r15HeapEncodeWorkspace capacity t)
      (r15HeapEncodeWorkspace capacity u)

theorem r15HeapEncodeWorkspace_bound (capacity : Nat) (t : Tree) :
    r15HeapEncodeWorkspace capacity t ≤ (capacity + 3) * t.size := by
  induction t with
  | leaf => simp [r15HeapEncodeWorkspace, Tree.size] <;> omega
  | stem t ih =>
    simp only [r15HeapEncodeWorkspace, Tree.size, Nat.mul_add, Nat.mul_one]
    omega
  | fork t u iht ihu =>
    have hm : max (r15HeapEncodeWorkspace capacity t) (r15HeapEncodeWorkspace capacity u) ≤
        (capacity + 3) * t.size + (capacity + 3) * u.size := by
      exact Nat.max_le.2 ⟨Nat.le_trans iht (Nat.le_add_right _ _),
        Nat.le_trans ihu (Nat.le_add_left _ _)⟩
    simp only [r15HeapEncodeWorkspace, Tree.size, Nat.mul_add, Nat.mul_one]
    omega

def r15HeapEncodePaid (t : Tree) : r15HeapM Nat := fun S =>
  let capacity := S.store.length + t.size + 1
  let arena := (capacity + 3) * t.size
  let P := r15HeapCharge S
    { steps := t.size + arena + 1, allocated := arena, retained := arena,
      workspace := t.size + 1 }
  match r15HeapEncode t P with
  | none => none
  | some (a, T) => some (a, r15HeapCharge T
      { steps := arena + a + 2, released := arena, workspace := a + 1 })

theorem r15HeapEncode_fields (t : Tree) {S T : r15HeapMachine} {a : Nat}
    (h : r15HeapEncode t S = some (a, T)) :
    T.memo = S.memo ∧ T.dispatches = S.dispatches := by
  induction t generalizing S T a with
  | leaf => exact r15HeapInternM_fields h
  | stem t ih =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨u, U, h1, h2⟩ := h
    have hf1 := ih h1
    have hf2 := r15HeapInternM_fields h2
    exact ⟨hf2.1.trans hf1.1, hf2.2.trans hf1.2⟩
  | fork t u iht ihu =>
    simp only [r15HeapEncode, r15HeapBind_iff] at h
    obtain ⟨x, U, h1, y, V, h2, h3⟩ := h
    have hf1 := iht h1
    have hf2 := ihu h2
    have hf3 := r15HeapInternM_fields h3
    exact ⟨hf3.1.trans (hf2.1.trans hf1.1), hf3.2.trans (hf2.2.trans hf1.2)⟩

theorem r15HeapEncodePaid_correct (t : Tree) (S : r15HeapMachine) (M : Memo)
    (hS : r15HeapModel S M) :
    ∃ a T, r15HeapEncodePaid t S = some (a, T) ∧ r15HeapModel T M ∧
      r15HeapExpand T.store a = some t ∧ r15HeapExtends S.store T.store ∧
      T.store.length ≤ S.store.length + t.size ∧ T.dispatches = S.dispatches := by
  let capacity := S.store.length + t.size + 1
  let arena := (capacity + 3) * t.size
  let P := r15HeapCharge S
    { steps := t.size + arena + 1, allocated := arena, retained := arena,
      workspace := t.size + 1 }
  have hp : r15HeapStable S P := r15HeapStable_charge _ _
  have hP := r15HeapStable_model hp hS
  obtain ⟨a, U, he, hOK, hcan, hv, hext, hlen⟩ := r15HeapEncode_correct t P hP.1 hP.2.1
  have hfields := r15HeapEncode_fields t he
  let T := r15HeapCharge U { steps := arena + a + 2, released := arena, workspace := a + 1 }
  have hut : r15HeapStable U T := r15HeapStable_charge _ _
  have hmodelU : r15HeapModel U M := by
    refine ⟨hOK, hcan, ?_, hS.2.2.2⟩
    rw [hfields.1]
    exact r15HeapMemoExpand_extend hext hP.2.2.1
  refine ⟨a, T, ?_, r15HeapStable_model hut hmodelU,
    r15HeapExtends_value (r15HeapStable_extends hut) hv,
    r15HeapExtends_trans (r15HeapStable_extends hp)
      (r15HeapExtends_trans hext (r15HeapStable_extends hut)), ?_, ?_⟩
  · change (match r15HeapEncode t P with
      | none => none
      | some (a, U) => some (a, r15HeapCharge U
          { steps := arena + a + 2, released := arena, workspace := a + 1 })) = some (a, T)
    rw [he]
  · simpa only [hut.1, hp.1] using hlen
  · exact hut.2.2.trans (hfields.2.trans hp.2.2)

/-- The trace's cumulative allocation bounds retained live storage. Releases
can only lower it; neither garbage collection nor an unrelated phase's peak
is silently used as a premise. -/
theorem r15HeapTrace_final_le_alloc (live : Nat) (es : r15HeapTrace)
    (h : ∀ e ∈ es, e.retained ≤ e.allocated) :
    r15HeapTrace_final live es ≤ live + r15HeapTrace_sum r15HeapEvent.allocated es := by
  induction es generalizing live with
  | nil => simp [r15HeapTrace_final, r15HeapTrace_sum]
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hi := ih (r15HeapEvent_next live e) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    simp only [r15HeapTrace_final, r15HeapTrace_sum, r15HeapEvent_next] at hi ⊢
    omega

theorem r15HeapTrace_peak_le_alloc (live workspace : Nat) (es : r15HeapTrace)
    (ha : ∀ e ∈ es, e.retained ≤ e.allocated)
    (hw : ∀ e ∈ es, e.workspace ≤ workspace) :
    r15HeapTrace_peak live es ≤ live + r15HeapTrace_sum r15HeapEvent.allocated es + workspace := by
  induction es generalizing live with
  | nil => simp [r15HeapTrace_peak, r15HeapTrace_sum]
  | cons e es ih =>
    have he := ha e List.mem_cons_self
    have hwe := hw e List.mem_cons_self
    have hi := ih (r15HeapEvent_next live e)
      (fun f hf => ha f (List.mem_cons_of_mem _ hf))
      (fun f hf => hw f (List.mem_cons_of_mem _ hf))
    simp only [r15HeapTrace_peak, r15HeapTrace_sum]
    apply Nat.max_le.2
    constructor
    · omega
    · simp only [r15HeapEvent_next] at hi ⊢
      omega

end Tree
end TreeCalculus
